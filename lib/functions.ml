open Syntax

let nnf (phi : formula) : formula =
  let rec aux (is_neg : bool) (f : formula) : formula =
    match is_neg, f with
    (* Flip polarity when encountering Neg *)
    | _, Neg sub -> aux (not is_neg) sub

    (* Constants *)
    | false, Const c -> Const c
    | true,  Const c -> Const (Q.sub Q.one c)

    (* Propositions *)
    | false, Prop p -> Prop p
    | true,  Prop p -> Neg (Prop p)

    (* Conjunction & Disjunction *)
    | false, And (l, r) -> And (aux false l, aux false r)
    | true,  And (l, r) -> Or  (aux true l,  aux true r)
    | false, Or  (l, r) -> Or  (aux false l, aux false r)
    | true,  Or  (l, r) -> And (aux true l,  aux true r)

    (* Shifts *)
    | false, ShiftPlus  (sub, d) -> ShiftPlus  (aux false sub, d)
    | true,  ShiftPlus  (sub, d) -> ShiftMinus (aux true sub,  d)
    | false, ShiftMinus (sub, d) -> ShiftMinus (aux false sub, d)
    | true,  ShiftMinus (sub, d) -> ShiftPlus  (aux true sub,  d)

    (* Modalities *)
    | false, Box     sub -> Box     (aux false sub)
    | true,  Box     sub -> Diamond (aux true sub)
    | false, Diamond sub -> Diamond (aux false sub)
    | true,  Diamond sub -> Box     (aux true sub)
  in
  aux false phi



(** Clamps a rational [b] to the unit interval, i.e., [b]_0^1 *)
let clamp_01 (b : Q.t) : Q.t =
  if Q.leq b Q.zero then Q.zero
  else if Q.geq b Q.one then Q.one
  else b


(** Truncated shift S_t(phi) for t ∈ ℚ:
    - t ≤ -1     -> 0
    - -1 < t < 0 -> phi ⊖ (-t)
    - t = 0      -> phi
    - 0 < t < 1  -> phi ⊕ t
    - t ≥ 1      -> 1
*)
let truncated_shift (t : Q.t) (phi : formula) : formula =
  let neg_one = Q.neg Q.one in
  if Q.leq t neg_one then
    Const Q.zero
  else if Q.lt t Q.zero then
    ShiftMinus (phi, Q.neg t)
  else if Q.equal t Q.zero then
    phi
  else if Q.lt t Q.one then
    ShiftPlus (phi, t)
  else
    Const Q.one


(** A strict lower-bound judgement: φ > b *)
type judgement = formula * Q.t

(** A sequent Γ is a list of strict judgements *)
type sequent = judgement list


(** Empty conjunction = 1, empty disjunction = 0 *)
let big_and (fs : formula list) : formula =
  match fs with
  | [] -> Const Q.one
  | x :: xs -> List.fold_left (fun acc f -> And (acc, f)) x xs

let big_or (fs : formula list) : formula =
  match fs with
  | [] -> Const Q.zero
  | x :: xs -> List.fold_left (fun acc f -> Or (acc, f)) x xs

(** Returns the first reducible propositional judgement (non-literal, non-modal)
    along with the remaining sequent Γ *)
let rec extract_reducible (gamma : sequent) : (judgement * sequent) option =
  match gamma with
  | [] -> None
  | ((phi, _) as j) :: rest -> (
      match phi with
      | Const _ | And _ | Or _ | ShiftPlus _ | ShiftMinus _ ->
          Some (j, rest)
      | Prop _ | Neg (Prop _) | Box _ | Diamond _ -> (
          match extract_reducible rest with
          | None -> None
          | Some (found, rest') -> Some (found, j :: rest'))
      | Neg _ ->
          failwith "u: input formula must be in Negation Normal Form (NNF)")

(** Canonicalizes a sequent into a sorted, deduplicated list of (formula, min_bound)
    so equivalent sequents produce identical hash keys and have no duplicate literals. *)
let canonical_sequent (seq : sequent) : sequent =
  let q_min a b = if Q.leq a b then a else b in
  let sorted =
    List.sort
      (fun (f1, b1) (f2, b2) ->
        let c = Stdlib.compare f1 f2 in
        if c <> 0 then c else Q.compare b1 b2)
      seq
  in
  let rec dedup acc = function
    | [] -> List.rev acc
    | [ x ] -> List.rev (x :: acc)
    | (f1, b1) :: ((f2, b2) :: rest as tail) ->
        if f1 = f2 then dedup acc ((f1, q_min b1 b2) :: rest)
        else dedup ((f1, b1) :: acc) tail
  in
  dedup [] sorted


(** Computes the uniform interpolant U_p(Γ) eliminating atom [p].
    Assumes all formulas in [gamma] are in NNF. *)
(* Unoptimized version *)
(* let rec u (p : string) (gamma : sequent) : formula =
  match gamma with
  | [] -> Const Q.one
  | _ -> (
      match extract_reducible gamma with
      (* 1. Propositional decomposition rules *)
      | Some ((Const c, b), rest) ->
          And (u p rest, Const (clamp_01 (Q.sub b c)))
      | Some ((Or (chi, eta), b), rest) ->
          u p ((chi, b) :: (eta, b) :: rest)
      | Some ((And (chi, eta), b), rest) ->
          Or (u p ((chi, b) :: rest), u p ((eta, b) :: rest))
      | Some ((ShiftMinus (chi, c), b), rest) ->
          And (u p ((chi, Q.add b c) :: rest), Const (clamp_01 b))
      | Some ((ShiftPlus (chi, c), b), rest) ->
          Or (u p ((chi, Q.sub b c) :: rest), And (u p rest, Const (clamp_01 (Q.sub b Q.one))))
      | Some _ ->
          assert false
      (* 2. Base / Modal step: Γ contains only literals and □/◇ formulas *)
      | None ->
          (* Partition Γ into p-thresholds, ¬p-thresholds, other literals, □, and ◇ *)
          let pos_p = ref [] in
          let neg_p = ref [] in
          let other_lits = ref [] in
          let boxes = ref [] in
          let diamonds = ref [] in

          List.iter
            (fun (phi, b) ->
              match phi with
              | Prop q when q = p -> pos_p := b :: !pos_p
              | Neg (Prop q) when q = p -> neg_p := b :: !neg_p

              | Prop _ | Neg (Prop _) -> other_lits := (phi, b) :: !other_lits
              | Box sub -> boxes := (sub, b) :: !boxes
              | Diamond sub -> diamonds := (sub, b) :: !diamonds
              | _ -> assert false)
            gamma;

          (* C_Γ *)
          let c_gamma_1 =
            List.map (fun (_, b) -> Const (clamp_01 b)) gamma
          in
          let c_gamma_2 =
            List.concat_map
              (fun b ->
                List.map
                  (fun d ->
                    (* div_2exp = bit shift *)
                    let mid = Q.div_2exp (Q.sub (Q.add b d) Q.one) 1 in
                    Const (clamp_01 mid))
                  !neg_p)
              !pos_p
          in
          let c_gamma = big_and (c_gamma_1 @ c_gamma_2) in

          (* L_Γ: for ℓ > b ∈ Γ with ℓ ∈ Lit_{≠p}, S_{b-1}(¬ℓ) *)
          let l_gamma =
            List.map
              (fun (ell, b) ->
                let neg_ell =
                  match ell with
                  | Prop q -> Neg (Prop q)
                  | Neg (Prop q) -> Prop q
                  | _ -> assert false
                in
                truncated_shift (Q.sub b Q.one) neg_ell)
              !other_lits
            |> big_and
          in

          (* Sort ◇ψ_j > d_j by d_1 ≤ ... ≤ d_m *)
          let sorted_diamonds =
            List.sort (fun (_, d1) (_, d2) -> Q.compare d1 d2) !diamonds
          in

          (* Helper returning the prefix [(ψ_1, d_1); ...; (ψ_j, d_j)] for 0 ≤ j ≤ m *)
          let rec take n xs =
            if n <= 0 then []
            else match xs with [] -> [] | y :: ys -> y :: take (n - 1) ys
          in

          (* Dia^Γ_j = S_{d_j - 1}( □ S_{1 - d_j}( U({ψ_k > d_k | 1 ≤ k ≤ j}) ) ) for 1 ≤ j ≤ m *)
          let dia_terms =
            List.mapi
              (fun idx (_, dj) ->
                let j = idx + 1 in
                let prefix = take j sorted_diamonds in
                let inner_u = u p prefix in
                let shifted_inner =
                  truncated_shift (Q.sub Q.one dj) inner_u
                in
                truncated_shift (Q.sub dj Q.one) (Box shifted_inner))
              sorted_diamonds
          in

          (* Box^Γ_{i,j} = S_{b_i - 1}( ◇ S_{1 - b_i}( U({φ_i > b_i} ∪ {ψ_k > d_k | 1 ≤ k ≤ j}) ) )
             combined as (Box^Γ_{i,j} ∨ [(b_i + d_j - 1)/2]_0^1) for 1 ≤ i ≤ n, 0 ≤ j ≤ m with d_0 = 0 *)
          let d_with_zero =
            Q.zero :: List.map snd sorted_diamonds
          in
          let box_terms =
            List.concat_map
              (fun (phi_i, bi) ->
                List.mapi
                  (fun j dj ->
                    let prefix = take j sorted_diamonds in
                    let sub_seq = (phi_i, bi) :: prefix in
                    let inner_u = u p sub_seq in
                    let shifted_inner =
                      truncated_shift (Q.sub Q.one bi) inner_u
                    in
                    let box_ij =
                      truncated_shift (Q.sub bi Q.one) (Diamond shifted_inner)
                    in
                    let mid = Q.div_2exp (Q.sub (Q.add bi dj) Q.one) 1 in
                    Or (box_ij, Const (clamp_01 mid)))
                  d_with_zero)
              !boxes
          in

          big_and ([ c_gamma; l_gamma ] @ box_terms @ dia_terms)) *)


(** Optimization 1: extract_reducible function replaced with two-list workqueue. Saves O(N) overhead *)
(* let u (p : string) (gamma : sequent) : formula =
  (* Two-list workqueue:
     - [reducible]: judgements not yet inspected
     - [saturated]: judgements already verified to be literals or □/◇ *)
  let rec aux (reducible : sequent) (saturated : sequent) : formula =
    match reducible with
    (* 1. Propositional workqueue steps — all O(1) *)
    | ((phi, b) as j) :: rest -> (
        match phi with
        (* Move literals and modal formulas directly to [saturated] *)

        | Prop _ | Neg (Prop _) | Box _ | Diamond _ ->
            aux rest (j :: saturated)

        (* Decompose propositional operators onto the front of [reducible] *)
        | Const c ->
            And (aux rest saturated, Const (clamp_01 (Q.sub b c)))

        | Or (chi, eta) ->
            aux ((chi, b) :: (eta, b) :: rest) saturated

        | And (chi, eta) ->
            Or
              ( aux ((chi, b) :: rest) saturated,
                aux ((eta, b) :: rest) saturated )

        | ShiftMinus (chi, c) ->
            And (aux ((chi, Q.add b c) :: rest) saturated, Const (clamp_01 b))

        | ShiftPlus (chi, c) ->
            Or
              ( aux ((chi, Q.sub b c) :: rest) saturated,
                And (aux rest saturated, Const (clamp_01 (Q.sub b Q.one))) )

        | Neg _ ->
            failwith "u: input formula must be in Negation Normal Form (NNF)")

    (* 2. Base / Modal step: [reducible] is empty, so [saturated] is Γ *)
    | [] -> (
        match saturated with
        | [] -> Const Q.one
        | _ ->
            let pos_p = ref [] in
            let neg_p = ref [] in
            let other_lits = ref [] in
            let boxes = ref [] in
            let diamonds = ref [] in

            List.iter
              (fun (phi, b) ->
                match phi with
                | Prop q when q = p -> pos_p := b :: !pos_p
                | Neg (Prop q) when q = p -> neg_p := b :: !neg_p

                | Prop _ | Neg (Prop _) -> other_lits := (phi, b) :: !other_lits
                | Box sub -> boxes := (sub, b) :: !boxes
                | Diamond sub -> diamonds := (sub, b) :: !diamonds
                | _ -> assert false)
              saturated;

            (* C_Γ *)
            let c_gamma_1 =
              List.map (fun (_, b) -> Const (clamp_01 b)) saturated
            in
            let c_gamma_2 =
              List.concat_map
                (fun b ->
                  List.map
                    (fun d ->
                      let mid = Q.div_2exp (Q.sub (Q.add b d) Q.one) 1 in
                      Const (clamp_01 mid))
                    !neg_p)
                !pos_p
            in
            let c_gamma = big_and (c_gamma_1 @ c_gamma_2) in

            (* L_Γ: for ℓ > b ∈ Γ with ℓ ∈ Lit_{≠p}, S_{b-1}(¬ℓ) *)
            let l_gamma =
              List.map
                (fun (ell, b) ->
                  let neg_ell =
                    match ell with
                    | Prop q -> Neg (Prop q)
                    | Neg (Prop q) -> Prop q
                    | _ -> assert false
                  in
                  truncated_shift (Q.sub b Q.one) neg_ell)
                !other_lits
              |> big_and
            in

            (* Sort ◇ψ_j > d_j by d_1 ≤ ... ≤ d_m *)
            let sorted_diamonds =
              List.sort (fun (_, d1) (_, d2) -> Q.compare d1 d2) !diamonds
            in

            let rec take n xs =
              if n <= 0 then []
              else match xs with [] -> [] | y :: ys -> y :: take (n - 1) ys
            in

            (* Dia^Γ_j = S_{d_j - 1}( □ S_{1 - d_j}( U({ψ_k > d_k | 1 ≤ k ≤ j}) ) ) *)
            let dia_terms =
              List.mapi
                (fun idx (_, dj) ->
                  let j = idx + 1 in
                  let prefix = take j sorted_diamonds in
                  let inner_u = aux prefix [] in
                  let shifted_inner =
                    truncated_shift (Q.sub Q.one dj) inner_u
                  in
                  truncated_shift (Q.sub dj Q.one) (Box shifted_inner))
                sorted_diamonds
            in

            (* Box^Γ_{i,j} = S_{b_i - 1}( ◇ S_{1 - b_i}( U({φ_i > b_i} ∪ {ψ_k > d_k | 1 ≤ k ≤ j}) ) ) *)
            let d_with_zero = Q.zero :: List.map snd sorted_diamonds in
            let box_terms =
              List.concat_map
                (fun (phi_i, bi) ->
                  List.mapi
                    (fun j dj ->
                      let prefix = take j sorted_diamonds in
                      let sub_seq = (phi_i, bi) :: prefix in
                      let inner_u = aux sub_seq [] in
                      let shifted_inner =
                        truncated_shift (Q.sub Q.one bi) inner_u
                      in
                      let box_ij =
                        truncated_shift (Q.sub bi Q.one) (Diamond shifted_inner)
                      in
                      let mid = Q.div_2exp (Q.sub (Q.add bi dj) Q.one) 1 in
                      Or (box_ij, Const (clamp_01 mid)))
                    d_with_zero)
                !boxes
            in

            big_and ([ c_gamma; l_gamma ] @ box_terms @ dia_terms))
  in
  aux gamma [] *)


(** Optimization 2: C_gamma simplified by reducing to the minimal constant (conjunction = min). Saves O(N) on calculating C_gamma *)
(* let u (p : string) (gamma : sequent) : formula =
  (* Two-list workqueue:
     - [reducible]: judgements not yet inspected
     - [saturated]: judgements already verified to be literals or □/◇ *)
  let rec aux (reducible : sequent) (saturated : sequent) : formula =
    match reducible with
    (* 1. Propositional workqueue steps — all O(1) *)
    | ((phi, b) as j) :: rest -> (
        match phi with
        (* Move literals and modal formulas directly to [saturated] *)

        | Prop _ | Neg (Prop _) | Box _ | Diamond _ ->
            aux rest (j :: saturated)

        (* Decompose propositional operators onto the front of [reducible] *)
        | Const c ->
            And (aux rest saturated, Const (clamp_01 (Q.sub b c)))

        | Or (chi, eta) ->
            aux ((chi, b) :: (eta, b) :: rest) saturated

        | And (chi, eta) ->
            Or
              ( aux ((chi, b) :: rest) saturated,
                aux ((eta, b) :: rest) saturated )

        | ShiftMinus (chi, c) ->
            And (aux ((chi, Q.add b c) :: rest) saturated, Const (clamp_01 b))

        | ShiftPlus (chi, c) ->
            Or
              ( aux ((chi, Q.sub b c) :: rest) saturated,
                And (aux rest saturated, Const (clamp_01 (Q.sub b Q.one))) )

        | Neg _ ->
            failwith "u: input formula must be in Negation Normal Form (NNF)")

    (* 2. Base / Modal step: [reducible] is empty, so [saturated] is Γ *)
    | [] -> (
        match saturated with
        | [] -> Const Q.one
        | _ ->
            let q_min a b = if Q.leq a b then a else b in
            let update_min cell x =
              match !cell with
              | None -> cell := Some x
              | Some cur -> cell := Some (q_min cur x)
            in

            let min_pos_p = ref None in
            let min_neg_p = ref None in
            let other_lits = ref [] in
            let boxes = ref [] in
            let diamonds = ref [] in

            List.iter
              (fun (phi, b) ->
                match phi with
                | Prop q when q = p -> update_min min_pos_p b
                | Neg (Prop q) when q = p -> update_min min_neg_p b

                | Prop _ | Neg (Prop _) -> other_lits := (phi, b) :: !other_lits
                | Box sub -> boxes := (sub, b) :: !boxes
                | Diamond sub -> diamonds := (sub, b) :: !diamonds
                | _ -> assert false)
              saturated;

            (* C_Γ: single minimum over all [b]_0^1 and the single critical pair (min_pos_p, min_neg_p) *)
            let min_bound =
              List.fold_left
                (fun acc (_, b) -> q_min acc (clamp_01 b))
                Q.one saturated
            in
            let c_gamma_val =
              match !min_pos_p, !min_neg_p with
              | Some b_min, Some d_min ->
                  let mid = Q.div_2exp (Q.sub (Q.add b_min d_min) Q.one) 1 in
                  q_min min_bound (clamp_01 mid)
              | _ -> min_bound
            in
            let c_gamma = Const c_gamma_val in

            (* L_Γ: for ℓ > b ∈ Γ with ℓ ∈ Lit_{≠p}, S_{b-1}(¬ℓ) *)
            let l_gamma =
              List.map
                (fun (ell, b) ->
                  let neg_ell =
                    match ell with
                    | Prop q -> Neg (Prop q)
                    | Neg (Prop q) -> Prop q
                    | _ -> assert false
                  in
                  truncated_shift (Q.sub b Q.one) neg_ell)
                !other_lits
              |> big_and
            in

            (* Sort ◇ψ_j > d_j by d_1 ≤ ... ≤ d_m *)
            let sorted_diamonds =
              List.sort (fun (_, d1) (_, d2) -> Q.compare d1 d2) !diamonds
            in

            let rec take n xs =
              if n <= 0 then []
              else match xs with [] -> [] | y :: ys -> y :: take (n - 1) ys
            in

            (* Dia^Γ_j = S_{d_j - 1}( □ S_{1 - d_j}( U({ψ_k > d_k | 1 ≤ k ≤ j}) ) ) *)
            let dia_terms =
              List.mapi
                (fun idx (_, dj) ->
                  let j = idx + 1 in
                  let prefix = take j sorted_diamonds in
                  let inner_u = aux prefix [] in
                  let shifted_inner =
                    truncated_shift (Q.sub Q.one dj) inner_u
                  in
                  truncated_shift (Q.sub dj Q.one) (Box shifted_inner))
                sorted_diamonds
            in

            (* Box^Γ_{i,j} = S_{b_i - 1}( ◇ S_{1 - b_i}( U({φ_i > b_i} ∪ {ψ_k > d_k | 1 ≤ k ≤ j}) ) ) *)
            let d_with_zero = Q.zero :: List.map snd sorted_diamonds in
            let box_terms =
              List.concat_map
                (fun (phi_i, bi) ->
                  List.mapi
                    (fun j dj ->
                      let prefix = take j sorted_diamonds in
                      let sub_seq = (phi_i, bi) :: prefix in
                      let inner_u = aux sub_seq [] in
                      let shifted_inner =
                        truncated_shift (Q.sub Q.one bi) inner_u
                      in
                      let box_ij =
                        truncated_shift (Q.sub bi Q.one) (Diamond shifted_inner)
                      in
                      let mid = Q.div_2exp (Q.sub (Q.add bi dj) Q.one) 1 in
                      Or (box_ij, Const (clamp_01 mid)))
                    d_with_zero)
                !boxes
            in

            big_and ([ c_gamma; l_gamma ] @ box_terms @ dia_terms))
  in
  aux gamma [] *)
 

(** Optimization 3: deduplicate threshholds for the same formula using hashtables (keep only minimum threshhold). 
L_gamma now takes O(|Voc(phi)|) instead of O(N). No more recomputing in Dia_gamma and Box_gamma *)
(* let u (p : string) (gamma : sequent) : formula =
  let q_min a b = if Q.leq a b then a else b in
  let memo : (sequent, formula) Hashtbl.t = Hashtbl.create 64 in

  let rec aux (reducible : sequent) (saturated : sequent) : formula =
    match reducible with
    (* 1. Propositional workqueue steps — O(1) per step *)
    | ((phi, b) as j) :: rest -> (
        match phi with

        | Prop _ | Neg (Prop _) | Box _ | Diamond _ ->
            aux rest (j :: saturated)

        | Const c ->
            And (aux rest saturated, Const (clamp_01 (Q.sub b c)))

        | Or (chi, eta) ->
            aux ((chi, b) :: (eta, b) :: rest) saturated

        | And (chi, eta) ->
            Or
              ( aux ((chi, b) :: rest) saturated,
                aux ((eta, b) :: rest) saturated )

        | ShiftMinus (chi, c) ->
            And (aux ((chi, Q.add b c) :: rest) saturated, Const (clamp_01 b))

        | ShiftPlus (chi, c) ->
            Or
              ( aux ((chi, Q.sub b c) :: rest) saturated,
                And (aux rest saturated, Const (clamp_01 (Q.sub b Q.one))) )

        | Neg _ ->
            failwith "u: input formula must be in Negation Normal Form (NNF)")

    (* 2. Base / Modal step: [reducible] is empty, check memo table on canonical [saturated] *)
    | [] -> (
        match saturated with
        | [] -> Const Q.one
        | _ ->
            let key = canonical_sequent saturated in
            match Hashtbl.find_opt memo key with
            | Some cached -> cached
            | None ->
                let result = compute_saturated key in
                Hashtbl.add memo key result;
                result)

  and compute_saturated (sat_seq : sequent) : formula =
    (* [sat_seq] is already deduplicated by [canonical_sequent], so each distinct
       literal or formula appears at most once with its minimum bound. *)
    let pos_p = ref None in
    let neg_p = ref None in
    let other_lits = ref [] in
    let boxes = ref [] in
    let diamonds = ref [] in

    List.iter
      (fun (phi, b) ->
        match phi with
        | Prop q when q = p -> pos_p := Some b
        | Neg (Prop q) when q = p -> neg_p := Some b

        | Prop _ | Neg (Prop _) -> other_lits := (phi, b) :: !other_lits
        | Box sub -> boxes := (sub, b) :: !boxes
        | Diamond sub -> diamonds := (sub, b) :: !diamonds
        | _ -> assert false)
      sat_seq;

    (* C_Γ *)
    let min_bound =
      List.fold_left
        (fun acc (_, b) -> q_min acc (clamp_01 b))
        Q.one sat_seq
    in
    let c_gamma_val =
      match !pos_p, !neg_p with
      | Some b_min, Some d_min ->
          let mid = Q.div_2exp (Q.sub (Q.add b_min d_min) Q.one) 1 in
          q_min min_bound (clamp_01 mid)
      | _ -> min_bound
    in
    let c_gamma = Const c_gamma_val in

    (* L_Γ *)
    let l_gamma =
      List.rev_map
        (fun (ell, b) ->
          let neg_ell =
            match ell with
            | Prop q -> Neg (Prop q)
            | Neg (Prop q) -> Prop q
            | _ -> assert false
          in
          truncated_shift (Q.sub b Q.one) neg_ell)
        !other_lits
      |> big_and
    in

    (* Sort ◇ψ_j > d_j by d_1 ≤ ... ≤ d_m *)
    let sorted_diamonds =
      List.sort (fun (_, d1) (_, d2) -> Q.compare d1 d2) !diamonds
    in

    let rec take n xs =
      if n <= 0 then []
      else match xs with [] -> [] | y :: ys -> y :: take (n - 1) ys
    in

    (* Dia^Γ_j *)
    let dia_terms =
      List.mapi
        (fun idx (_, dj) ->
          let j = idx + 1 in
          let prefix = take j sorted_diamonds in
          let inner_u = aux prefix [] in
          let shifted_inner = truncated_shift (Q.sub Q.one dj) inner_u in
          truncated_shift (Q.sub dj Q.one) (Box shifted_inner))
        sorted_diamonds
    in

    (* Box^Γ_{i,j} *)
    let d_with_zero = Q.zero :: List.map snd sorted_diamonds in
    let box_terms =
      List.concat_map
        (fun (phi_i, bi) ->
          List.mapi
            (fun j dj ->
              let prefix = take j sorted_diamonds in
              let sub_seq = (phi_i, bi) :: prefix in
              let inner_u = aux sub_seq [] in
              let shifted_inner = truncated_shift (Q.sub Q.one bi) inner_u in
              let box_ij =
                truncated_shift (Q.sub bi Q.one) (Diamond shifted_inner)
              in
              let mid = Q.div_2exp (Q.sub (Q.add bi dj) Q.one) 1 in
              Or (box_ij, Const (clamp_01 mid)))
            d_with_zero)
        !boxes
    in

    big_and ([ c_gamma; l_gamma ] @ box_terms @ dia_terms)
  in
  aux gamma [] *)


(** Optimization 4: *)
let q_min a b = if Q.leq a b then a else b
let q_max a b = if Q.geq a b then a else b

(** 1. Fast total ordering on formulas using Q.compare *)
let rec compare_formula (f1 : formula) (f2 : formula) : int =
  if f1 == f2 then 0
  else
    match f1, f2 with
    | Const c1, Const c2 -> Q.compare c1 c2
    | Const _, _ -> -1
    | _, Const _ -> 1
    | Prop p1, Prop p2 -> String.compare p1 p2
    | Prop _, _ -> -1
    | _, Prop _ -> 1
    | Neg s1, Neg s2 -> compare_formula s1 s2
    | Neg _, _ -> -1
    | _, Neg _ -> 1

    | And (l1, r1), And (l2, r2) | Or (l1, r1), Or (l2, r2) ->
        let c = compare_formula l1 l2 in
        if c <> 0 then c else compare_formula r1 r2
    | And _, _ -> -1
    | _, And _ -> 1
    | Or _, _ -> -1
    | _, Or _ -> 1
    | ShiftPlus (s1, d1), ShiftPlus (s2, d2)
    | ShiftMinus (s1, d1), ShiftMinus (s2, d2) ->
        let c = compare_formula s1 s2 in
        if c <> 0 then c else Q.compare d1 d2
    | ShiftPlus _, _ -> -1
    | _, ShiftPlus _ -> 1
    | ShiftMinus _, _ -> -1
    | _, ShiftMinus _ -> 1
    | Box s1, Box s2 -> compare_formula s1 s2
    | Box _, _ -> -1
    | _, Box _ -> 1
    | Diamond s1, Diamond s2 -> compare_formula s1 s2


(** Extracts any constant nested on the left spine of an And-chain *)
let rec split_and_const (f : formula) : Q.t option * formula =
  match f with
  | Const c -> (Some c, Const Q.one)
  | And (l, r) -> (
      match split_and_const l, split_and_const r with
      | (Some c1, l'), (Some c2, r') -> (Some (q_min c1 c2), mk_and l' r')
      | (Some c, l'), (None, r') -> (Some c, mk_and l' r')
      | (None, l'), (Some c, r') -> (Some c, mk_and l' r')
      | (None, _), (None, _) -> (None, f))
  | _ -> (None, f)

and mk_and (l : formula) (r : formula) : formula =
  match l, r with
  | Const c, _ when Q.equal c Q.zero -> Const Q.zero
  | _, Const c when Q.equal c Q.zero -> Const Q.zero
  | Const c, x when Q.equal c Q.one -> x
  | x, Const c when Q.equal c Q.one -> x
  | Const c1, Const c2 -> Const (q_min c1 c2)
  | x, y when compare_formula x y = 0 -> x
  | _ -> (
      match split_and_const l, split_and_const r with
      | (Some c1, l'), (Some c2, r') ->
          let c = Const (q_min c1 c2) in
          let rest = mk_and l' r' in
          if compare_formula rest (Const Q.one) = 0 then c else And (c, rest)
      | (Some c, l'), (None, r') -> And (Const c, mk_and l' r')
      | (None, l'), (Some c, r') -> And (Const c, mk_and l' r')
      | (None, _), (None, _) -> And (l, r))


(** Associative/commutative constant folding for disjunction *)
and mk_or (l : formula) (r : formula) : formula =
  match l, r with
  | Const c, _ when Q.equal c Q.one -> Const Q.one
  | _, Const c when Q.equal c Q.one -> Const Q.one
  | Const c, x when Q.equal c Q.zero -> x
  | x, Const c when Q.equal c Q.zero -> x
  | Const c1, Const c2 -> Const (q_max c1 c2)
  | Const c1, Or (Const c2, x) -> mk_or (Const (q_max c1 c2)) x
  | Or (Const c1, x), Const c2 -> mk_or (Const (q_max c1 c2)) x
  | Or (Const c1, x), Or (Const c2, y) ->
      mk_or (Const (q_max c1 c2)) (mk_or x y)
  | x, Const c -> mk_or (Const c) x
  | x, y when compare_formula x y = 0 -> x
  | x, y -> Or (x, y)

let mk_box (sub : formula) : formula =
  match sub with
  | Const c when Q.equal c Q.one -> Const Q.one
  | _ -> Box sub

let mk_diamond (sub : formula) : formula =
  match sub with
  | Const c when Q.equal c Q.zero -> Const Q.zero
  | _ -> Diamond sub

(** Replaces any constant c ≤ floor with 0 inside monotonic contexts,
    returning [(simplified_formula, changed)] in a single pass. *)
let rec strip_floor (floor : Q.t) (phi : formula) : formula * bool =
  match phi with
  | Const c when Q.leq c floor -> (Const Q.zero, true)

  | Const _ | Prop _ | Neg _ -> (phi, false)
  | And (a, b) ->
      let a', c1 = strip_floor floor a in
      let b', c2 = strip_floor floor b in
      if c1 || c2 then (mk_and a' b', true) else (phi, false)
  | Or (a, b) ->
      let a', c1 = strip_floor floor a in
      let b', c2 = strip_floor floor b in
      if c1 || c2 then (mk_or a' b', true) else (phi, false)
  | Diamond sub ->
      let sub', c = strip_floor floor sub in
      if c then (mk_diamond sub', true) else (phi, false)
  | Box sub ->
      let sub', c = strip_floor floor sub in
      if c then (mk_box sub', true) else (phi, false)
  | _ -> (phi, false)

(** Truncated shift S_t(phi) using single-pass [strip_floor]. *)
let rec truncated_shift_2 (t : Q.t) (phi : formula) : formula =
  let neg_one = Q.neg Q.one in
  if Q.leq t neg_one then Const Q.zero
  else if Q.equal t Q.zero then phi
  else if Q.geq t Q.one then Const Q.one
  else
    match phi with
    | Const c -> Const (clamp_01 (Q.add c t))
    | And (a, b) -> mk_and (truncated_shift_2 t a) (truncated_shift_2 t b)
    | Or (a, b) -> mk_or (truncated_shift_2 t a) (truncated_shift_2 t b)

    (* Positive shift: t ∈ (0, 1) *)
    | ShiftPlus (sub, d) when Q.gt t Q.zero ->
        let sum = Q.add d t in
        if Q.geq sum Q.one then Const Q.one
        else ShiftPlus (sub, sum)
    | ShiftMinus (sub, d) when Q.gt t Q.zero ->
        let diff = Q.sub t d in
        if Q.equal diff Q.zero then
          mk_or sub (Const d)
        else if Q.lt diff Q.zero then
          mk_or (ShiftMinus (sub, Q.neg diff)) (Const t)
        else
          truncated_shift_2 diff (mk_or sub (Const d))

    (* Negative shift: t ∈ (-1, 0), let s = -t ∈ (0, 1) *)
    | ShiftMinus (sub, d) ->
        let s = Q.neg t in
        let sum = Q.add d s in
        if Q.geq sum Q.one then Const Q.one
        else ShiftMinus (sub, sum)
    | ShiftPlus (sub, d) ->
        let s = Q.neg t in
        let diff = Q.sub d s in
        let cap = Q.sub Q.one s in
        if Q.equal diff Q.zero then
          mk_and (Const cap) sub
        else if Q.gt diff Q.zero then
          mk_and (Const cap) (ShiftPlus (sub, diff))
        else
          truncated_shift_2 diff (mk_and (Const cap) sub)

    | _ when Q.lt t Q.zero ->
        let s = Q.neg t in
        let stripped, changed = strip_floor s phi in
        if changed then truncated_shift_2 t stripped
        else ShiftMinus (phi, s)
    | _ -> ShiftPlus (phi, t)

(** O(K) conjunction: collects all constants into a single minimum in one pass,
    short-circuiting immediately on 0. *)
let big_and_2 (fs : formula list) : formula =
  let rec collect min_c non_consts = function
    | [] -> (min_c, List.rev non_consts)
    | Const c :: _ when Q.equal c Q.zero -> (Q.zero, [])
    | Const c :: rest -> collect (q_min min_c c) non_consts rest
    | f :: rest -> collect min_c (f :: non_consts) rest
  in
  let min_c, terms = collect Q.one [] fs in
  if Q.equal min_c Q.zero then Const Q.zero
  else
    let all_terms =
      if Q.equal min_c Q.one then terms else Const min_c :: terms
    in
    match all_terms with
    | [] -> Const Q.one
    | x :: xs -> List.fold_left mk_and x xs

(** O(K) disjunction: collects all constants into a single maximum in one pass,
    short-circuiting immediately on 1. *)
let big_or_2 (fs : formula list) : formula =
  let rec collect max_c non_consts = function
    | [] -> (max_c, List.rev non_consts)
    | Const c :: _ when Q.equal c Q.one -> (Q.one, [])
    | Const c :: rest -> collect (q_max max_c c) non_consts rest
    | f :: rest -> collect max_c (f :: non_consts) rest
  in
  let max_c, terms = collect Q.zero [] fs in
  if Q.equal max_c Q.one then Const Q.one
  else
    let all_terms =
      if Q.equal max_c Q.zero then terms else Const max_c :: terms
    in
    match all_terms with
    | [] -> Const Q.zero
    | x :: xs -> List.fold_left mk_or x xs



let canonical_sequent_2 (seq : sequent) : sequent =
  let sorted =
    List.sort
      (fun (f1, b1) (f2, b2) ->
        let c = compare_formula f1 f2 in
        if c <> 0 then c else Q.compare b1 b2)
      seq
  in
  let rec dedup acc = function
    | [] -> List.rev acc
    | [ x ] -> List.rev (x :: acc)
    | (f1, b1) :: ((f2, b2) :: rest as tail) ->
        if compare_formula f1 f2 = 0 then dedup acc ((f1, q_min b1 b2) :: rest)
        else dedup ((f1, b1) :: acc) tail
  in
  dedup [] sorted

(* let u (p : string) (gamma : sequent) : formula =
  let memo : (sequent, formula) Hashtbl.t = Hashtbl.create 64 in

  let rec aux (reducible : sequent) (saturated : sequent) : formula =
    match reducible with
    | ((phi, b) as j) :: rest -> (
        match phi with

        | Prop _ | Neg (Prop _) | Box _ | Diamond _ ->
            aux rest (j :: saturated)
        | Const c ->
            mk_and (aux rest saturated) (Const (clamp_01 (Q.sub b c)))
        | Or (chi, eta) ->
            aux ((chi, b) :: (eta, b) :: rest) saturated
        | And (chi, eta) ->
            mk_or
              (aux ((chi, b) :: rest) saturated)
              (aux ((eta, b) :: rest) saturated)
        | ShiftMinus (chi, c) ->
            mk_and (aux ((chi, Q.add b c) :: rest) saturated) (Const (clamp_01 b))
        | ShiftPlus (chi, c) ->
            mk_or
              (aux ((chi, Q.sub b c) :: rest) saturated)
              (mk_and (aux rest saturated) (Const (clamp_01 (Q.sub b Q.one))))
        | Neg _ ->
            failwith "u: input formula must be in Negation Normal Form (NNF)")
    | [] -> (
        match saturated with
        | [] -> Const Q.one
        | _ ->
            let key = canonical_sequent_2 saturated in
            match Hashtbl.find_opt memo key with
            | Some cached -> cached
            | None ->
                let result = compute_saturated key in
                Hashtbl.add memo key result;
                result)

  and compute_saturated (sat_seq : sequent) : formula =
    let pos_p = ref None in
    let neg_p = ref None in
    let other_lits = ref [] in
    let boxes = ref [] in
    let diamonds = ref [] in

    List.iter
      (fun (phi, b) ->
        match phi with
        | Prop q when q = p -> pos_p := Some b
        | Neg (Prop q) when q = p -> neg_p := Some b

        | Prop _ | Neg (Prop _) -> other_lits := (phi, b) :: !other_lits
        | Box sub -> boxes := (sub, b) :: !boxes
        | Diamond sub -> diamonds := (sub, b) :: !diamonds
        | _ -> assert false)
      sat_seq;

    (* C_Γ *)
    let min_bound =
      List.fold_left (fun acc (_, b) -> q_min acc (clamp_01 b)) Q.one sat_seq
    in
    let c_gamma_val =
      match !pos_p, !neg_p with
      | Some b_min, Some d_min ->
          let mid = Q.div_2exp (Q.sub (Q.add b_min d_min) Q.one) 1 in
          q_min min_bound (clamp_01 mid)
      | _ -> min_bound
    in
    let c_gamma = Const c_gamma_val in

    (* L_Γ *)
    let l_gamma =
      List.rev_map
        (fun (ell, b) ->
          let neg_ell =
            match ell with
            | Prop q -> Neg (Prop q)
            | Neg (Prop q) -> Prop q
            | _ -> assert false
          in
          truncated_shift_2 (Q.sub b Q.one) neg_ell)
        !other_lits
      |> big_and_2
    in

    (* Sort ◇ψ_j > d_j and precompute all m+1 prefix lists in O(m) *)
    let sorted_diamonds =
      List.sort (fun (_, d1) (_, d2) -> Q.compare d1 d2) !diamonds
    in
    let m = List.length sorted_diamonds in
    let prefixes = Array.make (m + 1) [] in
    let _ =
      List.fold_left
        (fun (idx, acc) item ->
          let next_acc = item :: acc in
          prefixes.(idx) <- next_acc;
          (idx + 1, next_acc))
        (1, []) sorted_diamonds
    in

    (* Dia^Γ_j using O(1) prefix lookup *)
    let dia_terms =
      List.mapi
        (fun idx (_, dj) ->
          let j = idx + 1 in
          let inner_u = aux prefixes.(j) [] in
          let shifted_inner = truncated_shift_2 (Q.sub Q.one dj) inner_u in
          truncated_shift_2 (Q.sub dj Q.one) (mk_box shifted_inner))
        sorted_diamonds
    in

    (* Box^Γ_{i,j} using O(1) prefix lookup *)
    let d_with_zero = Q.zero :: List.map snd sorted_diamonds in
    let box_terms =
      List.concat_map
        (fun (phi_i, bi) ->
          List.mapi
            (fun j dj ->
              let sub_seq = (phi_i, bi) :: prefixes.(j) in
              let inner_u = aux sub_seq [] in
              let shifted_inner = truncated_shift_2 (Q.sub Q.one bi) inner_u in
              let box_ij =
                truncated_shift_2 (Q.sub bi Q.one) (mk_diamond shifted_inner)
              in
              let mid = Q.div_2exp (Q.sub (Q.add bi dj) Q.one) 1 in
              mk_or box_ij (Const (clamp_01 mid)))
            d_with_zero)
        !boxes
    in

    big_and_2 ([ c_gamma; l_gamma ] @ box_terms @ dia_terms)
  in
  aux gamma [] *)


(** Optimization 5 or something *)
(** Fast custom hash for formulas (avoids polymorphic Hashtbl.hash on Zarith Q.t) *)
let rec hash_formula (phi : formula) : int =
  match phi with
  | Const c -> Hashtbl.hash (0, Q.to_string c)
  | Prop p -> Hashtbl.hash (1, p)
  | Neg s -> Hashtbl.hash (2, hash_formula s)
  | And (l, r) -> Hashtbl.hash (3, hash_formula l, hash_formula r)
  | Or (l, r) -> Hashtbl.hash (4, hash_formula l, hash_formula r)
  | ShiftPlus (s, d) -> Hashtbl.hash (5, hash_formula s, Q.to_string d)
  | ShiftMinus (s, d) -> Hashtbl.hash (6, hash_formula s, Q.to_string d)
  | Box s -> Hashtbl.hash (7, hash_formula s)
  | Diamond s -> Hashtbl.hash (8, hash_formula s)

module SequentKey = struct
  type t = sequent

  let equal (s1 : sequent) (s2 : sequent) : bool =
    let rec eq xs ys =
      match xs, ys with
      | [], [] -> true
      | (f1, b1) :: t1, (f2, b2) :: t2 ->
          Q.equal b1 b2 && compare_formula f1 f2 = 0 && eq t1 t2
      | _ -> false
    in
    eq s1 s2

  let hash (s : sequent) : int =
    List.fold_left
      (fun acc (f, b) -> Hashtbl.hash (acc, hash_formula f, Q.to_string b))
      0 s
end

module SequentTbl = Hashtbl.Make (SequentKey)

let u (p : string) (gamma : sequent) : formula =
  let two = Q.of_int 2 in
  let memo : formula SequentTbl.t = SequentTbl.create 64 in

  let rec aux (reducible : sequent) (saturated : sequent) : formula =
    match reducible with
    | ((phi, b) as j) :: rest ->
        (* Optimization 1 & 2: O(1) range pruning before unpacking [phi] *)
        if Q.leq b Q.zero then Const Q.zero
        else if Q.geq b two then aux rest saturated
        else (
          match phi with

          | Prop _ | Neg (Prop _) | Box _ | Diamond _ ->
              aux rest (j :: saturated)
          | Const c ->
              mk_and (aux rest saturated) (Const (clamp_01 (Q.sub b c)))
          | Or (chi, eta) ->
              aux ((chi, b) :: (eta, b) :: rest) saturated
          | And (chi, eta) ->
              mk_or
                (aux ((chi, b) :: rest) saturated)
                (aux ((eta, b) :: rest) saturated)
          | ShiftMinus (chi, c) ->
              mk_and
                (aux ((chi, Q.add b c) :: rest) saturated)
                (Const (clamp_01 b))
          | ShiftPlus (chi, c) ->
              mk_or
                (aux ((chi, Q.sub b c) :: rest) saturated)
                (mk_and (aux rest saturated) (Const (clamp_01 (Q.sub b Q.one))))
          | Neg _ ->
              failwith "u: input formula must be in Negation Normal Form (NNF)")
    | [] -> (
        match saturated with
        | [] -> Const Q.one
        | _ ->
            let key = canonical_sequent saturated in
            match SequentTbl.find_opt memo key with
            | Some cached -> cached
            | None ->
                let result = compute_saturated key in
                SequentTbl.add memo key result;
                result)

  and compute_saturated (sat_seq : sequent) : formula =
    let pos_p = ref None in
    let neg_p = ref None in
    let other_lits = ref [] in
    let boxes = ref [] in
    let diamonds = ref [] in

    List.iter
      (fun (phi, b) ->
        match phi with
        | Prop q when q = p -> pos_p := Some b
        | Neg (Prop q) when q = p -> neg_p := Some b

        | Prop _ | Neg (Prop _) -> other_lits := (phi, b) :: !other_lits
        | Box sub -> boxes := (sub, b) :: !boxes
        | Diamond sub -> diamonds := (sub, b) :: !diamonds
        | _ -> assert false)
      sat_seq;

    (* C_Γ *)
    let min_bound =
      List.fold_left (fun acc (_, b) -> q_min acc (clamp_01 b)) Q.one sat_seq
    in
    let c_gamma_val =
      match !pos_p, !neg_p with
      | Some b_min, Some d_min ->
          let mid = Q.div_2exp (Q.sub (Q.add b_min d_min) Q.one) 1 in
          q_min min_bound (clamp_01 mid)
      | _ -> min_bound
    in

    (* Optimization 3: short-circuit immediately on conflict before any modal calls *)
    if Q.equal c_gamma_val Q.zero then Const Q.zero
    else
      let c_gamma = Const c_gamma_val in

      (* L_Γ *)
      let l_gamma =
        List.rev_map
          (fun (ell, b) ->
            let neg_ell =
              match ell with
              | Prop q -> Neg (Prop q)
              | Neg (Prop q) -> Prop q
              | _ -> assert false
            in
            truncated_shift_2 (Q.sub b Q.one) neg_ell)
          !other_lits
        |> big_and_2
      in

      (* Sort ◇ψ_j > d_j and precompute all m+1 prefix lists in O(m) *)
      let sorted_diamonds =
        List.sort (fun (_, d1) (_, d2) -> Q.compare d1 d2) !diamonds
      in
      let m = List.length sorted_diamonds in
      let prefixes = Array.make (m + 1) [] in
      let _ =
        List.fold_left
          (fun (idx, acc) item ->
            let next_acc = item :: acc in
            prefixes.(idx) <- next_acc;
            (idx + 1, next_acc))
          (1, []) sorted_diamonds
      in

      (* Dia^Γ_j *)
      let dia_terms =
        List.mapi
          (fun idx (_, dj) ->
            let j = idx + 1 in
            let inner_u = aux prefixes.(j) [] in
            let shifted_inner = truncated_shift_2 (Q.sub Q.one dj) inner_u in
            truncated_shift_2 (Q.sub dj Q.one) (mk_box shifted_inner))
          sorted_diamonds
      in

      (* Box^Γ_{i,j} *)
      let d_with_zero = Q.zero :: List.map snd sorted_diamonds in
      let box_terms =
        List.concat_map
          (fun (phi_i, bi) ->
            List.mapi
              (fun j dj ->
                let sub_seq = (phi_i, bi) :: prefixes.(j) in
                let inner_u = aux sub_seq [] in
                let shifted_inner =
                  truncated_shift_2 (Q.sub Q.one bi) inner_u
                in
                let box_ij =
                  truncated_shift_2 (Q.sub bi Q.one) (mk_diamond shifted_inner)
                in
                let mid = Q.div_2exp (Q.sub (Q.add bi dj) Q.one) 1 in
                mk_or box_ij (Const (clamp_01 mid)))
              d_with_zero)
          !boxes
      in

      big_and_2 ([ c_gamma; l_gamma ] @ box_terms @ dia_terms)
  in
  aux gamma []

  

let exists_p (p : string) (phi : formula) : formula =
  let theta = nnf (Neg phi) in
  u p [ (theta, Q.one) ]

let forall_p (p : string) (phi : formula) : formula =
  nnf (Neg (exists_p p (Neg phi)))


let rec string_of_formula (phi : formula) : string =
  match phi with
  | Const c -> Q.to_string c
  | Prop p -> p
  | Neg sub -> "¬(" ^ string_of_formula sub ^ ")"
  | And (left, right) ->
      "(" ^ string_of_formula left ^ " ∧ " ^ string_of_formula right ^ ")"
  | Or (left, right) ->
      "(" ^ string_of_formula left ^ " ∨ " ^ string_of_formula right ^ ")"
  | ShiftPlus (sub, d) ->
      "(" ^ string_of_formula sub ^ " ⊕ " ^ Q.to_string d ^ ")"
  | ShiftMinus (sub, d) ->
      "(" ^ string_of_formula sub ^ " ⊖ " ^ Q.to_string d ^ ")"
  | Box sub -> "□(" ^ string_of_formula sub ^ ")"
  | Diamond sub -> "◇(" ^ string_of_formula sub ^ ")"
