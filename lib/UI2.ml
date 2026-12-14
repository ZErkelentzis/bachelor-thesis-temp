open Syntax
open Helper_functions

(** Optimization: extract_reducible function replaced with two-list workqueue. Saves O(N) overhead *)
(*
On every propositional step, extract_reducible scans from the head of gamma past already-reduced 
literals and modalities O(N) per step, leading to O(N^2) list traversal overhead along a single 
propositional branch. Solution: Split the state into two lists. reducible (uninspected or newly
unpacked judgements) and saturated (literals and Box/Diamond judgements). Popping the head of 
reducible and moving it to saturated or unpacking it is strictly O(1) per step.

TODO: Test this with workqueue_stress_formula
Expected result: O(N^2) -> O(N) in overhead
*)
let u2 (p : string) (gamma : sequent) : formula =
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
            Or (aux ((chi, b) :: rest) saturated, aux ((eta, b) :: rest) saturated)
        | ShiftMinus (chi, c) ->
            And (aux ((chi, Q.add b c) :: rest) saturated, Const (clamp_01 b))
        | ShiftPlus (chi, c) ->
            Or( aux ((chi, Q.sub b c) :: rest) saturated,
                And (aux rest saturated, Const (clamp_01 (Q.sub b Q.one))) )
        | Neg _ ->
            failwith "u2: input formula must be in Negation Normal Form (NNF)")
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
  aux gamma []