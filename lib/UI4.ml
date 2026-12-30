open Syntax
open Helper_functions

(** Optimization: C_gamma simplified by reducing to the minimal threshhold 
  constant (conjunction = min). Saves O(N) on calculating C_gamma *)
(*
  TODO: Write more in-depth explanation

  TODO: Test this with cgamma_stress_formula
  Expected result: O(N^2) -> O(N) for calculating C_gamma
*)
let rec u (p : string) (gamma : sequent) : formula =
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
            gamma;

          (* C_Γ: single minimum over all [b]_0^1 and the critical (min_pos_p, min_neg_p) pair *)
          let min_bound =
            List.fold_left (fun acc (_, b) -> q_min acc (clamp_01 b)) Q.one gamma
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

          big_and ([ c_gamma; l_gamma ] @ box_terms @ dia_terms))