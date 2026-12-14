open Uniform_interpolant.Syntax
open Uniform_interpolant.Helper_functions

(** Generates: (q_1 ∧ ... ∧ q_k) ∧ ((p ⊖ 1/(k+1)) ∧ ... ∧ (p ⊖ k/(k+1)))
    When negated for exists_p, θ = (¬q_1 ∨ ... ∨ ¬q_k) ∨ ((¬p ⊕ 1/(k+1)) ∨ ... ∨ (¬p ⊕ k/(k+1)))
    forces V0 to scan past k literals k times, while V1 moves them to [saturated] once. *)
(* test with k = 100, k = 500, or k = 1000 *)
    let make_workqueue_stress_formula (k : int) : formula =
  let den = Z.of_int (k + 1) in
  let lits =
    List.init k (fun i -> Prop (Printf.sprintf "q_%d" i))
  in
  let shifts =
    List.init k (fun i ->
        let c = Q.make (Z.of_int (i + 1)) den in
        ShiftMinus (Prop "p", c))
  in
  match lits @ shifts with
  | [] -> Const Q.one
  | x :: xs -> List.fold_left (fun acc f -> And (acc, f)) x xs

(** Generates: (p ⊕ 1/(k+1)) ∧ ... ∧ (p ⊕ k/(k+1)) ∧ (¬p ⊕ 1/(k+1)) ∧ ... ∧ (¬p ⊕ k/(k+1)) *)
(* test with k = 50, k = 200, or k = 500 *)
let make_cgamma_stress_formula (k : int) : formula =
  let den = Z.of_int (k + 1) in
  let pos_terms =
    List.init k (fun i ->
        let c = Q.make (Z.of_int (i + 1)) den in
        ShiftPlus (Prop "p", c))
  in
  let neg_terms =
    List.init k (fun i ->
        let c = Q.make (Z.of_int (i + 1)) den in
        ShiftPlus (Neg (Prop "p"), c))
  in
  match pos_terms @ neg_terms with
  | [] -> Const Q.one
  | x :: xs -> List.fold_left (fun acc f -> And (acc, f)) x xs
