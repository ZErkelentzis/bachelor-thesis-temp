open Uniform_interpolant.Syntax
open Uniform_interpolant.Helper_functions
open Uniform_interpolant.Parser
open Uniform_interpolant.UI3

(* ∧ ∨ ⊕ ⊖ □ ◇ *)

let () =
  let f =  "((p + 1/5) /\\ (~p + 1/10)) /\\ ([] (p + 1/4) - 1/10) /\\ (<> (~p /\\ q) - 1/5) /\\ <> ((~p + 1/10) /\\ <> (p /\\ r))" in
  let phi = formula_of_string f in
  let interpolant = exists_p "p" phi u in
  (* expected: (((13/20 ∧ ◇(◇r)) ∧ (◇(5/8 ∧ ◇r) ∨ 9/20)) ∧ (◇q ⊖ 1/5)) ∧ ((◇(27/40 ∧ q) ⊖ 1/5) ∨ 7/20) *)
  print_endline ("Formula: " ^ string_of_formula interpolant);
