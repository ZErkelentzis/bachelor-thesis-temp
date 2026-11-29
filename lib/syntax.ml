(* Comparison operators: >=, >, <=, < *)
type op =
  | Ge
  | Gt
  | Le
  | Lt

(* Q.t is an exact rational number from the zarith library *)
type formula =
  | Top                            (* ⊤ / 1 *)
  | Bot                            (* ⊥ / 0 *)
  | Const of Q.t                   (* c ∈ [0,1] ∩ ℚ *)
  | Prop of string                 (* p, q *)
  | Neg of formula                 (* ¬φ *)
  | And of formula * formula       (* φ ∧ ψ *)
  | Or of formula * formula        (* φ ∨ ψ *)
  | ShiftPlus of formula * Q.t     (* φ ⊕ d *)
  | ShiftMinus of formula * Q.t    (* φ ⊖ d *)
  | Box of formula                 (* □φ *)
  | Diamond of formula             (* ◇φ *)

