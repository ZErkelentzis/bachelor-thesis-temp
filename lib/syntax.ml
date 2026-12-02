type formula =
  | Const of Q.t                   (* c ∈ [0,1] ∩ ℚ *)
  | Prop of string                 (* p, q *)
  | Neg of formula                 (* ¬φ *)
  | And of formula * formula       (* φ ∧ ψ *)
  | Or of formula * formula        (* φ ∨ ψ *)
  | ShiftPlus of formula * Q.t     (* φ ⊕ d *)
  | ShiftMinus of formula * Q.t    (* φ ⊖ d *)
  | Box of formula                 (* □φ *)
  | Diamond of formula             (* ◇φ *)

