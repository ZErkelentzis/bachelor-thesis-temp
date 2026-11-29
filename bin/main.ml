open Uniform_interpolant.Syntax

let rec string_of_formula (phi : formula) : string =
  match phi with
  | Top -> "⊤"
  | Bot -> "⊥"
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



let () =
  let f = Box (And (Prop "p", Neg (Prop "q"))) in
  print_endline ("Formula: " ^ string_of_formula f)
