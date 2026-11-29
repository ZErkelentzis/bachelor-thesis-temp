open Uniform_interpolant.Syntax

(* Pretty-print a formula to a string *)
let rec string_of_formula phi =
  match phi with
  | Prop p -> p
  | Const c -> string_of_float c
  | Neg sub -> "¬(" ^ string_of_formula sub ^ ")"
  | And (left, right) ->
      "(" ^ string_of_formula left ^ " ∧ " ^ string_of_formula right ^ ")"
  | Box sub -> "□(" ^ string_of_formula sub ^ ")"


let () =
  let f = Box (And (Prop "p", Neg (Prop "q"))) in
  print_endline ("Formula: " ^ string_of_formula f)
