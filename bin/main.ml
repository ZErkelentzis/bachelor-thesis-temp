open Uniform_interpolant.Syntax
open Uniform_interpolant.Functions



let () =
  let f = Box (And (Prop "p", Neg (Prop "q"))) in
  print_endline ("Formula: " ^ string_of_formula f)
