open Uniform_interpolant.Syntax
open Uniform_interpolant.Functions

let run_test name input expected =
  let actual = nnf input in
  let actual_str = string_of_formula actual in
  let expected_str = string_of_formula expected in
  if actual = expected then
    Printf.printf "[PASS] %s\n       Result: %s\n\n" name actual_str
  else begin
    Printf.printf "[FAIL] %s\n       Expected: %s\n       Got:      %s\n\n"
      name expected_str actual_str;
    exit 1
  end

let () =
  let half = Q.make (Z.of_int 1) (Z.of_int 2) in
  let quarter = Q.make (Z.of_int 1) (Z.of_int 4) in
  let three_quarters = Q.make (Z.of_int 3) (Z.of_int 4) in

  (* 1. Double negation and atomic proposition *)
  run_test "Double negation on atom"
    (Neg (Neg (Prop "p")))
    (Prop "p");

  (* 2. Negated constant: ¬(1/4) -> 3/4 *)
  run_test "Negated rational constant"
    (Neg (Const quarter))
    (Const three_quarters);

  (* 3. De Morgan's Law: ¬(p ∧ ¬q) -> ¬p ∨ q *)
  run_test "De Morgan on conjunction"
    (Neg (And (Prop "p", Neg (Prop "q"))))
    (Or (Neg (Prop "p"), Prop "q"));

  (* 4. Shift duality: ¬(p ⊕ 1/2) -> ¬p ⊖ 1/2 *)
  run_test "Negated ShiftPlus"
    (Neg (ShiftPlus (Prop "p", half)))
    (ShiftMinus (Neg (Prop "p"), half));

  (* 5. Modal duality: ¬□(p ∨ q) -> ◇(¬p ∧ ¬q) *)
  run_test "Negated Box over disjunction"
    (Neg (Box (Or (Prop "p", Prop "q"))))
    (Diamond (And (Neg (Prop "p"), Neg (Prop "q"))));

  (* 6. Deeply nested mixed formula: ¬◇((p ⊖ 1/4) ∧ ¬(1/2)) -> □((¬p ⊕ 1/4) ∨ 1/2) *)
  run_test "Deeply nested mixed operators"
    (Neg (Diamond (And (ShiftMinus (Prop "p", quarter), Neg (Const half)))))
    (Box (Or (ShiftPlus (Neg (Prop "p"), quarter), Const half)))
