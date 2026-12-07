open Uniform_interpolant.Syntax
open Uniform_interpolant.Functions

(** --- Fuzzy Kripke Model Evaluator (Section 3, Page 5) --- *)

type model = {
  worlds : int list;
  rel : int -> int -> Q.t;          (* R_M(w, v) ∈ [0, 1] *)
  val_at : string -> int -> Q.t;    (* V_M(p, w) ∈ [0, 1] *)
}

let q_min a b = if Q.leq a b then a else b
let q_max a b = if Q.geq a b then a else b

let rec eval (m : model) (w : int) (phi : formula) : Q.t =
  match phi with
  | Const c -> c
  | Prop p -> m.val_at p w
  | Neg sub -> Q.sub Q.one (eval m w sub)
  | And (l, r) -> q_min (eval m w l) (eval m w r)
  | Or (l, r) -> q_max (eval m w l) (eval m w r)
  | ShiftPlus (sub, d) -> clamp_01 (Q.add (eval m w sub) d)
  | ShiftMinus (sub, d) -> clamp_01 (Q.sub (eval m w sub) d)
  | Diamond sub ->
      List.fold_left
        (fun acc v -> q_max acc (q_min (m.rel w v) (eval m v sub)))
        Q.zero m.worlds
  | Box sub ->
      List.fold_left
        (fun acc v ->
          q_min acc (q_max (Q.sub Q.one (m.rel w v)) (eval m v sub)))
        Q.one m.worlds

(** --- Syntactic Checkers (NNF & p-freeness) --- *)

let rec is_nnf (phi : formula) : bool =
  match phi with

  | Const _ | Prop _ | Neg (Prop _) -> true
  | Neg _ -> false

  | And (l, r) | Or (l, r) -> is_nnf l && is_nnf r
  | ShiftPlus (s, _) | ShiftMinus (s, _) | Box s | Diamond s -> is_nnf s

let rec is_free_of (p : string) (phi : formula) : bool =
  match phi with
  | Const _ -> true
  | Prop q -> q <> p

  | Neg s | ShiftPlus (s, _) | ShiftMinus (s, _) | Box s | Diamond s ->
      is_free_of p s

  | And (l, r) | Or (l, r) -> is_free_of p l && is_free_of p r

(** --- Test Runner --- *)

let assert_true name cond msg =
  if cond then Printf.printf "[PASS] %s\n" name
  else begin
    Printf.printf "[FAIL] %s: %s\n" name msg;
    exit 1
  end

let assert_q_eq name ~expected ~actual =
  if Q.equal expected actual then
    Printf.printf "[PASS] %s (value = %s)\n" name (Q.to_string actual)
  else begin
    Printf.printf "[FAIL] %s: expected %s, got %s\n"
      name (Q.to_string expected) (Q.to_string actual);
    exit 1
  end

let () =
  let half = Q.make (Z.of_int 1) (Z.of_int 2) in
  let quarter = Q.make (Z.of_int 1) (Z.of_int 4) in
  let three_quarters = Q.make (Z.of_int 3) (Z.of_int 4) in
  let point_two = Q.make (Z.of_int 1) (Z.of_int 5) in
  let point_seven = Q.make (Z.of_int 7) (Z.of_int 10) in

  (* Dummy 1-world model for evaluating constant formulas *)
  let trivial_model =
    { worlds = [ 0 ]; rel = (fun _ _ -> Q.zero); val_at = (fun _ _ -> Q.zero) }
  in

  (* Test 1: Paper's classic counterexample from Page 4:
     ∃p. (p ∧ ¬p) should be semantically equivalent to 1/2 *)
  let f1 = And (Prop "p", Neg (Prop "p")) in
  let ui1 = exists_p "p" f1 in
  assert_true "Test 1a: ∃p.(p ∧ ¬p) is p-free & NNF"
    (is_free_of "p" ui1 && is_nnf ui1)
    (string_of_formula ui1);
  assert_q_eq "Test 1b: ∃p.(p ∧ ¬p) ≡ 1/2"
    ~expected:half
    ~actual:(eval trivial_model 0 ui1);

  (* Test 2: Eliminating p when phi does NOT mention p at all:
     ∃p. (q ⊕ 1/4) should be semantically equivalent to q ⊕ 1/4 *)
  let f2 = ShiftPlus (Prop "q", quarter) in
  let ui2 = exists_p "p" f2 in
  let m_q =
    {
      worlds = [ 0 ];
      rel = (fun _ _ -> Q.zero);
      val_at = (fun atom _ -> if atom = "q" then half else Q.zero);
    }
  in
  assert_q_eq "Test 2: ∃p.(q ⊕ 1/4) preserves q-formula when q=1/2"
    ~expected:three_quarters
    ~actual:(eval m_q 0 ui2);

  (* Test 3: Propositional elimination with shifts:
     phi = p ∧ (q ⊖ p) is NOT in our syntax, so test non-expansive shift:
     phi = (p ⊕ 1/4) ∧ (¬p ⊕ 1/4) -> sup_p min(p+1/4, 1-p+1/4) = 3/4 *)
  let f3 = And (ShiftPlus (Prop "p", quarter), ShiftPlus (Neg (Prop "p"), quarter)) in
  let ui3 = exists_p "p" f3 in
  assert_q_eq "Test 3: ∃p.((p ⊕ 1/4) ∧ (¬p ⊕ 1/4)) ≡ 3/4"
    ~expected:three_quarters
    ~actual:(eval trivial_model 0 ui3);

  (* Test 4: Modal elimination (Box + Diamond interaction):
     phi = □p ∧ ◇(¬p ∧ q)
     Semantically, |= □p ∧ ◇(¬p ∧ q) ≤ ◇q (and with fuzzy min, max_p min(□p, ◇(¬p ∧ q))):
     Check Theorem 7.1 soundness (|= phi ≤ ∃p. phi) and upper bound (|= ∃p. phi ≤ ◇q)
     across a 2-world model! *)
  let f4 = And (Box (Prop "p"), Diamond (And (Neg (Prop "p"), Prop "q"))) in
  let ui4 = exists_p "p" f4 in
  assert_true "Test 4a: ∃p.(□p ∧ ◇(¬p ∧ q)) is p-free & NNF"
    (is_free_of "p" ui4 && is_nnf ui4)
    (string_of_formula ui4);

  let modal_model =
    {
      worlds = [ 0; 1 ];
      rel = (fun w v -> if w = 0 && v = 1 then point_seven else Q.zero);
      val_at =
        (fun atom v ->
          match atom, v with
          | "p", 1 -> half
          | "q", 1 -> three_quarters
          | _ -> point_two);
    }
  in
  let v_phi = eval modal_model 0 f4 in
  let v_ui4 = eval modal_model 0 ui4 in
  let v_dia_q = eval modal_model 0 (Diamond (Prop "q")) in
  assert_true "Test 4b: |= phi ≤ ∃p. phi at world 0"
    (Q.leq v_phi v_ui4)
    (Printf.sprintf "phi=%s > ui=%s" (Q.to_string v_phi) (Q.to_string v_ui4));
  assert_true "Test 4c: |= ∃p. phi ≤ ◇q at world 0"
    (Q.leq v_ui4 v_dia_q)
    (Printf.sprintf "ui=%s > ◇q=%s" (Q.to_string v_ui4) (Q.to_string v_dia_q));

  (* Test 5: Pre-interpolant duality (Remark 7.2): |= ∀p. phi ≤ phi *)
  let all4 = forall_p "p" f4 in
  let v_all4 = eval modal_model 0 all4 in
  assert_true "Test 5: |= ∀p. phi ≤ phi at world 0"
    (Q.leq v_all4 v_phi && is_free_of "p" all4)
    (Printf.sprintf "∀p.phi=%s > phi=%s" (Q.to_string v_all4) (Q.to_string v_phi))
