open Syntax

(** A strict lower-bound judgement: φ > b *)
type judgement = formula * Q.t

(** A sequent Γ is a list of strict judgements *)
type sequent = judgement list

(** Computes the negation normal form (NNF) of a formula [phi] *)
let nnf (phi : formula) : formula =
  let rec aux (is_neg : bool) (f : formula) : formula =
    match is_neg, f with
    (* Flip polarity when encountering Neg *)
    | _, Neg sub -> aux (not is_neg) sub

    (* Constants *)
    | false, Const c -> Const c
    | true,  Const c -> Const (Q.sub Q.one c)

    (* Propositions *)
    | false, Prop p -> Prop p
    | true,  Prop p -> Neg (Prop p)

    (* Conjunction & Disjunction *)
    | false, And (l, r) -> And (aux false l, aux false r)
    | true,  And (l, r) -> Or  (aux true l,  aux true r)
    | false, Or  (l, r) -> Or  (aux false l, aux false r)
    | true,  Or  (l, r) -> And (aux true l,  aux true r)

    (* Shifts *)
    | false, ShiftPlus  (sub, d) -> ShiftPlus  (aux false sub, d)
    | true,  ShiftPlus  (sub, d) -> ShiftMinus (aux true sub,  d)
    | false, ShiftMinus (sub, d) -> ShiftMinus (aux false sub, d)
    | true,  ShiftMinus (sub, d) -> ShiftPlus  (aux true sub,  d)

    (* Modalities *)
    | false, Box     sub -> Box     (aux false sub)
    | true,  Box     sub -> Diamond (aux true sub)
    | false, Diamond sub -> Diamond (aux false sub)
    | true,  Diamond sub -> Box     (aux true sub)
  in
  aux false phi

let rec string_of_formula (phi : formula) : string =
  match phi with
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

(** Clamps a rational [b] to the unit interval, i.e., [b]_0^1 *)
let clamp_01 (b : Q.t) : Q.t =
  if Q.leq b Q.zero then Q.zero
  else if Q.geq b Q.one then Q.one
  else b

(** Truncated shift S_t(phi) for t ∈ ℚ:
    - t ≤ -1     -> 0
    - -1 < t < 0 -> phi ⊖ (-t)
    - t = 0      -> phi
    - 0 < t < 1  -> phi ⊕ t
    - t ≥ 1      -> 1
*)
let truncated_shift (t : Q.t) (phi : formula) : formula =
  let neg_one = Q.neg Q.one in
  if Q.leq t neg_one then
    Const Q.zero
  else if Q.lt t Q.zero then
    ShiftMinus (phi, Q.neg t)
  else if Q.equal t Q.zero then
    phi
  else if Q.lt t Q.one then
    ShiftPlus (phi, t)
  else
    Const Q.one

(** Empty conjunction = 1, empty disjunction = 0 *)
let big_and (fs : formula list) : formula =
  match fs with
  | [] -> Const Q.one
  | x :: xs -> List.fold_left (fun acc f -> And (acc, f)) x xs

let big_or (fs : formula list) : formula =
  match fs with
  | [] -> Const Q.zero
  | x :: xs -> List.fold_left (fun acc f -> Or (acc, f)) x xs

let exists_p (p : string) (phi : formula) (u : string -> sequent -> formula) : formula =
  let theta = nnf (Neg phi) in
  u p [ (theta, Q.one) ]

let forall_p (p : string) (phi : formula) (u : string -> sequent -> formula) : formula =
  Neg (exists_p p (Neg phi) u)

(** Returns the first reducible propositional judgement (non-literal, non-modal)
    along with the remaining sequent Γ *)
let rec extract_reducible (gamma : sequent) : (judgement * sequent) option =
  match gamma with
  | [] -> None
  | ((phi, _) as j) :: rest -> (
      match phi with
      | Const _ | And _ | Or _ | ShiftPlus _ | ShiftMinus _ ->
          Some (j, rest)
      | Prop _ | Neg (Prop _) | Box _ | Diamond _ -> (
          match extract_reducible rest with
          | None -> None
          | Some (found, rest') -> Some (found, j :: rest'))
      | Neg _ ->
          failwith "u: input formula must be in Negation Normal Form (NNF)")
