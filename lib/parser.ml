open Syntax

type token =
  | TConst of Q.t
  | TProp of string
  | TNeg
  | TAnd
  | TOr
  | TPlus
  | TMinus
  | TBox
  | TDiamond
  | TLParen
  | TRParen
  | TEOF

(** Tokenizer supporting both UTF-8 math symbols and ASCII aliases *)
let tokenize (s : string) : token list =
  let len = String.length s in
  let starts_with idx prefix =
    let plen = String.length prefix in
    idx + plen <= len && String.sub s idx plen = prefix
  in
  let is_digit c = c >= '0' && c <= '9' in
  let is_alpha c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' in
  let is_alnum c = is_alpha c || is_digit c in

  let rec loop i acc =
    if i >= len then List.rev (TEOF :: acc)
    else
      match s.[i] with

      | ' ' | '\t' | '\n' | '\r' -> loop (i + 1) acc
      | '(' -> loop (i + 1) (TLParen :: acc)
      | ')' -> loop (i + 1) (TRParen :: acc)

      | '~' | '!' -> loop (i + 1) (TNeg :: acc)
      | '&' -> loop (i + 1) (TAnd :: acc)

      | '|' -> loop (i + 1) (TOr :: acc)
      | '+' -> loop (i + 1) (TPlus :: acc)
      | '-' -> loop (i + 1) (TMinus :: acc)
      | _ when starts_with i "¬" -> loop (i + String.length "¬") (TNeg :: acc)
      | _ when starts_with i "∧" -> loop (i + String.length "∧") (TAnd :: acc)
      | _ when starts_with i "∨" -> loop (i + String.length "∨") (TOr :: acc)
      | _ when starts_with i "⊕" -> loop (i + String.length "⊕") (TPlus :: acc)
      | _ when starts_with i "⊖" -> loop (i + String.length "⊖") (TMinus :: acc)
      | _ when starts_with i "□" -> loop (i + String.length "□") (TBox :: acc)
      | _ when starts_with i "◇" -> loop (i + String.length "◇") (TDiamond :: acc)
      | _ when starts_with i "/\\" -> loop (i + 2) (TAnd :: acc)
      | _ when starts_with i "\\/" -> loop (i + 2) (TOr :: acc)
      | _ when starts_with i "[]" -> loop (i + 2) (TBox :: acc)
      | _ when starts_with i "<>" -> loop (i + 2) (TDiamond :: acc)
      | c when is_digit c ->
          (* Read integer part *)
          let j = ref i in
          while !j < len && is_digit s.[!j] do incr j done;
          let num_str = String.sub s i (!j - i) in
          if !j < len && s.[!j] = '/' then begin
            (* Fraction: p/q *)
            incr j;
            let k = !j in
            while !j < len && is_digit s.[!j] do incr j done;
            if k = !j then failwith "formula_of_string: invalid fraction";
            let den_str = String.sub s k (!j - k) in
            let q = Q.make (Z.of_string num_str) (Z.of_string den_str) in
            loop !j (TConst q :: acc)
          end else if !j < len && s.[!j] = '.' then begin
            (* Decimal: e.g. 0.5 -> 5/10 *)
            incr j;
            let k = !j in
            while !j < len && is_digit s.[!j] do incr j done;
            if k = !j then failwith "formula_of_string: invalid decimal";
            let frac_str = String.sub s k (!j - k) in
            let scale = Z.pow (Z.of_int 10) (String.length frac_str) in
            let num = Z.of_string (num_str ^ frac_str) in
            loop !j (TConst (Q.make num scale) :: acc)
          end else
            loop !j (TConst (Q.of_string num_str) :: acc)
      | c when is_alpha c ->
          let j = ref i in
          while !j < len && is_alnum s.[!j] do incr j done;
          let name = String.sub s i (!j - i) in
          loop !j (TProp name :: acc)
      | c ->
          failwith (Printf.sprintf "formula_of_string: unexpected character '%c' at index %d" c i)
  in
  loop 0 []

(** Recursive-descent parser with precedence:
    Or (lowest) < And < ShiftPlus/ShiftMinus < Prefix (¬, □, ◇) < Atom/Parens *)
let formula_of_string (s : string) : formula =
  let rec parse_or toks =
    let left, rest = parse_and toks in
    parse_or_tail left rest
  and parse_or_tail left = function
    | TOr :: rest ->
        let right, rest' = parse_and rest in
        parse_or_tail (Or (left, right)) rest'
    | toks -> (left, toks)

  and parse_and toks =
    let left, rest = parse_shift toks in
    parse_and_tail left rest
  and parse_and_tail left = function
    | TAnd :: rest ->
        let right, rest' = parse_shift rest in
        parse_and_tail (And (left, right)) rest'
    | toks -> (left, toks)

  and parse_shift toks =
    let left, rest = parse_prefix toks in
    parse_shift_tail left rest
  and parse_shift_tail left = function
    | TPlus :: TConst d :: rest ->
        parse_shift_tail (ShiftPlus (left, d)) rest
    | TMinus :: TConst d :: rest ->
        parse_shift_tail (ShiftMinus (left, d)) rest

    | (TPlus | TMinus) :: _ ->
        failwith "formula_of_string: shift operator (⊕/⊖) must be followed by a rational constant"
    | toks -> (left, toks)

  and parse_prefix = function
    | TNeg :: rest ->
        let sub, rest' = parse_prefix rest in
        (Neg sub, rest')
    | TBox :: rest ->
        let sub, rest' = parse_prefix rest in
        (Box sub, rest')
    | TDiamond :: rest ->
        let sub, rest' = parse_prefix rest in
        (Diamond sub, rest')
    | toks -> parse_atom toks

  and parse_atom = function
    | TConst c :: rest -> (Const c, rest)
    | TProp p :: rest -> (Prop p, rest)
    | TLParen :: rest -> (
        let inner, rest' = parse_or rest in
        match rest' with
        | TRParen :: rest'' -> (inner, rest'')
        | _ -> failwith "formula_of_string: missing closing ')'")
    | _ -> failwith "formula_of_string: expected atom, constant, or '('"
  in

  match parse_or (tokenize s) with
  | phi, [ TEOF ] -> phi
  | _, _ -> failwith "formula_of_string: unexpected trailing tokens"
