
type __ = Obj.t

type bool =
| True
| False

(** val negb : bool -> bool **)

let negb = function
| True -> False
| False -> True

type nat =
| O
| S of nat

type 'a option =
| Some of 'a
| None

type ('a, 'b) prod =
| Pair of 'a * 'b

(** val fst : ('a1, 'a2) prod -> 'a1 **)

let fst = function
| Pair (x, _) -> x

(** val snd : ('a1, 'a2) prod -> 'a2 **)

let snd = function
| Pair (_, y) -> y

type 'a list =
| Nil
| Cons of 'a * 'a list

(** val length : 'a1 list -> nat **)

let rec length = function
| Nil -> O
| Cons (_, l') -> S (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | Nil -> m
  | Cons (a, l1) -> Cons (a, (app l1 m))

(** val add : nat -> nat -> nat **)

let rec add n m =
  match n with
  | O -> m
  | S p -> S (add p m)

(** val mul : nat -> nat -> nat **)

let rec mul n m =
  match n with
  | O -> O
  | S p -> add m (mul p m)

(** val sub : nat -> nat -> nat **)

let rec sub n m =
  match n with
  | O -> n
  | S k -> (match m with
            | O -> n
            | S l -> sub k l)

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  match b1 with
  | True -> b2
  | False -> (match b2 with
              | True -> False
              | False -> True)

module Nat =
 struct
  (** val sub : nat -> nat -> nat **)

  let rec sub n m =
    match n with
    | O -> n
    | S k -> (match m with
              | O -> n
              | S l -> sub k l)

  (** val eqb : nat -> nat -> bool **)

  let rec eqb n m =
    match n with
    | O -> (match m with
            | O -> True
            | S _ -> False)
    | S n' -> (match m with
               | O -> False
               | S m' -> eqb n' m')

  (** val leb : nat -> nat -> bool **)

  let rec leb n m =
    match n with
    | O -> True
    | S n' -> (match m with
               | O -> False
               | S m' -> leb n' m')

  (** val ltb : nat -> nat -> bool **)

  let ltb n m =
    leb (S n) m

  (** val max : nat -> nat -> nat **)

  let rec max n m =
    match n with
    | O -> m
    | S n' -> (match m with
               | O -> n
               | S m' -> S (max n' m'))

  (** val divmod : nat -> nat -> nat -> nat -> (nat, nat) prod **)

  let rec divmod x y q u =
    match x with
    | O -> Pair (q, u)
    | S x' ->
      (match u with
       | O -> divmod x' y (S q) y
       | S u' -> divmod x' y q u')

  (** val div : nat -> nat -> nat **)

  let div x y = match y with
  | O -> y
  | S y' -> fst (divmod x y' O y')

  (** val modulo : nat -> nat -> nat **)

  let modulo x = function
  | O -> x
  | S y' -> sub y' (snd (divmod x y' O y'))
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| Nil -> Nil
| Cons (a, l0) -> Cons ((f a), (map f l0))

(** val seq : nat -> nat -> nat list **)

let rec seq start = function
| O -> Nil
| S len0 -> Cons (start, (seq (S start) len0))

(** val nth_error : 'a1 list -> nat -> 'a1 option **)

let rec nth_error l = function
| O -> (match l with
        | Nil -> None
        | Cons (x, _) -> Some x)
| S n0 -> (match l with
           | Nil -> None
           | Cons (_, l') -> nth_error l' n0)

(** val rev : 'a1 list -> 'a1 list **)

let rec rev = function
| Nil -> Nil
| Cons (x, l') -> app (rev l') (Cons (x, Nil))

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| Nil -> Nil
| Cons (x, l0) -> app (f x) (flat_map f l0)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| Nil -> False
| Cons (a, l0) -> (match f a with
                   | True -> True
                   | False -> existsb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| Nil -> Nil
| Cons (x, l0) ->
  (match f x with
   | True -> Cons (x, (filter f l0))
   | False -> filter f l0)

(** val find : ('a1 -> bool) -> 'a1 list -> 'a1 option **)

let rec find f = function
| Nil -> None
| Cons (x, tl) -> (match f x with
                   | True -> Some x
                   | False -> find f tl)

(** val combine : 'a1 list -> 'a2 list -> ('a1, 'a2) prod list **)

let rec combine l l' =
  match l with
  | Nil -> Nil
  | Cons (x, tl) ->
    (match l' with
     | Nil -> Nil
     | Cons (y, tl') -> Cons ((Pair (x, y)), (combine tl tl')))

type ascii =
| Ascii of bool * bool * bool * bool * bool * bool * bool * bool

(** val eqb0 : ascii -> ascii -> bool **)

let eqb0 a b =
  let Ascii (a0, a1, a2, a3, a4, a5, a6, a7) = a in
  let Ascii (b0, b1, b2, b3, b4, b5, b6, b7) = b in
  (match match match match match match match eqb a0 b0 with
                                       | True -> eqb a1 b1
                                       | False -> False with
                                 | True -> eqb a2 b2
                                 | False -> False with
                           | True -> eqb a3 b3
                           | False -> False with
                     | True -> eqb a4 b4
                     | False -> False with
               | True -> eqb a5 b5
               | False -> False with
         | True -> eqb a6 b6
         | False -> False with
   | True -> eqb a7 b7
   | False -> False)

type string =
| EmptyString
| String of ascii * string

(** val eqb1 : string -> string -> bool **)

let rec eqb1 s1 s2 =
  match s1 with
  | EmptyString ->
    (match s2 with
     | EmptyString -> True
     | String (_, _) -> False)
  | String (c1, s1') ->
    (match s2 with
     | EmptyString -> False
     | String (c2, s2') ->
       (match eqb0 c1 c2 with
        | True -> eqb1 s1' s2'
        | False -> False))

(** val append : string -> string -> string **)

let rec append s1 s2 =
  match s1 with
  | EmptyString -> s2
  | String (c, s1') -> String (c, (append s1' s2))

module DLX =
 struct
  type coq_Col = string

  type coq_Color = ascii option

  type coq_Item = { col : coq_Col; color : coq_Color }

  (** val col : coq_Item -> coq_Col **)

  let col i =
    i.col

  (** val color : coq_Item -> coq_Color **)

  let color i =
    i.color

  type coq_Row = coq_Item list

  type coq_Problem = { primary : coq_Col list; secondary : coq_Col list;
                       rows : coq_Row list }

  (** val primary : coq_Problem -> coq_Col list **)

  let primary p =
    p.primary

  (** val rows : coq_Problem -> coq_Row list **)

  let rows p =
    p.rows

  (** val item_matches_col : coq_Col -> coq_Item -> bool **)

  let item_matches_col c it =
    eqb1 c it.col

  (** val row_has_col : coq_Col -> coq_Row -> bool **)

  let row_has_col c r =
    existsb (item_matches_col c) r

  (** val row_color_for : coq_Col -> coq_Row -> coq_Color **)

  let row_color_for c r =
    match find (item_matches_col c) r with
    | Some it -> it.color
    | None -> None

  (** val compatible_on_col : coq_Col -> coq_Row -> coq_Row -> bool **)

  let compatible_on_col c chosen candidate =
    match row_color_for c chosen with
    | Some a ->
      (match row_color_for c candidate with
       | Some b -> eqb0 a b
       | None -> True)
    | None -> True

  (** val conflicts_with : coq_Row -> coq_Row -> bool **)

  let conflicts_with chosen candidate =
    existsb (fun it ->
      let c = it.col in
      (match row_has_col c candidate with
       | True ->
         (match it.color with
          | Some _ -> negb (compatible_on_col c chosen candidate)
          | None -> True)
       | False -> False))
      chosen

  (** val remove_conflicting_rows :
      coq_Row -> coq_Row list -> coq_Row list **)

  let remove_conflicting_rows chosen rs =
    filter (fun r -> negb (conflicts_with chosen r)) rs

  (** val remove_primary_cols_covered_by :
      coq_Row -> coq_Col list -> coq_Col list **)

  let remove_primary_cols_covered_by r ps =
    filter (fun c -> negb (row_has_col c r)) ps

  (** val column_len : coq_Col -> coq_Row list -> nat **)

  let column_len c rs =
    length (filter (row_has_col c) rs)

  (** val best_column_aux :
      coq_Col list -> coq_Row list -> coq_Col option -> nat -> coq_Col option **)

  let rec best_column_aux ps rs best bestLen =
    match ps with
    | Nil -> best
    | Cons (c, cs) ->
      let len = column_len c rs in
      (match Nat.leb len bestLen with
       | True -> best_column_aux cs rs (Some c) len
       | False -> best_column_aux cs rs best bestLen)

  (** val best_column : coq_Col list -> coq_Row list -> coq_Col option **)

  let best_column ps rs =
    best_column_aux ps rs None (S (length rs))

  (** val search_fuel :
      nat -> coq_Col list -> coq_Row list -> coq_Row list -> coq_Row list list **)

  let rec search_fuel fuel ps rs chosen =
    match fuel with
    | O -> Nil
    | S fuel' ->
      (match ps with
       | Nil -> Cons ((rev chosen), Nil)
       | Cons (_, _) ->
         (match best_column ps rs with
          | Some c ->
            let candidates = filter (row_has_col c) rs in
            flat_map (fun r ->
              let ps' = remove_primary_cols_covered_by r ps in
              let rs' = remove_conflicting_rows r rs in
              search_fuel fuel' ps' rs' (Cons (r, chosen))) candidates
          | None -> Nil))

  (** val solve : nat -> coq_Problem -> coq_Row list list **)

  let solve fuel p =
    search_fuel fuel p.primary p.rows Nil
 end

module DLXGeneric =
 struct
  type coq_EqType =
    __ -> __ -> bool
    (* singleton inductive, whose constructor was Build_EqType *)

  type carrier = __

  (** val eqb : coq_EqType -> carrier -> carrier -> bool **)

  let eqb e =
    e

  type coq_Col = carrier

  type coq_Row = coq_Col list

  type coq_Problem = { primary : coq_Col list; secondary : coq_Col list;
                       rows : coq_Row list }

  (** val primary : coq_EqType -> coq_Problem -> coq_Col list **)

  let primary _ p =
    p.primary

  (** val rows : coq_EqType -> coq_Problem -> coq_Row list **)

  let rows _ p =
    p.rows

  (** val row_has_col : coq_EqType -> coq_Col -> coq_Row -> bool **)

  let row_has_col e c r =
    existsb (e c) r

  (** val remove_conflicting_rows :
      coq_EqType -> coq_Row -> coq_Row list -> coq_Row list **)

  let remove_conflicting_rows e chosen rs =
    filter (fun r -> negb (existsb (fun c -> row_has_col e c r) chosen)) rs

  (** val remove_primary_cols_covered_by :
      coq_EqType -> coq_Row -> coq_Col list -> coq_Col list **)

  let remove_primary_cols_covered_by e r ps =
    filter (fun c -> negb (row_has_col e c r)) ps

  (** val column_len : coq_EqType -> coq_Col -> coq_Row list -> nat **)

  let column_len e c rs =
    length (filter (row_has_col e c) rs)

  (** val best_column_aux :
      coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option -> nat ->
      coq_Col option **)

  let rec best_column_aux e ps rs best bestLen =
    match ps with
    | Nil -> best
    | Cons (c, cs) ->
      let len = column_len e c rs in
      (match Nat.leb len bestLen with
       | True -> best_column_aux e cs rs (Some c) len
       | False -> best_column_aux e cs rs best bestLen)

  (** val best_column :
      coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option **)

  let best_column e ps rs =
    best_column_aux e ps rs None (S (length rs))

  (** val search_fuel :
      coq_EqType -> nat -> coq_Col list -> coq_Row list -> coq_Row list ->
      coq_Row list list **)

  let rec search_fuel e fuel ps rs chosen =
    match fuel with
    | O -> Nil
    | S fuel' ->
      (match ps with
       | Nil -> Cons ((rev chosen), Nil)
       | Cons (_, _) ->
         (match best_column e ps rs with
          | Some c ->
            let candidates = filter (row_has_col e c) rs in
            flat_map (fun r ->
              let ps' = remove_primary_cols_covered_by e r ps in
              let rs' = remove_conflicting_rows e r rs in
              search_fuel e fuel' ps' rs' (Cons (r, chosen))) candidates
          | None -> Nil))

  (** val solve : coq_EqType -> nat -> coq_Problem -> coq_Row list list **)

  let solve e fuel p =
    search_fuel e fuel p.primary p.rows Nil
 end

module ColoredDLXGeneric =
 struct
  type coq_EqType =
    __ -> __ -> bool
    (* singleton inductive, whose constructor was Build_EqType *)

  type carrier = __

  (** val eqb : coq_EqType -> carrier -> carrier -> bool **)

  let eqb e =
    e

  type coq_Col = carrier

  type coq_Item = { item_col : coq_Col; item_color : coq_Col option }

  (** val item_col : coq_EqType -> coq_Item -> coq_Col **)

  let item_col _ i =
    i.item_col

  (** val item_color : coq_EqType -> coq_Item -> coq_Col option **)

  let item_color _ i =
    i.item_color

  type coq_Row = coq_Item list

  type coq_Problem = { primary : coq_Col list; secondary : coq_Col list;
                       rows : coq_Row list }

  (** val primary : coq_EqType -> coq_Problem -> coq_Col list **)

  let primary _ p =
    p.primary

  (** val rows : coq_EqType -> coq_Problem -> coq_Row list **)

  let rows _ p =
    p.rows

  (** val item_has_col : coq_EqType -> coq_Col -> coq_Item -> bool **)

  let item_has_col e c it =
    e c it.item_col

  (** val row_has_col : coq_EqType -> coq_Col -> coq_Row -> bool **)

  let row_has_col e c r =
    existsb (item_has_col e c) r

  (** val color_for_col :
      coq_EqType -> coq_Col -> coq_Row -> coq_Col option **)

  let color_for_col e c r =
    match find (item_has_col e c) r with
    | Some it -> it.item_color
    | None -> None

  (** val colors_compatible :
      coq_EqType -> coq_Col option -> coq_Col option -> bool **)

  let colors_compatible e a b =
    match a with
    | Some x -> (match b with
                 | Some y -> e x y
                 | None -> True)
    | None -> True

  (** val conflict_on_col :
      coq_EqType -> coq_Col -> coq_Row -> coq_Row -> bool **)

  let conflict_on_col e c chosen candidate =
    match row_has_col e c candidate with
    | True ->
      negb
        (colors_compatible e (color_for_col e c chosen)
          (color_for_col e c candidate))
    | False -> False

  (** val conflicts_with : coq_EqType -> coq_Row -> coq_Row -> bool **)

  let conflicts_with e chosen candidate =
    existsb (fun it ->
      let c = it.item_col in
      (match row_has_col e c candidate with
       | True ->
         (match it.item_color with
          | Some _ -> conflict_on_col e c chosen candidate
          | None -> True)
       | False -> False))
      chosen

  (** val remove_conflicting_rows :
      coq_EqType -> coq_Row -> coq_Row list -> coq_Row list **)

  let remove_conflicting_rows e chosen rs =
    filter (fun r -> negb (conflicts_with e chosen r)) rs

  (** val remove_primary_cols_covered_by :
      coq_EqType -> coq_Row -> coq_Col list -> coq_Col list **)

  let remove_primary_cols_covered_by e r ps =
    filter (fun c -> negb (row_has_col e c r)) ps

  (** val column_len : coq_EqType -> coq_Col -> coq_Row list -> nat **)

  let column_len e c rs =
    length (filter (row_has_col e c) rs)

  (** val best_column_aux :
      coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option -> nat ->
      coq_Col option **)

  let rec best_column_aux e ps rs best bestLen =
    match ps with
    | Nil -> best
    | Cons (c, cs) ->
      let len = column_len e c rs in
      (match Nat.leb len bestLen with
       | True -> best_column_aux e cs rs (Some c) len
       | False -> best_column_aux e cs rs best bestLen)

  (** val best_column :
      coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option **)

  let best_column e ps rs =
    best_column_aux e ps rs None (S (length rs))

  (** val search_fuel :
      coq_EqType -> nat -> coq_Col list -> coq_Row list -> coq_Row list ->
      coq_Row list list **)

  let rec search_fuel e fuel ps rs chosen =
    match fuel with
    | O -> Nil
    | S fuel' ->
      (match ps with
       | Nil -> Cons ((rev chosen), Nil)
       | Cons (_, _) ->
         (match best_column e ps rs with
          | Some c ->
            let candidates = filter (row_has_col e c) rs in
            flat_map (fun r ->
              let ps' = remove_primary_cols_covered_by e r ps in
              let rs' = remove_conflicting_rows e r rs in
              search_fuel e fuel' ps' rs' (Cons (r, chosen))) candidates
          | None -> Nil))

  (** val solve : coq_EqType -> nat -> coq_Problem -> coq_Row list list **)

  let solve e fuel p =
    search_fuel e fuel p.primary p.rows Nil
 end

module GeneralSudokuDLX =
 struct
  type coq_GCol =
  | Cell of nat * nat
  | RowSym of nat * nat
  | ColSym of nat * nat
  | BoxSym of nat * nat * nat

  type coq_Row = coq_GCol list

  (** val rows_count : nat -> nat -> nat **)

  let rows_count =
    mul

  (** val cols_count : nat -> nat -> nat **)

  let cols_count =
    mul

  (** val box_size : nat -> nat -> nat **)

  let box_size =
    mul

  (** val max3 : nat -> nat -> nat -> nat **)

  let max3 a b c =
    Nat.max a (Nat.max b c)

  (** val alphabet_size : nat -> nat -> nat -> nat -> nat **)

  let alphabet_size r c r0 c0 =
    max3 (rows_count r r0) (cols_count c c0) (box_size r0 c0)

  (** val row_indices : nat -> nat -> nat list **)

  let row_indices r r0 =
    seq O (rows_count r r0)

  (** val col_indices : nat -> nat -> nat list **)

  let col_indices c c0 =
    seq O (cols_count c c0)

  (** val symbols : nat -> nat -> nat -> nat -> nat list **)

  let symbols r c r0 c0 =
    seq O (alphabet_size r c r0 c0)

  (** val box_row_of : nat -> nat -> nat **)

  let box_row_of r row =
    Nat.div row r

  (** val box_col_of : nat -> nat -> nat **)

  let box_col_of c col0 =
    Nat.div col0 c

  (** val candidate_row :
      nat -> nat -> nat -> nat -> nat -> nat -> nat -> coq_Row **)

  let candidate_row _ _ r c row col0 sym =
    Cons ((Cell (row, col0)), (Cons ((RowSym (row, sym)), (Cons ((ColSym
      (col0, sym)), (Cons ((BoxSym ((box_row_of r row), (box_col_of c col0),
      sym)), Nil)))))))

  (** val all_cells : nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_cells r c r0 c0 =
    flat_map (fun row ->
      map (fun col0 -> Cell (row, col0)) (col_indices c c0))
      (row_indices r r0)

  (** val all_row_symbol_constraints :
      nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_row_symbol_constraints r c r0 c0 =
    flat_map (fun row ->
      map (fun sym -> RowSym (row, sym)) (symbols r c r0 c0))
      (row_indices r r0)

  (** val all_col_symbol_constraints :
      nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_col_symbol_constraints r c r0 c0 =
    flat_map (fun col0 ->
      map (fun sym -> ColSym (col0, sym)) (symbols r c r0 c0))
      (col_indices c c0)

  (** val all_box_symbol_constraints :
      nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_box_symbol_constraints r c r0 c0 =
    flat_map (fun br ->
      flat_map (fun bc ->
        map (fun sym -> BoxSym (br, bc, sym)) (symbols r c r0 c0)) (seq O c))
      (seq O r)

  (** val all_candidate_rows : nat -> nat -> nat -> nat -> coq_Row list **)

  let all_candidate_rows r c r0 c0 =
    flat_map (fun row ->
      flat_map (fun col0 ->
        map (fun sym -> candidate_row r c r0 c0 row col0 sym)
          (symbols r c r0 c0))
        (col_indices c c0))
      (row_indices r r0)

  (** val generalized_sudoku_problem :
      nat -> nat -> nat -> nat -> DLXGeneric.coq_Problem **)

  let generalized_sudoku_problem r c r0 c0 =
    { DLXGeneric.primary = (Obj.magic all_cells r c r0 c0);
      DLXGeneric.secondary =
      (app (Obj.magic all_row_symbol_constraints r c r0 c0)
        (app (Obj.magic all_col_symbol_constraints r c r0 c0)
          (Obj.magic all_box_symbol_constraints r c r0 c0)));
      DLXGeneric.rows = (Obj.magic all_candidate_rows r c r0 c0) }
 end

module GenericColoredProblem =
 struct
  type coq_CRow = ColoredDLXGeneric.coq_Row

  (** val citem : string -> string option -> ColoredDLXGeneric.coq_Item **)

  let citem col0 color0 =
    { ColoredDLXGeneric.item_col = (Obj.magic col0);
      ColoredDLXGeneric.item_color = (Obj.magic color0) }

  (** val indexed : 'a1 list -> (nat, 'a1) prod list **)

  let indexed xs =
    combine (seq O (length xs)) xs
 end

module GeneratedWarehouse =
 struct
  (** val ascii_of_digit : nat -> ascii **)

  let ascii_of_digit = function
  | O -> Ascii (False, False, False, False, True, True, False, False)
  | S n ->
    (match n with
     | O -> Ascii (True, False, False, False, True, True, False, False)
     | S n0 ->
       (match n0 with
        | O -> Ascii (False, True, False, False, True, True, False, False)
        | S n1 ->
          (match n1 with
           | O -> Ascii (True, True, False, False, True, True, False, False)
           | S n2 ->
             (match n2 with
              | O ->
                Ascii (False, False, True, False, True, True, False, False)
              | S n3 ->
                (match n3 with
                 | O ->
                   Ascii (True, False, True, False, True, True, False, False)
                 | S n4 ->
                   (match n4 with
                    | O ->
                      Ascii (False, True, True, False, True, True, False,
                        False)
                    | S n5 ->
                      (match n5 with
                       | O ->
                         Ascii (True, True, True, False, True, True, False,
                           False)
                       | S n6 ->
                         (match n6 with
                          | O ->
                            Ascii (False, False, False, True, True, True,
                              False, False)
                          | S _ ->
                            Ascii (True, False, False, True, True, True,
                              False, False)))))))))

  (** val digits_rev_fuel : nat -> nat -> nat list **)

  let rec digits_rev_fuel fuel n =
    match fuel with
    | O -> Nil
    | S fuel' ->
      let d = Nat.modulo n (S (S (S (S (S (S (S (S (S (S O)))))))))) in
      (match Nat.ltb n (S (S (S (S (S (S (S (S (S (S O)))))))))) with
       | True -> Cons (d, Nil)
       | False ->
         Cons (d,
           (digits_rev_fuel fuel'
             (Nat.div n (S (S (S (S (S (S (S (S (S (S O))))))))))))))

  (** val string_of_ascii_list : ascii list -> string **)

  let rec string_of_ascii_list = function
  | Nil -> EmptyString
  | Cons (x, xs') -> String (x, (string_of_ascii_list xs'))

  (** val nat_to_string : nat -> string **)

  let nat_to_string n =
    string_of_ascii_list (map ascii_of_digit (rev (digits_rev_fuel (S n) n)))

  (** val label : string -> nat -> string **)

  let label prefix0 i =
    append prefix0 (nat_to_string (S i))

  (** val generated_names : string -> nat -> string list **)

  let generated_names prefix0 n =
    map (label prefix0) (seq O n)

  (** val nth_option : 'a1 list -> nat -> 'a1 option **)

  let nth_option =
    nth_error

  (** val choose_color : string list -> nat -> string option **)

  let choose_color colors i =
    match length colors with
    | O -> None
    | S n -> nth_option colors (Nat.modulo i (S n))

  (** val assigned_items_for_source_shifted :
      string list -> nat -> nat -> nat -> string list **)

  let assigned_items_for_source_shifted items n_sources witness_id source_id =
    map snd
      (filter (fun pat ->
        let Pair (ii, _) = pat in
        Nat.eqb (Nat.modulo (add ii witness_id) n_sources) source_id)
        (GenericColoredProblem.indexed items))

  (** val source_items_crow :
      string -> string list -> string option -> string option ->
      GenericColoredProblem.coq_CRow **)

  let source_items_crow src items product_color source_color =
    app
      (map (fun item0 -> GenericColoredProblem.citem item0 product_color)
        items)
      (Cons ((GenericColoredProblem.citem src source_color), Nil))

  (** val guaranteed_rows_for_witness_colored :
      string list -> string list -> string list -> string list -> nat ->
      GenericColoredProblem.coq_CRow list **)

  let guaranteed_rows_for_witness_colored items sources product_colors source_reqs witness_id =
    map (fun pat ->
      let Pair (si, src) = pat in
      let product_color = choose_color product_colors (add witness_id si) in
      let source_color = choose_color source_reqs si in
      source_items_crow src
        (assigned_items_for_source_shifted items (length sources) witness_id
          si)
        product_color source_color)
      (GenericColoredProblem.indexed sources)

  (** val guaranteed_k_colored_rows :
      string list -> string list -> string list -> string list -> nat ->
      GenericColoredProblem.coq_CRow list **)

  let guaranteed_k_colored_rows items sources product_colors source_reqs k =
    flat_map (fun witness_id ->
      guaranteed_rows_for_witness_colored items sources product_colors
        source_reqs witness_id)
      (seq O k)

  (** val guaranteed_k_colored_problem :
      nat -> nat -> nat -> nat -> nat -> ColoredDLXGeneric.coq_Problem **)

  let guaranteed_k_colored_problem n_items n_sources n_product_colors n_source_reqs k =
    let items =
      generated_names (String ((Ascii (True, False, False, True, False, True,
        True, False)), (String ((Ascii (False, False, True, False, True,
        True, True, False)), (String ((Ascii (True, False, True, False,
        False, True, True, False)), (String ((Ascii (True, False, True, True,
        False, True, True, False)), EmptyString)))))))) n_items
    in
    let sources =
      generated_names (String ((Ascii (True, True, False, False, True, True,
        True, False)), (String ((Ascii (False, True, False, False, True,
        True, True, False)), (String ((Ascii (True, True, False, False,
        False, True, True, False)), EmptyString)))))) n_sources
    in
    let product_colors =
      generated_names (String ((Ascii (True, True, False, False, False, True,
        True, False)), (String ((Ascii (True, True, True, True, False, True,
        True, False)), (String ((Ascii (False, False, True, True, False,
        True, True, False)), (String ((Ascii (True, True, True, True, False,
        True, True, False)), (String ((Ascii (False, True, False, False,
        True, True, True, False)), EmptyString)))))))))) n_product_colors
    in
    let source_reqs =
      generated_names (String ((Ascii (False, True, False, False, True, True,
        True, False)), (String ((Ascii (True, False, True, False, False,
        True, True, False)), (String ((Ascii (True, False, False, False,
        True, True, True, False)), EmptyString)))))) n_source_reqs
    in
    { ColoredDLXGeneric.primary = (Obj.magic items);
    ColoredDLXGeneric.secondary = (Obj.magic sources);
    ColoredDLXGeneric.rows =
    (guaranteed_k_colored_rows items sources product_colors source_reqs k) }
 end

module GeneralSudokuColoredDLX =
 struct
  type coq_GCol =
  | Cell of nat * nat
  | RowSym of nat * nat
  | ColSym of nat * nat
  | BoxSym of nat * nat * nat

  type coq_SItem = ColoredDLXGeneric.coq_Item

  type coq_SRow = ColoredDLXGeneric.coq_Row

  type coq_SProblem = ColoredDLXGeneric.coq_Problem

  (** val sitem : coq_GCol -> coq_SItem **)

  let sitem c =
    { ColoredDLXGeneric.item_col = (Obj.magic c);
      ColoredDLXGeneric.item_color = None }

  (** val rows_count : nat -> nat -> nat **)

  let rows_count =
    mul

  (** val cols_count : nat -> nat -> nat **)

  let cols_count =
    mul

  (** val box_size : nat -> nat -> nat **)

  let box_size =
    mul

  (** val max3 : nat -> nat -> nat -> nat **)

  let max3 a b c =
    Nat.max a (Nat.max b c)

  (** val alphabet_size : nat -> nat -> nat -> nat -> nat **)

  let alphabet_size r c r0 c0 =
    max3 (rows_count r r0) (cols_count c c0) (box_size r0 c0)

  (** val row_indices : nat -> nat -> nat list **)

  let row_indices r r0 =
    seq O (rows_count r r0)

  (** val col_indices : nat -> nat -> nat list **)

  let col_indices c c0 =
    seq O (cols_count c c0)

  (** val symbols : nat -> nat -> nat -> nat -> nat list **)

  let symbols r c r0 c0 =
    seq O (alphabet_size r c r0 c0)

  (** val box_row_of : nat -> nat -> nat **)

  let box_row_of r row =
    Nat.div row r

  (** val box_col_of : nat -> nat -> nat **)

  let box_col_of c col0 =
    Nat.div col0 c

  (** val candidate_row :
      nat -> nat -> nat -> nat -> nat -> nat -> nat -> coq_SRow **)

  let candidate_row _ _ r c row col0 sym =
    Cons ((sitem (Cell (row, col0))), (Cons ((sitem (RowSym (row, sym))),
      (Cons ((sitem (ColSym (col0, sym))), (Cons
      ((sitem (BoxSym ((box_row_of r row), (box_col_of c col0), sym))),
      Nil)))))))

  (** val all_cells : nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_cells r c r0 c0 =
    flat_map (fun row ->
      map (fun col0 -> Cell (row, col0)) (col_indices c c0))
      (row_indices r r0)

  (** val all_row_symbol_constraints :
      nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_row_symbol_constraints r c r0 c0 =
    flat_map (fun row ->
      map (fun sym -> RowSym (row, sym)) (symbols r c r0 c0))
      (row_indices r r0)

  (** val all_col_symbol_constraints :
      nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_col_symbol_constraints r c r0 c0 =
    flat_map (fun col0 ->
      map (fun sym -> ColSym (col0, sym)) (symbols r c r0 c0))
      (col_indices c c0)

  (** val all_box_symbol_constraints :
      nat -> nat -> nat -> nat -> coq_GCol list **)

  let all_box_symbol_constraints r c r0 c0 =
    flat_map (fun br ->
      flat_map (fun bc ->
        map (fun sym -> BoxSym (br, bc, sym)) (symbols r c r0 c0)) (seq O c))
      (seq O r)

  (** val all_candidate_rows : nat -> nat -> nat -> nat -> coq_SRow list **)

  let all_candidate_rows r c r0 c0 =
    flat_map (fun row ->
      flat_map (fun col0 ->
        map (fun sym -> candidate_row r c r0 c0 row col0 sym)
          (symbols r c r0 c0))
        (col_indices c c0))
      (row_indices r r0)

  (** val generalized_sudoku_problem :
      nat -> nat -> nat -> nat -> coq_SProblem **)

  let generalized_sudoku_problem r c r0 c0 =
    { ColoredDLXGeneric.primary = (Obj.magic all_cells r c r0 c0);
      ColoredDLXGeneric.secondary =
      (app (Obj.magic all_row_symbol_constraints r c r0 c0)
        (app (Obj.magic all_col_symbol_constraints r c r0 c0)
          (Obj.magic all_box_symbol_constraints r c r0 c0)));
      ColoredDLXGeneric.rows = (all_candidate_rows r c r0 c0) }
 end

module CombinatoricsDLX =
 struct
  type coq_CCol =
  | Slot of nat
  | Value of nat
  | PickOne
  | PartAt of nat * nat
  | QRow of nat
  | QCol of nat
  | QDiag1 of nat
  | QDiag2 of nat

  type coq_CItem = ColoredDLXGeneric.coq_Item

  type coq_CRow = ColoredDLXGeneric.coq_Row

  type coq_CProblem = ColoredDLXGeneric.coq_Problem

  (** val item : coq_CCol -> coq_CItem **)

  let item c =
    { ColoredDLXGeneric.item_col = (Obj.magic c);
      ColoredDLXGeneric.item_color = None }

  (** val make_problem :
      coq_CCol list -> coq_CCol list -> coq_CRow list -> coq_CProblem **)

  let make_problem primary0 secondary0 rows0 =
    { ColoredDLXGeneric.primary = (Obj.magic primary0);
      ColoredDLXGeneric.secondary = (Obj.magic secondary0);
      ColoredDLXGeneric.rows = rows0 }

  (** val slots : nat -> coq_CCol list **)

  let slots k =
    map (fun x -> Slot x) (seq O k)

  (** val values : nat -> coq_CCol list **)

  let values n =
    map (fun x -> Value x) (seq O n)

  (** val tuple_row : nat -> nat -> coq_CRow **)

  let tuple_row slot value =
    Cons ((item (Slot slot)), (Cons ((item (Value value)), Nil)))

  (** val assignment_rows : nat -> nat -> coq_CRow list **)

  let assignment_rows k n =
    flat_map (fun s -> map (fun v -> tuple_row s v) (seq O n)) (seq O k)

  (** val tuple_problem : nat -> nat -> coq_CProblem **)

  let tuple_problem k n =
    make_problem (slots k) Nil (assignment_rows k n)

  (** val permutation_problem : nat -> nat -> coq_CProblem **)

  let permutation_problem k n =
    make_problem (slots k) (values n) (assignment_rows k n)

  (** val combinations_from : nat -> nat -> nat -> nat list list **)

  let rec combinations_from k start n =
    match k with
    | O -> Cons (Nil, Nil)
    | S k' ->
      flat_map (fun v ->
        map (fun rest -> Cons (v, rest)) (combinations_from k' (S v) n))
        (seq start (sub n start))

  (** val combinations : nat -> nat -> nat list list **)

  let combinations k n =
    combinations_from k O n

  (** val combination_cols_aux : nat -> nat list -> coq_CCol list **)

  let rec combination_cols_aux slot = function
  | Nil -> Nil
  | Cons (x, xs') ->
    Cons ((Slot slot), (Cons ((Value x),
      (combination_cols_aux (S slot) xs'))))

  (** val combination_row : nat list -> coq_CRow **)

  let combination_row xs =
    map item (Cons (PickOne, (combination_cols_aux O xs)))

  (** val combination_problem : nat -> nat -> coq_CProblem **)

  let combination_problem k n =
    make_problem (Cons (PickOne, Nil)) Nil
      (map combination_row (combinations k n))

  (** val sum_nat : nat list -> nat **)

  let rec sum_nat = function
  | Nil -> O
  | Cons (x, xs') -> add x (sum_nat xs')

  (** val nonincreasing_from : nat -> nat list -> bool **)

  let rec nonincreasing_from prev = function
  | Nil -> True
  | Cons (x, xs') ->
    (match Nat.leb x prev with
     | True -> nonincreasing_from x xs'
     | False -> False)

  (** val nonincreasing : nat list -> bool **)

  let nonincreasing = function
  | Nil -> True
  | Cons (x, xs') -> nonincreasing_from x xs'

  (** val is_partition_of : nat -> nat list -> bool **)

  let is_partition_of n xs =
    match Nat.eqb (sum_nat xs) n with
    | True -> nonincreasing xs
    | False -> False

  (** val partitions_bounded : nat -> nat -> nat -> nat list list **)

  let rec partitions_bounded fuel n max_part =
    match fuel with
    | O -> Nil
    | S fuel' ->
      (match n with
       | O -> Cons (Nil, Nil)
       | S _ ->
         flat_map (fun x ->
           map (fun rest -> Cons (x, rest))
             (partitions_bounded fuel' (sub n x) x))
           (seq (S O) max_part))

  (** val partitions_of : nat -> nat list list **)

  let partitions_of n =
    filter (is_partition_of n) (partitions_bounded n n n)

  (** val partition_cols_aux : nat -> nat list -> coq_CCol list **)

  let rec partition_cols_aux i = function
  | Nil -> Nil
  | Cons (x, xs') -> Cons ((PartAt (i, x)), (partition_cols_aux (S i) xs'))

  (** val partition_row : nat list -> coq_CRow **)

  let partition_row xs =
    map item (Cons (PickOne, (partition_cols_aux O xs)))

  (** val partition_problem : nat -> coq_CProblem **)

  let partition_problem n =
    make_problem (Cons (PickOne, Nil)) Nil
      (map partition_row (partitions_of n))

  (** val diag1 : nat -> nat -> nat **)

  let diag1 =
    add

  (** val diag2 : nat -> nat -> nat -> nat **)

  let diag2 n r c =
    add r (sub (sub n (S O)) c)

  (** val queen_row : nat -> nat -> nat -> coq_CRow **)

  let queen_row n r c =
    Cons ((item (QRow r)), (Cons ((item (QCol c)), (Cons
      ((item (QDiag1 (diag1 r c))), (Cons ((item (QDiag2 (diag2 n r c))),
      Nil)))))))

  (** val queen_rows : nat -> coq_CRow list **)

  let queen_rows n =
    flat_map (fun r -> map (fun c -> queen_row n r c) (seq O n)) (seq O n)

  (** val qrows : nat -> coq_CCol list **)

  let qrows n =
    map (fun x -> QRow x) (seq O n)

  (** val qcols : nat -> coq_CCol list **)

  let qcols n =
    map (fun x -> QCol x) (seq O n)

  (** val qdiag1s : nat -> coq_CCol list **)

  let qdiag1s n =
    map (fun x -> QDiag1 x) (seq O (sub (mul (S (S O)) n) (S O)))

  (** val qdiag2s : nat -> coq_CCol list **)

  let qdiag2s n =
    map (fun x -> QDiag2 x) (seq O (sub (mul (S (S O)) n) (S O)))

  (** val nqueens_problem : nat -> coq_CProblem **)

  let nqueens_problem n =
    make_problem (app (qrows n) (qcols n)) (app (qdiag1s n) (qdiag2s n))
      (queen_rows n)
 end

module AssignmentDLX =
 struct
  type coq_AItem = ColoredDLXGeneric.coq_Item

  type coq_ARow = ColoredDLXGeneric.coq_Row

  type coq_AProblem = ColoredDLXGeneric.coq_Problem

  (** val item : string -> string option -> coq_AItem **)

  let item col0 color0 =
    { ColoredDLXGeneric.item_col = (Obj.magic col0);
      ColoredDLXGeneric.item_color = (Obj.magic color0) }

  (** val append3 : 'a1 list -> 'a1 list -> 'a1 list -> 'a1 list **)

  let append3 a b c =
    app a (app b c)

  (** val prefix : string -> string -> string **)

  let prefix =
    append

  (** val demand_col : string -> string **)

  let demand_col d =
    prefix (String ((Ascii (False, False, True, False, False, False, True,
      False)), (String ((Ascii (True, False, True, False, False, True, True,
      False)), (String ((Ascii (True, False, True, True, False, True, True,
      False)), (String ((Ascii (True, False, False, False, False, True, True,
      False)), (String ((Ascii (False, True, True, True, False, True, True,
      False)), (String ((Ascii (False, False, True, False, False, True, True,
      False)), (String ((Ascii (False, True, False, True, True, True, False,
      False)), EmptyString)))))))))))))) d

  (** val resource_slot_col : string -> string -> string **)

  let resource_slot_col r s =
    append (String ((Ascii (False, True, False, False, True, False, True,
      False)), (String ((Ascii (True, False, True, False, False, True, True,
      False)), (String ((Ascii (True, True, False, False, True, True, True,
      False)), (String ((Ascii (True, True, True, True, False, True, True,
      False)), (String ((Ascii (True, False, True, False, True, True, True,
      False)), (String ((Ascii (False, True, False, False, True, True, True,
      False)), (String ((Ascii (True, True, False, False, False, True, True,
      False)), (String ((Ascii (True, False, True, False, False, True, True,
      False)), (String ((Ascii (True, True, False, False, True, False, True,
      False)), (String ((Ascii (False, False, True, True, False, True, True,
      False)), (String ((Ascii (True, True, True, True, False, True, True,
      False)), (String ((Ascii (False, False, True, False, True, True, True,
      False)), (String ((Ascii (False, True, False, True, True, True, False,
      False)), EmptyString))))))))))))))))))))))))))
      (append r
        (append (String ((Ascii (False, False, False, False, False, False,
          True, False)), EmptyString)) s))

  (** val capability_col : string -> string -> string **)

  let capability_col r cap =
    append (String ((Ascii (True, True, False, False, False, False, True,
      False)), (String ((Ascii (True, False, False, False, False, True, True,
      False)), (String ((Ascii (False, False, False, False, True, True, True,
      False)), (String ((Ascii (True, False, False, False, False, True, True,
      False)), (String ((Ascii (False, True, False, False, False, True, True,
      False)), (String ((Ascii (True, False, False, True, False, True, True,
      False)), (String ((Ascii (False, False, True, True, False, True, True,
      False)), (String ((Ascii (True, False, False, True, False, True, True,
      False)), (String ((Ascii (False, False, True, False, True, True, True,
      False)), (String ((Ascii (True, False, False, True, True, True, True,
      False)), (String ((Ascii (False, True, False, True, True, True, False,
      False)), EmptyString))))))))))))))))))))))
      (append r
        (append (String ((Ascii (False, True, False, True, True, True, False,
          False)), EmptyString)) cap))

  (** val requirement_col : string -> string -> string **)

  let requirement_col d req =
    append (String ((Ascii (False, True, False, False, True, False, True,
      False)), (String ((Ascii (True, False, True, False, False, True, True,
      False)), (String ((Ascii (True, False, False, False, True, True, True,
      False)), (String ((Ascii (True, False, True, False, True, True, True,
      False)), (String ((Ascii (True, False, False, True, False, True, True,
      False)), (String ((Ascii (False, True, False, False, True, True, True,
      False)), (String ((Ascii (True, False, True, False, False, True, True,
      False)), (String ((Ascii (True, False, True, True, False, True, True,
      False)), (String ((Ascii (True, False, True, False, False, True, True,
      False)), (String ((Ascii (False, True, True, True, False, True, True,
      False)), (String ((Ascii (False, False, True, False, True, True, True,
      False)), (String ((Ascii (False, True, False, True, True, True, False,
      False)), EmptyString))))))))))))))))))))))))
      (append d
        (append (String ((Ascii (False, True, False, True, True, True, False,
          False)), EmptyString)) req))

  (** val row_for_assignment :
      string -> string -> string -> string list -> string list -> string
      option -> coq_ARow **)

  let row_for_assignment demand resource slot capabilities requirements compat_color =
    append3 (Cons ((item (demand_col demand) None), Nil)) (Cons
      ((item (resource_slot_col resource slot) None), Nil))
      (app
        (map (fun cap -> item (capability_col resource cap) compat_color)
          capabilities)
        (map (fun req -> item (requirement_col demand req) compat_color)
          requirements))

  type coq_AssignmentSpec = { demands : string list; resources : string list;
                              slots : string list;
                              resource_capabilities : (string -> string list);
                              demand_requirements : (string -> string list);
                              available : (string -> string -> bool);
                              can_satisfy : (string -> string -> bool);
                              compatibility_color : (string -> string ->
                                                    string -> string option) }

  (** val demands : coq_AssignmentSpec -> string list **)

  let demands a =
    a.demands

  (** val resources : coq_AssignmentSpec -> string list **)

  let resources a =
    a.resources

  (** val slots : coq_AssignmentSpec -> string list **)

  let slots a =
    a.slots

  (** val resource_capabilities :
      coq_AssignmentSpec -> string -> string list **)

  let resource_capabilities a =
    a.resource_capabilities

  (** val demand_requirements :
      coq_AssignmentSpec -> string -> string list **)

  let demand_requirements a =
    a.demand_requirements

  (** val available : coq_AssignmentSpec -> string -> string -> bool **)

  let available a =
    a.available

  (** val can_satisfy : coq_AssignmentSpec -> string -> string -> bool **)

  let can_satisfy a =
    a.can_satisfy

  (** val compatibility_color :
      coq_AssignmentSpec -> string -> string -> string -> string option **)

  let compatibility_color a =
    a.compatibility_color

  (** val rows_for_spec : coq_AssignmentSpec -> coq_ARow list **)

  let rows_for_spec s =
    flat_map (fun d ->
      flat_map (fun r ->
        flat_map (fun t ->
          match match s.available r t with
                | True -> s.can_satisfy r d
                | False -> False with
          | True ->
            Cons
              ((row_for_assignment d r t (s.resource_capabilities r)
                 (s.demand_requirements d) (s.compatibility_color d r t)),
              Nil)
          | False -> Nil) s.slots)
        s.resources)
      s.demands

  (** val problem_for_spec : coq_AssignmentSpec -> coq_AProblem **)

  let problem_for_spec s =
    { ColoredDLXGeneric.primary = (map (Obj.magic demand_col) s.demands);
      ColoredDLXGeneric.secondary = Nil; ColoredDLXGeneric.rows =
      (rows_for_spec s) }
 end

module GeneratedAssignmentDLX =
 struct
  (** val generated_names : string -> nat -> string list **)

  let generated_names prefix0 n =
    map (fun i -> append prefix0 (GeneratedWarehouse.nat_to_string (S i)))
      (seq O n)

  (** val generated_spec :
      nat -> nat -> nat -> nat -> nat -> AssignmentDLX.coq_AssignmentSpec **)

  let generated_spec n_demands n_resources n_slots n_caps n_reqs =
    let demands0 =
      generated_names (String ((Ascii (False, False, True, False, False,
        True, True, False)), (String ((Ascii (True, False, True, False,
        False, True, True, False)), (String ((Ascii (True, False, True, True,
        False, True, True, False)), (String ((Ascii (True, False, False,
        False, False, True, True, False)), (String ((Ascii (False, True,
        True, True, False, True, True, False)), (String ((Ascii (False,
        False, True, False, False, True, True, False)),
        EmptyString)))))))))))) n_demands
    in
    let resources0 =
      generated_names (String ((Ascii (False, True, False, False, True, True,
        True, False)), (String ((Ascii (True, False, True, False, False,
        True, True, False)), (String ((Ascii (True, True, False, False, True,
        True, True, False)), (String ((Ascii (True, True, True, True, False,
        True, True, False)), (String ((Ascii (True, False, True, False, True,
        True, True, False)), (String ((Ascii (False, True, False, False,
        True, True, True, False)), (String ((Ascii (True, True, False, False,
        False, True, True, False)), (String ((Ascii (True, False, True,
        False, False, True, True, False)), EmptyString))))))))))))))))
        n_resources
    in
    let slots0 =
      generated_names (String ((Ascii (True, True, False, False, True, True,
        True, False)), (String ((Ascii (False, False, True, True, False,
        True, True, False)), (String ((Ascii (True, True, True, True, False,
        True, True, False)), (String ((Ascii (False, False, True, False,
        True, True, True, False)), EmptyString)))))))) n_slots
    in
    let caps =
      generated_names (String ((Ascii (True, True, False, False, False, True,
        True, False)), (String ((Ascii (True, False, False, False, False,
        True, True, False)), (String ((Ascii (False, False, False, False,
        True, True, True, False)), EmptyString)))))) n_caps
    in
    let reqs =
      generated_names (String ((Ascii (False, True, False, False, True, True,
        True, False)), (String ((Ascii (True, False, True, False, False,
        True, True, False)), (String ((Ascii (True, False, False, False,
        True, True, True, False)), EmptyString)))))) n_reqs
    in
    { AssignmentDLX.demands = demands0; AssignmentDLX.resources = resources0;
    AssignmentDLX.slots = slots0; AssignmentDLX.resource_capabilities =
    (fun r ->
    match find (eqb1 r) resources0 with
    | Some _ -> caps
    | None -> Nil); AssignmentDLX.demand_requirements = (fun d ->
    match find (eqb1 d) demands0 with
    | Some _ -> reqs
    | None -> Nil); AssignmentDLX.available = (fun _ _ -> True);
    AssignmentDLX.can_satisfy = (fun _ _ -> True);
    AssignmentDLX.compatibility_color = (fun _ _ _ -> None) }

  (** val generated_assignment_problem :
      nat -> nat -> nat -> nat -> nat -> AssignmentDLX.coq_AProblem **)

  let generated_assignment_problem n_demands n_resources n_slots n_caps n_reqs =
    AssignmentDLX.problem_for_spec
      (generated_spec n_demands n_resources n_slots n_caps n_reqs)

  (** val indexed : 'a1 list -> (nat, 'a1) prod list **)

  let indexed xs =
    combine (seq O (length xs)) xs

  (** val nth_default : 'a1 -> 'a1 list -> nat -> 'a1 **)

  let nth_default default xs i =
    match nth_error xs i with
    | Some x -> x
    | None -> default

  (** val assigned_pair_id : nat -> nat -> nat -> nat -> nat **)

  let assigned_pair_id n_resources n_slots witness_id demand_id =
    Nat.modulo (add demand_id witness_id) (mul n_resources n_slots)

  (** val guaranteed_rows_for_witness :
      string list -> string list -> string list -> nat ->
      AssignmentDLX.coq_ARow list **)

  let guaranteed_rows_for_witness demands0 resources0 slots0 witness_id =
    let nr = length resources0 in
    let ns = length slots0 in
    (match resources0 with
     | Nil -> Nil
     | Cons (default_r, _) ->
       (match slots0 with
        | Nil -> Nil
        | Cons (default_s, _) ->
          map (fun pat ->
            let Pair (di, demand) = pat in
            let pair = assigned_pair_id nr ns witness_id di in
            let ri = Nat.div pair ns in
            let si = Nat.modulo pair ns in
            let resource = nth_default default_r resources0 ri in
            let slot = nth_default default_s slots0 si in
            AssignmentDLX.row_for_assignment demand resource slot Nil Nil None)
            (indexed demands0)))

  (** val guaranteed_k_assignment_rows :
      string list -> string list -> string list -> nat ->
      AssignmentDLX.coq_ARow list **)

  let guaranteed_k_assignment_rows demands0 resources0 slots0 k =
    flat_map (fun witness_id ->
      guaranteed_rows_for_witness demands0 resources0 slots0 witness_id)
      (seq O k)

  (** val generated_assignment_problem_guaranteed :
      nat -> nat -> nat -> nat -> nat -> nat -> AssignmentDLX.coq_AProblem **)

  let generated_assignment_problem_guaranteed n_demands n_resources n_slots _ _ k =
    let demands0 =
      generated_names (String ((Ascii (False, False, True, False, False,
        True, True, False)), (String ((Ascii (True, False, True, False,
        False, True, True, False)), (String ((Ascii (True, False, True, True,
        False, True, True, False)), (String ((Ascii (True, False, False,
        False, False, True, True, False)), (String ((Ascii (False, True,
        True, True, False, True, True, False)), (String ((Ascii (False,
        False, True, False, False, True, True, False)),
        EmptyString)))))))))))) n_demands
    in
    let resources0 =
      generated_names (String ((Ascii (False, True, False, False, True, True,
        True, False)), (String ((Ascii (True, False, True, False, False,
        True, True, False)), (String ((Ascii (True, True, False, False, True,
        True, True, False)), (String ((Ascii (True, True, True, True, False,
        True, True, False)), (String ((Ascii (True, False, True, False, True,
        True, True, False)), (String ((Ascii (False, True, False, False,
        True, True, True, False)), (String ((Ascii (True, True, False, False,
        False, True, True, False)), (String ((Ascii (True, False, True,
        False, False, True, True, False)), EmptyString))))))))))))))))
        n_resources
    in
    let slots0 =
      generated_names (String ((Ascii (True, True, False, False, True, True,
        True, False)), (String ((Ascii (False, False, True, True, False,
        True, True, False)), (String ((Ascii (True, True, True, True, False,
        True, True, False)), (String ((Ascii (False, False, True, False,
        True, True, True, False)), EmptyString)))))))) n_slots
    in
    { ColoredDLXGeneric.primary =
    (map (Obj.magic AssignmentDLX.demand_col) demands0);
    ColoredDLXGeneric.secondary = Nil; ColoredDLXGeneric.rows =
    (guaranteed_k_assignment_rows demands0 resources0 slots0 k) }
 end

(** val colored_warehouse_case : ColoredDLXGeneric.coq_Problem **)

let colored_warehouse_case =
  { ColoredDLXGeneric.primary = (Cons
    ((Obj.magic (String ((Ascii (False, False, False, False, True, False,
       True, False)), (String ((Ascii (True, False, True, False, False, True,
       True, False)), (String ((Ascii (False, True, True, True, False, True,
       True, False)), (String ((Ascii (True, True, False, False, False, True,
       True, False)), (String ((Ascii (True, False, False, True, False, True,
       True, False)), (String ((Ascii (False, False, True, True, False, True,
       True, False)), EmptyString))))))))))))),
    (Cons
    ((Obj.magic (String ((Ascii (False, False, False, False, True, False,
       True, False)), (String ((Ascii (True, False, False, False, False,
       True, True, False)), (String ((Ascii (False, False, False, False,
       True, True, True, False)), (String ((Ascii (True, False, True, False,
       False, True, True, False)), (String ((Ascii (False, True, False,
       False, True, True, True, False)), EmptyString))))))))))),
    (Cons
    ((Obj.magic (String ((Ascii (True, True, True, False, False, False, True,
       False)), (String ((Ascii (False, False, True, True, False, True, True,
       False)), (String ((Ascii (True, False, True, False, True, True, True,
       False)), (String ((Ascii (True, False, True, False, False, True, True,
       False)), EmptyString))))))))),
    Nil)))))); ColoredDLXGeneric.secondary = (Cons
    ((Obj.magic (String ((Ascii (True, False, True, True, False, False, True,
       False)), (String ((Ascii (True, False, False, True, False, True, True,
       False)), (String ((Ascii (True, True, False, False, False, True, True,
       False)), (String ((Ascii (False, False, False, True, False, True,
       True, False)), (String ((Ascii (True, False, False, False, False,
       True, True, False)), (String ((Ascii (True, False, True, False, False,
       True, True, False)), (String ((Ascii (False, False, True, True, False,
       True, True, False)), (String ((Ascii (True, True, False, False, True,
       True, True, False)), EmptyString))))))))))))))))),
    (Cons
    ((Obj.magic (String ((Ascii (True, True, True, False, True, False, True,
       False)), (String ((Ascii (True, False, False, False, False, True,
       True, False)), (String ((Ascii (False, False, True, True, False, True,
       True, False)), (String ((Ascii (True, False, True, True, False, True,
       True, False)), (String ((Ascii (True, False, False, False, False,
       True, True, False)), (String ((Ascii (False, True, False, False, True,
       True, True, False)), (String ((Ascii (False, False, True, False, True,
       True, True, False)), EmptyString))))))))))))))),
    (Cons
    ((Obj.magic (String ((Ascii (False, False, True, False, True, False,
       True, False)), (String ((Ascii (True, False, False, False, False,
       True, True, False)), (String ((Ascii (False, True, False, False, True,
       True, True, False)), (String ((Ascii (True, True, True, False, False,
       True, True, False)), (String ((Ascii (True, False, True, False, False,
       True, True, False)), (String ((Ascii (False, False, True, False, True,
       True, True, False)), EmptyString))))))))))))),
    Nil)))))); ColoredDLXGeneric.rows = (Cons ((Cons
    ((GenericColoredProblem.citem (String ((Ascii (False, False, False,
       False, True, False, True, False)), (String ((Ascii (True, False, True,
       False, False, True, True, False)), (String ((Ascii (False, True, True,
       True, False, True, True, False)), (String ((Ascii (True, True, False,
       False, False, True, True, False)), (String ((Ascii (True, False,
       False, True, False, True, True, False)), (String ((Ascii (False,
       False, True, True, False, True, True, False)), EmptyString))))))))))))
       (Some (String ((Ascii (False, True, False, False, True, False, True,
       False)), (String ((Ascii (True, False, True, False, False, True, True,
       False)), (String ((Ascii (False, False, True, False, False, True,
       True, False)), EmptyString)))))))),
    (Cons
    ((GenericColoredProblem.citem (String ((Ascii (True, True, True, False,
       False, False, True, False)), (String ((Ascii (False, False, True,
       True, False, True, True, False)), (String ((Ascii (True, False, True,
       False, True, True, True, False)), (String ((Ascii (True, False, True,
       False, False, True, True, False)), EmptyString)))))))) (Some (String
       ((Ascii (False, True, False, False, True, False, True, False)),
       (String ((Ascii (True, False, True, False, False, True, True, False)),
       (String ((Ascii (False, False, True, False, False, True, True,
       False)), EmptyString)))))))),
    (Cons
    ((GenericColoredProblem.citem (String ((Ascii (True, False, True, True,
       False, False, True, False)), (String ((Ascii (True, False, False,
       True, False, True, True, False)), (String ((Ascii (True, True, False,
       False, False, True, True, False)), (String ((Ascii (False, False,
       False, True, False, True, True, False)), (String ((Ascii (True, False,
       False, False, False, True, True, False)), (String ((Ascii (True,
       False, True, False, False, True, True, False)), (String ((Ascii
       (False, False, True, True, False, True, True, False)), (String ((Ascii
       (True, True, False, False, True, True, True, False)),
       EmptyString)))))))))))))))) (Some (String ((Ascii (True, False, True,
       False, False, False, True, False)), (String ((Ascii (True, False,
       False, False, False, True, True, False)), (String ((Ascii (True, True,
       False, False, True, True, True, False)), (String ((Ascii (False,
       False, True, False, True, True, True, False)), EmptyString)))))))))),
    Nil)))))), (Cons ((Cons
    ((GenericColoredProblem.citem (String ((Ascii (False, False, False,
       False, True, False, True, False)), (String ((Ascii (True, False,
       False, False, False, True, True, False)), (String ((Ascii (False,
       False, False, False, True, True, True, False)), (String ((Ascii (True,
       False, True, False, False, True, True, False)), (String ((Ascii
       (False, True, False, False, True, True, True, False)),
       EmptyString)))))))))) (Some (String ((Ascii (False, True, False,
       False, False, False, True, False)), (String ((Ascii (False, False,
       True, True, False, True, True, False)), (String ((Ascii (True, False,
       True, False, True, True, True, False)), (String ((Ascii (True, False,
       True, False, False, True, True, False)), EmptyString)))))))))),
    (Cons
    ((GenericColoredProblem.citem (String ((Ascii (True, True, True, False,
       False, False, True, False)), (String ((Ascii (False, False, True,
       True, False, True, True, False)), (String ((Ascii (True, False, True,
       False, True, True, True, False)), (String ((Ascii (True, False, True,
       False, False, True, True, False)), EmptyString)))))))) (Some (String
       ((Ascii (False, True, False, False, False, False, True, False)),
       (String ((Ascii (False, False, True, True, False, True, True, False)),
       (String ((Ascii (True, False, True, False, True, True, True, False)),
       (String ((Ascii (True, False, True, False, False, True, True, False)),
       EmptyString)))))))))),
    (Cons
    ((GenericColoredProblem.citem (String ((Ascii (True, True, True, False,
       True, False, True, False)), (String ((Ascii (True, False, False,
       False, False, True, True, False)), (String ((Ascii (False, False,
       True, True, False, True, True, False)), (String ((Ascii (True, False,
       True, True, False, True, True, False)), (String ((Ascii (True, False,
       False, False, False, True, True, False)), (String ((Ascii (False,
       True, False, False, True, True, True, False)), (String ((Ascii (False,
       False, True, False, True, True, True, False)),
       EmptyString)))))))))))))) (Some (String ((Ascii (True, True, True,
       False, True, False, True, False)), (String ((Ascii (True, False, True,
       False, False, True, True, False)), (String ((Ascii (True, True, False,
       False, True, True, True, False)), (String ((Ascii (False, False, True,
       False, True, True, True, False)), EmptyString)))))))))),
    Nil)))))), (Cons ((Cons
    ((GenericColoredProblem.citem (String ((Ascii (False, False, False,
       False, True, False, True, False)), (String ((Ascii (True, False, True,
       False, False, True, True, False)), (String ((Ascii (False, True, True,
       True, False, True, True, False)), (String ((Ascii (True, True, False,
       False, False, True, True, False)), (String ((Ascii (True, False,
       False, True, False, True, True, False)), (String ((Ascii (False,
       False, True, True, False, True, True, False)), EmptyString))))))))))))
       (Some (String ((Ascii (False, True, False, False, False, False, True,
       False)), (String ((Ascii (False, False, True, True, False, True, True,
       False)), (String ((Ascii (True, False, True, False, True, True, True,
       False)), (String ((Ascii (True, False, True, False, False, True, True,
       False)), EmptyString)))))))))),
    (Cons
    ((GenericColoredProblem.citem (String ((Ascii (False, False, True, False,
       True, False, True, False)), (String ((Ascii (True, False, False,
       False, False, True, True, False)), (String ((Ascii (False, True,
       False, False, True, True, True, False)), (String ((Ascii (True, True,
       True, False, False, True, True, False)), (String ((Ascii (True, False,
       True, False, False, True, True, False)), (String ((Ascii (False,
       False, True, False, True, True, True, False)), EmptyString))))))))))))
       (Some (String ((Ascii (True, True, True, False, True, False, True,
       False)), (String ((Ascii (True, False, True, False, False, True, True,
       False)), (String ((Ascii (True, True, False, False, True, True, True,
       False)), (String ((Ascii (False, False, True, False, True, True, True,
       False)), EmptyString)))))))))),
    Nil)))), (Cons ((Cons
    ((GenericColoredProblem.citem (String ((Ascii (False, False, False,
       False, True, False, True, False)), (String ((Ascii (True, False,
       False, False, False, True, True, False)), (String ((Ascii (False,
       False, False, False, True, True, True, False)), (String ((Ascii (True,
       False, True, False, False, True, True, False)), (String ((Ascii
       (False, True, False, False, True, True, True, False)),
       EmptyString)))))))))) (Some (String ((Ascii (False, True, False,
       False, True, False, True, False)), (String ((Ascii (True, False, True,
       False, False, True, True, False)), (String ((Ascii (False, False,
       True, False, False, True, True, False)), EmptyString)))))))),
    (Cons
    ((GenericColoredProblem.citem (String ((Ascii (True, False, True, True,
       False, False, True, False)), (String ((Ascii (True, False, False,
       True, False, True, True, False)), (String ((Ascii (True, True, False,
       False, False, True, True, False)), (String ((Ascii (False, False,
       False, True, False, True, True, False)), (String ((Ascii (True, False,
       False, False, False, True, True, False)), (String ((Ascii (True,
       False, True, False, False, True, True, False)), (String ((Ascii
       (False, False, True, True, False, True, True, False)), (String ((Ascii
       (True, True, False, False, True, True, True, False)),
       EmptyString)))))))))))))))) (Some (String ((Ascii (True, False, True,
       False, False, False, True, False)), (String ((Ascii (True, False,
       False, False, False, True, True, False)), (String ((Ascii (True, True,
       False, False, True, True, True, False)), (String ((Ascii (False,
       False, True, False, True, True, True, False)), EmptyString)))))))))),
    Nil)))), Nil)))))))) }
