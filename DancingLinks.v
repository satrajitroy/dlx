From Stdlib Require Import List String Bool Arith Ascii.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lia.

Import ListNotations.

Open Scope string_scope.


Module DLX.

  Definition Col := string.
  Definition Color := option ascii.

  Record Item := {
    col : Col;
    color : Color
  }.

  Definition Row := list Item.

  Record Problem := {
    primary : list Col;
    secondary : list Col;
    rows : list Row
  }.

  Definition item_matches_col (c : Col) (it : Item) : bool := String.eqb c (col it).

  Definition row_has_col (c : Col) (r : Row) : bool := existsb (item_matches_col c) r.

  Definition row_color_for (c : Col) (r : Row) : Color :=
    match find (item_matches_col c) r with
    | Some it => color it
    | None => None
    end.

  Definition compatible_on_col (c : Col) (chosen candidate : Row) : bool :=
    match row_color_for c chosen, row_color_for c candidate with
    | None, _ => true
    | _, None => true
    | Some a, Some b => Ascii.eqb a b
    end.

  Definition conflicts_with (chosen candidate : Row) : bool :=
    existsb
      (fun it =>
        let c := col it in
        if row_has_col c candidate
        then
          match color it with
          | None => true
          | Some _ => negb (compatible_on_col c chosen candidate)
          end
        else false)
      chosen.

  Definition remove_conflicting_rows (chosen : Row) (rs : list Row) : list Row := filter (fun r => negb (conflicts_with chosen r)) rs.

  Definition remove_primary_cols_covered_by
    (r : Row)
    (ps : list Col)
    : list Col :=
    filter (fun c => negb (row_has_col c r)) ps.

  Definition column_len (c : Col) (rs : list Row) : nat := List.length (filter (row_has_col c) rs).

  Fixpoint best_column_aux
    (ps : list Col)
    (rs : list Row)
    (best : option Col)
    (bestLen : nat)
    : option Col :=
    match ps with
    | [] => best
    | c :: cs =>
        let len := column_len c rs in
        if Nat.leb len bestLen
        then best_column_aux cs rs (Some c) len
        else best_column_aux cs rs best bestLen
    end.

  Definition best_column (ps : list Col) (rs : list Row) : option Col :=
    best_column_aux ps rs None (S (List.length rs)).

  Fixpoint search_fuel
    (fuel : nat)
    (ps : list Col)
    (rs : list Row)
    (chosen : list Row)
    : list (list Row) :=
    match fuel with
    | O => []
    | S fuel' =>
        match ps with
        | [] => [rev chosen]
        | _ =>
            match best_column ps rs with
            | None => []
            | Some c =>
                let candidates := filter (row_has_col c) rs in
                flat_map
                  (fun r =>
                    let ps' := remove_primary_cols_covered_by r ps in
                    let rs' := remove_conflicting_rows r rs in
                    search_fuel fuel' ps' rs' (r :: chosen))
                  candidates
            end
        end
    end.

  Definition solve (fuel : nat) (p : Problem) : list (list Row) := search_fuel fuel (primary p) (rows p) [].

End DLX.

Module DLXGeneric.

  Record EqType := {
    carrier : Type;
    eqb : carrier -> carrier -> bool
  }.

  Section WithCol.

    Variable E : EqType.

    Definition Col := carrier E.
    Definition Row := list Col.

    Record Problem := {
      primary : list Col;
      secondary : list Col;
      rows : list Row
    }.

    Definition row_has_col (c : Col) (r : Row) : bool :=
      existsb (eqb E c) r.

    Definition remove_conflicting_rows (chosen : Row) (rs : list Row) : list Row :=
      filter
        (fun r =>
          negb (existsb (fun c => row_has_col c r) chosen))
        rs.

    Definition remove_primary_cols_covered_by
      (r : Row)
      (ps : list Col)
      : list Col :=
      filter (fun c => negb (row_has_col c r)) ps.

    Definition column_len (c : Col) (rs : list Row) : nat :=
      List.length (filter (row_has_col c) rs).

    Fixpoint best_column_aux
      (ps : list Col)
      (rs : list Row)
      (best : option Col)
      (bestLen : nat)
      : option Col :=
      match ps with
      | [] => best
      | c :: cs =>
          let len := column_len c rs in
          if Nat.leb len bestLen
          then best_column_aux cs rs (Some c) len
          else best_column_aux cs rs best bestLen
      end.

    Definition best_column (ps : list Col) (rs : list Row) : option Col := best_column_aux ps rs None (S (List.length rs)).

    Fixpoint search_fuel
      (fuel : nat)
      (ps : list Col)
      (rs : list Row)
      (chosen : list Row)
      : list (list Row) :=
      match fuel with
      | O => []
      | S fuel' =>
          match ps with
          | [] => [rev chosen]
          | _ =>
              match best_column ps rs with
              | None => []
              | Some c =>
                  let candidates := filter (row_has_col c) rs in
                  flat_map
                    (fun r =>
                      let ps' := remove_primary_cols_covered_by r ps in
                      let rs' := remove_conflicting_rows r rs in
                      search_fuel fuel' ps' rs' (r :: chosen))
                    candidates
              end
          end
      end.

    Definition solve (fuel : nat) (p : Problem) : list (list Row) := search_fuel fuel (primary p) (rows p) [].

  End WithCol.

End DLXGeneric.

Module ColoredDLXGeneric.

  Record EqType := {
    carrier : Type;
    eqb : carrier -> carrier -> bool
  }.

  Section WithCol.

    Variable E : EqType.

    Definition Col := carrier E.

    Record Item := {
      item_col : Col;
      item_color : option Col
    }.

    Definition Row := list Item.

  Definition option_col_eqb
    (a b : option Col)
    : bool :=
    match a, b with
    | None, None => true
    | Some x, Some y => eqb E x y
    | _, _ => false
    end.

  Definition item_eqb
    (a b : Item)
    : bool :=
    eqb E (item_col a) (item_col b) &&
    option_col_eqb (item_color a) (item_color b).

  Fixpoint row_eqb
    (r1 r2 : Row)
    : bool :=
    match r1, r2 with
    | [], [] => true
    | i1 :: t1, i2 :: t2 =>
        item_eqb i1 i2 && row_eqb t1 t2
    | _, _ => false
    end.

    Record Problem := {
      primary : list Col;
      secondary : list Col;
      rows : list Row
    }.

    Definition item_has_col (c : Col) (it : Item) : bool :=
      eqb E c (item_col it).

    Definition row_has_col (c : Col) (r : Row) : bool :=
      existsb (item_has_col c) r.

    Definition color_for_col (c : Col) (r : Row) : option Col :=
      match find (item_has_col c) r with
      | Some it => item_color it
      | None => None
      end.

    Definition colors_compatible
      (a b : option Col)
      : bool :=
      match a, b with
      | None, _ => true
      | _, None => true
      | Some x, Some y => eqb E x y
      end.

    Definition conflict_on_col
      (c : Col)
      (chosen candidate : Row)
      : bool :=
      if row_has_col c candidate
      then negb (colors_compatible
                  (color_for_col c chosen)
                  (color_for_col c candidate))
      else false.

    Definition conflicts_with
      (chosen candidate : Row)
      : bool :=
      existsb
        (fun it =>
          let c := item_col it in
          if row_has_col c candidate
          then
            match item_color it with
            | None => true
            | Some _ => conflict_on_col c chosen candidate
            end
          else false)
        chosen.

  Definition remove_conflicting_rows
    (chosen : Row)
    (rs : list Row)
    : list Row :=
    filter
      (fun r =>
        negb (row_eqb chosen r) &&
        negb (conflicts_with chosen r))
      rs.

    Definition remove_primary_cols_covered_by
      (r : Row)
      (ps : list Col)
      : list Col :=
      filter (fun c => negb (row_has_col c r)) ps.

    Definition column_len (c : Col) (rs : list Row) : nat :=
      List.length (filter (row_has_col c) rs).

    Fixpoint best_column_aux
      (ps : list Col)
      (rs : list Row)
      (best : option Col)
      (bestLen : nat)
      : option Col :=
      match ps with
      | [] => best
      | c :: cs =>
          let len := column_len c rs in
          if Nat.leb len bestLen
          then best_column_aux cs rs (Some c) len
          else best_column_aux cs rs best bestLen
      end.

    Definition best_column (ps : list Col) (rs : list Row) : option Col :=
      best_column_aux ps rs None (S (List.length rs)).

    Fixpoint search_fuel
      (fuel : nat)
      (ps : list Col)
      (rs : list Row)
      (chosen : list Row)
      : list (list Row) :=
      match fuel with
      | O => []
      | S fuel' =>
          match ps with
          | [] => [chosen]
          | _ =>
              match best_column ps rs with
              | None => []
              | Some c =>
                  let candidates := filter (row_has_col c) rs in
                  flat_map
                    (fun r =>
                      let ps' := remove_primary_cols_covered_by r ps in
                      let rs' := remove_conflicting_rows r rs in
                      search_fuel fuel' ps' rs' (r :: chosen))
                    candidates
              end
          end
      end.

    Definition solve (fuel : nat) (p : Problem) : list (list Row) :=
      search_fuel fuel (primary p) (rows p) [].

  End WithCol.

End ColoredDLXGeneric.

Module GeneralSudokuDLX.

  Inductive GCol :=
  | Cell   : nat -> nat -> GCol
  | RowSym : nat -> nat -> GCol
  | ColSym : nat -> nat -> GCol
  | BoxSym : nat -> nat -> nat -> GCol.

  Definition gcol_eqb (a b : GCol) : bool :=
    match a, b with
    | Cell r1 c1, Cell r2 c2 =>
        Nat.eqb r1 r2 && Nat.eqb c1 c2
    | RowSym r1 s1, RowSym r2 s2 =>
        Nat.eqb r1 r2 && Nat.eqb s1 s2
    | ColSym c1 s1, ColSym c2 s2 =>
        Nat.eqb c1 c2 && Nat.eqb s1 s2
    | BoxSym br1 bc1 s1, BoxSym br2 bc2 s2 =>
        Nat.eqb br1 br2 && Nat.eqb bc1 bc2 && Nat.eqb s1 s2
    | _, _ => false
    end.

  Definition Row := list GCol.

  Record Problem := {
    primary : list GCol;
    secondary : list GCol;
    rows : list Row
  }.

  Definition row_has_col (c : GCol) (r : Row) : bool :=
    existsb (gcol_eqb c) r.

  Definition rows_count (R r : nat) : nat := R * r.
  Definition cols_count (C c : nat) : nat := C * c.
  Definition box_size  (r c : nat) : nat := r * c.

  Definition max3 (a b c : nat) : nat :=
    Nat.max a (Nat.max b c).

  Definition alphabet_size (R C r c : nat) : nat :=
    max3 (rows_count R r) (cols_count C c) (box_size r c).

  Definition row_indices (R r : nat) : list nat :=
    seq 0 (rows_count R r).

  Definition col_indices (C c : nat) : list nat :=
    seq 0 (cols_count C c).

  Definition symbols (R C r c : nat) : list nat :=
    seq 0 (alphabet_size R C r c).

  Definition box_row_of (r row : nat) : nat :=
    row / r.

  Definition box_col_of (c col : nat) : nat :=
    col / c.

  Definition candidate_row
    (R C r c row col sym : nat)
    : Row :=
    [
      Cell row col;
      RowSym row sym;
      ColSym col sym;
      BoxSym (box_row_of r row) (box_col_of c col) sym
    ].

  Definition all_cells
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun row =>
        map (fun col => Cell row col) (col_indices C c))
      (row_indices R r).

  Definition all_row_symbol_constraints
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun row =>
        map (fun sym => RowSym row sym) (symbols R C r c))
      (row_indices R r).

  Definition all_col_symbol_constraints
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun col =>
        map (fun sym => ColSym col sym) (symbols R C r c))
      (col_indices C c).

  Definition all_box_symbol_constraints
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun br =>
        flat_map
          (fun bc =>
            map (fun sym => BoxSym br bc sym) (symbols R C r c))
          (seq 0 C))
      (seq 0 R).

  Definition all_candidate_rows
    (R C r c : nat)
    : list Row :=
    flat_map
      (fun row =>
        flat_map
          (fun col =>
            map
              (fun sym => candidate_row R C r c row col sym)
              (symbols R C r c))
          (col_indices C c))
      (row_indices R r).

  Definition SudokuEq : DLXGeneric.EqType :=
    {|
      DLXGeneric.carrier := GCol;
      DLXGeneric.eqb := gcol_eqb
    |}.

  Definition generalized_sudoku_problem
    (R C r c : nat)
    : DLXGeneric.Problem SudokuEq :=
    @DLXGeneric.Build_Problem
      SudokuEq
      (all_cells R C r c)
      (all_row_symbol_constraints R C r c ++
      all_col_symbol_constraints R C r c ++
      all_box_symbol_constraints R C r c)
      (all_candidate_rows R C r c).

  (* Definition generalized_sudoku_problem
    (R C r c : nat)
    : Problem :=
    {|
      primary := all_cells R C r c;

      secondary :=
        all_row_symbol_constraints R C r c ++
        all_col_symbol_constraints R C r c ++
        all_box_symbol_constraints R C r c;

      rows := all_candidate_rows R C r c
    |}. *)

End GeneralSudokuDLX.

Module GenericColoredProblem.

  Import ColoredDLXGeneric.

  Definition StringEq : EqType :=
    {|
      carrier := string;
      eqb := String.eqb
    |}.

  Definition CItem := ColoredDLXGeneric.Item StringEq.
  Definition CRow := ColoredDLXGeneric.Row StringEq.

  Definition citem
    (col : string)
    (color : option string)
    : ColoredDLXGeneric.Item StringEq :=
    @ColoredDLXGeneric.Build_Item
      StringEq
      col
      color.

  Definition primary_citem (item : string) : CItem :=
    citem item None.

  Definition secondary_citem (src : string) (source_color : option string) : CItem :=
    citem src source_color.

  Definition source_items_crow
    (src : string)
    (items : list string)
    (_product_color source_color : option string)
    : CRow :=
    List.app (List.map primary_citem items) [secondary_citem src source_color].

  Record ColoredProblem := {
    c_primary   : list string;
    c_secondary : list string;
    c_rows      : list CRow
  }.

  Definition indexed {A} (xs : list A) : list (nat * A) :=
    combine (seq 0 (List.length xs)) xs.

End GenericColoredProblem.

Module GeneratedWarehouse.

  Import GenericColoredProblem.

  Definition ascii_of_digit (d : nat) : ascii :=
    match d with
    | 0 => "0"%char | 1 => "1"%char | 2 => "2"%char
    | 3 => "3"%char | 4 => "4"%char | 5 => "5"%char
    | 6 => "6"%char | 7 => "7"%char | 8 => "8"%char
    | _ => "9"%char
    end.

  Fixpoint digits_rev_fuel (fuel n : nat) : list nat :=
    match fuel with
    | 0 => []
    | S fuel' =>
        let d := Nat.modulo n 10 in
        if Nat.ltb n 10 then [d]
        else d :: digits_rev_fuel fuel' (Nat.div n 10)
    end.

  Fixpoint string_of_ascii_list (xs : list ascii) : string :=
    match xs with
    | [] => EmptyString
    | x :: xs' => String x (string_of_ascii_list xs')
    end.

  Definition nat_to_string (n : nat) : string :=
    string_of_ascii_list
      (List.map ascii_of_digit
        (List.rev (digits_rev_fuel (S n) n))).

  Definition label (prefix : string) (i : nat) : string :=
    String.append prefix (nat_to_string (S i)).

  Definition generated_names (prefix : string) (n : nat) : list string :=
    List.map (label prefix) (seq 0 n).

  Definition nth_option {A} (xs : list A) (i : nat) : option A :=
    nth_error xs i.

  Definition choose_color
    (colors : list string)
    (i : nat)
    : option string :=
    match List.length colors with
    | 0 => None
    | len => nth_option colors (Nat.modulo i len)
    end.

  Definition generated_colored_rows
    (items sources product_colors source_reqs : list string)
    : list CRow :=
    flat_map
      (fun '(si, src) =>
        flat_map
          (fun '(ci, pcolor) =>
            let carried :=
              List.map snd
                (List.filter
                  (fun '(ii, _) =>
                    Nat.eqb (Nat.modulo (si + ii + ci) 2) 0)
                  (indexed items))
            in
            match carried with
            | [] => []
            | _ =>
                let source_color := choose_color source_reqs si in
                [source_items_crow src carried (Some pcolor) source_color]
            end)
          (indexed product_colors))
      (indexed sources).

  Definition assigned_items_for_source_shifted
    (items : list string)
    (n_sources witness_id source_id : nat)
    : list string :=
    List.map snd
      (List.filter
        (fun '(ii, _) =>
          Nat.eqb
            (Nat.modulo (ii + witness_id) n_sources)
            source_id)
        (indexed items)).

  Definition guaranteed_rows_for_witness
    (items sources : list string)
    (witness_id : nat)
    : list CRow :=
    List.map
      (fun '(si, src) =>
        source_items_crow
          src
          (assigned_items_for_source_shifted
              items
              (List.length sources)
              witness_id
              si)
          None
          None)
      (indexed sources).

  Definition guaranteed_k_rows
    (items sources : list string)
    (k : nat)
    : list CRow :=
    flat_map
      (fun witness_id =>
        guaranteed_rows_for_witness items sources witness_id)
      (seq 0 k).

  Definition generated_colored_problem
    (n_items n_sources n_product_colors n_source_reqs : nat)
    : ColoredDLXGeneric.Problem StringEq :=
    let items := generated_names "item" n_items in
    let sources := generated_names "src" n_sources in
    let product_colors := generated_names "color" n_product_colors in
    let source_reqs := generated_names "req" n_source_reqs in
    @ColoredDLXGeneric.Build_Problem
      StringEq
      items
      sources
      (generated_colored_rows items sources product_colors source_reqs).

  Definition guaranteed_k_problem
    (n_items n_sources k : nat)
    : ColoredDLXGeneric.Problem StringEq :=
    let items := GeneratedWarehouse.generated_names "item" n_items in
    let sources := GeneratedWarehouse.generated_names "src" n_sources in
    @ColoredDLXGeneric.Build_Problem
      StringEq
      items
      sources
      (guaranteed_k_rows items sources k).

  Definition guaranteed_rows_for_witness_colored
    (items sources product_colors source_reqs : list string)
    (witness_id : nat)
    : list CRow :=
    List.map
      (fun '(si, src) =>
        let product_color :=
          GeneratedWarehouse.choose_color product_colors (witness_id + si) in
        let source_color :=
          GeneratedWarehouse.choose_color source_reqs si in
        source_items_crow
          src
          (assigned_items_for_source_shifted
              items
              (List.length sources)
              witness_id
              si)
          product_color
          source_color)
      (indexed sources).

  Definition guaranteed_k_colored_rows
    (items sources product_colors source_reqs : list string)
    (k : nat)
    : list CRow :=
    flat_map
      (fun witness_id =>
        guaranteed_rows_for_witness_colored
          items sources product_colors source_reqs witness_id)
      (seq 0 k).

  Definition guaranteed_k_colored_problem
    (n_items n_sources n_product_colors n_source_reqs k : nat)
    : ColoredDLXGeneric.Problem StringEq :=
    let items := GeneratedWarehouse.generated_names "item" n_items in
    let sources := GeneratedWarehouse.generated_names "src" n_sources in
    let product_colors := GeneratedWarehouse.generated_names "color" n_product_colors in
    let source_reqs := GeneratedWarehouse.generated_names "req" n_source_reqs in
    @ColoredDLXGeneric.Build_Problem
      StringEq
      items
      sources
      (guaranteed_k_colored_rows
        items sources product_colors source_reqs k).

End GeneratedWarehouse.

Module GeneralSudokuColoredDLX.

  Import ColoredDLXGeneric.

  Inductive GCol :=
  | Cell   : nat -> nat -> GCol
  | RowSym : nat -> nat -> GCol
  | ColSym : nat -> nat -> GCol
  | BoxSym : nat -> nat -> nat -> GCol.

  Definition gcol_eqb (a b : GCol) : bool :=
    match a, b with
    | Cell r1 c1, Cell r2 c2 =>
        Nat.eqb r1 r2 && Nat.eqb c1 c2
    | RowSym r1 s1, RowSym r2 s2 =>
        Nat.eqb r1 r2 && Nat.eqb s1 s2
    | ColSym c1 s1, ColSym c2 s2 =>
        Nat.eqb c1 c2 && Nat.eqb s1 s2
    | BoxSym br1 bc1 s1, BoxSym br2 bc2 s2 =>
        Nat.eqb br1 br2 && Nat.eqb bc1 bc2 && Nat.eqb s1 s2
    | _, _ => false
    end.

  Definition SudokuEq : EqType :=
    {|
      carrier := GCol;
      eqb := gcol_eqb
    |}.

  Definition SItem := Item SudokuEq.
  Definition SRow := Row SudokuEq.
  Definition SProblem := Problem SudokuEq.

  Definition sitem (c : GCol) : SItem :=
    @Build_Item SudokuEq c None.

  Definition rows_count (R r : nat) : nat := R * r.
  Definition cols_count (C c : nat) : nat := C * c.
  Definition box_size  (r c : nat) : nat := r * c.

  Definition max3 (a b c : nat) : nat :=
    Nat.max a (Nat.max b c).

  Definition alphabet_size (R C r c : nat) : nat :=
    max3 (rows_count R r) (cols_count C c) (box_size r c).

  Definition row_indices (R r : nat) : list nat :=
    seq 0 (rows_count R r).

  Definition col_indices (C c : nat) : list nat :=
    seq 0 (cols_count C c).

  Definition symbols (R C r c : nat) : list nat :=
    seq 0 (alphabet_size R C r c).

  Definition box_row_of (r row : nat) : nat :=
    row / r.

  Definition box_col_of (c col : nat) : nat :=
    col / c.

  Definition candidate_row
    (R C r c row col sym : nat)
    : SRow :=
    [
      sitem (Cell row col);
      sitem (RowSym row sym);
      sitem (ColSym col sym);
      sitem (BoxSym (box_row_of r row) (box_col_of c col) sym)
    ].

  Definition all_cells
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun row =>
        List.map (fun col => Cell row col) (col_indices C c))
      (row_indices R r).

  Definition all_row_symbol_constraints
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun row =>
        List.map (fun sym => RowSym row sym) (symbols R C r c))
      (row_indices R r).

  Definition all_col_symbol_constraints
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun col =>
        List.map (fun sym => ColSym col sym) (symbols R C r c))
      (col_indices C c).

  Definition all_box_symbol_constraints
    (R C r c : nat)
    : list GCol :=
    flat_map
      (fun br =>
        flat_map
          (fun bc =>
            List.map (fun sym => BoxSym br bc sym) (symbols R C r c))
          (seq 0 C))
      (seq 0 R).

  Definition all_candidate_rows
    (R C r c : nat)
    : list SRow :=
    flat_map
      (fun row =>
        flat_map
          (fun col =>
            List.map
              (fun sym => candidate_row R C r c row col sym)
              (symbols R C r c))
          (col_indices C c))
      (row_indices R r).

  Definition generalized_sudoku_problem
    (R C r c : nat)
    : SProblem :=
    @Build_Problem
      SudokuEq
      (all_cells R C r c)
      (all_row_symbol_constraints R C r c ++
      all_col_symbol_constraints R C r c ++
      all_box_symbol_constraints R C r c)
      (all_candidate_rows R C r c).

End GeneralSudokuColoredDLX.

Module CombinatoricsDLX.

  Import ColoredDLXGeneric.

  Inductive CCol :=
  | Slot : nat -> CCol
  | Value : nat -> CCol
  | Occur : nat -> CCol
  | PickOne : CCol
  | PartAt : nat -> nat -> CCol
  | QRow : nat -> CCol
  | QCol : nat -> CCol
  | QDiag1 : nat -> CCol
  | QDiag2 : nat -> CCol.

  Definition ccol_eqb (a b : CCol) : bool :=
    match a, b with
    | Slot i, Slot j => Nat.eqb i j
    | Value i, Value j => Nat.eqb i j
    | Occur i, Occur j => Nat.eqb i j
    | PickOne, PickOne => true
    | PartAt i x, PartAt j y => Nat.eqb i j && Nat.eqb x y
    | QRow i, QRow j => Nat.eqb i j
    | QCol i, QCol j => Nat.eqb i j
    | QDiag1 i, QDiag1 j => Nat.eqb i j
    | QDiag2 i, QDiag2 j => Nat.eqb i j
    | _, _ => false
    end.

  Definition CombEq : EqType :=
    {|
      carrier := CCol;
      eqb := ccol_eqb
    |}.

  Definition CItem := Item CombEq.
  Definition CRow := Row CombEq.
  Definition CProblem := Problem CombEq.

  Definition item (c : CCol) : CItem :=
    @Build_Item CombEq c None.

  Definition make_problem
    (primary secondary : list CCol)
    (rows : list CRow)
    : CProblem :=
    @Build_Problem CombEq primary secondary rows.

  Definition slots (k : nat) : list CCol :=
    List.map Slot (seq 0 k).

  Definition values (n : nat) : list CCol :=
    List.map Value (seq 0 n).

  Definition tuple_row (slot value : nat) : CRow :=
    [item (Slot slot); item (Value value)].

  Definition assignment_rows (k n : nat) : list CRow :=
    flat_map
      (fun s =>
        List.map (fun v => tuple_row s v) (seq 0 n))
      (seq 0 k).

  (* k-tuples from n values, reuse allowed.
    Each slot is filled exactly once.
    Values may repeat. *)
  Definition tuple_problem (k n : nat) : CProblem :=
    make_problem
      (slots k)
      []
      (assignment_rows k n).

  (* k-permutations from n values, reuse forbidden.
    Each slot is filled exactly once.
    Each value is used at most once. *)
  Definition permutation_problem (k n : nat) : CProblem :=
    make_problem
      (slots k)
      (values n)
      (assignment_rows k n).

  (* Combination generator:
    choose k values from n, no repetition, order encoded by construction.

    Row means:
      slot s receives value v

    To avoid permutations of the same combination, only allow:
      value >= slot
    and roughly increasing choices are better enforced by generated candidate rows.
    The clean DLX encoding below uses whole combinations as rows. *)

  Fixpoint combinations_from
    (k start n : nat)
    : list (list nat) :=
    match k with
    | 0 => [[]]
    | S k' =>
        flat_map
          (fun v =>
            List.map
              (fun rest => v :: rest)
              (combinations_from k' (S v) n))
          (seq start (n - start))
    end.

  Definition combinations (k n : nat) : list (list nat) :=
    combinations_from k 0 n.

  Fixpoint combination_cols_aux
    (slot : nat)
    (xs : list nat)
    : list CCol :=
    match xs with
    | [] => []
    | x :: xs' => Slot slot :: Value x :: combination_cols_aux (S slot) xs'
    end.

  Definition combination_row (xs : list nat) : CRow :=
    List.map item (PickOne :: combination_cols_aux 0 xs).

  (* Choose exactly one k-combination. *)
  Definition combination_problem (k n : nat) : CProblem :=
    make_problem
      [PickOne]
      []
      (List.map combination_row (combinations k n)).

  (* Integer partitions *)

  Fixpoint sum_nat (xs : list nat) : nat :=
    match xs with
    | [] => 0
    | x :: xs' => x + sum_nat xs'
    end.

  Fixpoint nonincreasing_from (prev : nat) (xs : list nat) : bool :=
    match xs with
    | [] => true
    | x :: xs' =>
        Nat.leb x prev && nonincreasing_from x xs'
    end.

  Definition nonincreasing (xs : list nat) : bool :=
    match xs with
    | [] => true
    | x :: xs' => nonincreasing_from x xs'
    end.

    Definition is_partition_of (n : nat) (xs : list nat) : bool :=
      Nat.eqb (sum_nat xs) n && nonincreasing xs.

    Fixpoint partitions_bounded
      (fuel n max_part : nat)
      : list (list nat) :=
      match fuel with
      | 0 => []
      | S fuel' =>
          match n with
          | 0 => [[]]
          | S _ =>
              flat_map
                (fun x =>
                  List.map
                    (fun rest => x :: rest)
                    (partitions_bounded fuel' (n - x) x))
                (seq 1 max_part)
          end
      end.

  Definition partitions_of (n : nat) : list (list nat) :=
    List.filter
      (is_partition_of n)
      (partitions_bounded n n n).

  Fixpoint partition_cols_aux
    (i : nat)
    (xs : list nat)
    : list CCol :=
    match xs with
    | [] => []
    | x :: xs' => PartAt i x :: partition_cols_aux (S i) xs'
    end.

  Definition partition_row (xs : list nat) : CRow :=
    List.map item (PickOne :: partition_cols_aux 0 xs).

  (* Choose exactly one valid partition of n. *)
  Definition partition_problem (n : nat) : CProblem :=
    make_problem
      [PickOne]
      []
      (List.map partition_row (partitions_of n)).

  Definition has_k_parts (k : nat) (xs : list nat) : bool :=
    Nat.eqb (List.length xs) k.

  Definition is_partition_of_k
    (n k : nat)
    (xs : list nat)
    : bool :=
    is_partition_of n xs && has_k_parts k xs.

  Definition partitions_of_k
    (n k : nat)
    : list (list nat) :=
    List.filter
      (is_partition_of_k n k)
      (partitions_bounded n n n).

  (* Choose exactly one valid integer partition of n with exactly k parts. *)
  Definition partition_problem_k
    (n k : nat)
    : CProblem :=
    make_problem
      [PickOne]
      []
      (List.map partition_row (partitions_of_k n k)).

  (* ------------------------------------------------------------ *)
  (* Set partitions via DLX                                       *)
  (* ------------------------------------------------------------ *)

  Fixpoint subsets (xs : list nat) : list (list nat) :=
    match xs with
    | [] => [[]]
    | x :: xs' =>
        let ss := subsets xs' in
        ss ++ List.map (fun s => x :: s) ss
    end.

  Definition nonempty_subsets (xs : list nat) : list (list nat) :=
    List.filter
      (fun s => negb (Nat.eqb (List.length s) 0))
      (subsets xs).

  Definition set_partition_row (xs : list nat) : CRow :=
    List.map item (List.map Value xs).

  (* Partition {0, ..., n-1} into any number of nonempty blocks.

     Primary columns:
       Value 0, Value 1, ..., Value (n-1)

     Candidate rows:
       every nonempty subset of {0, ..., n-1}

     A DLX solution chooses disjoint subsets covering every Value exactly once.
  *)
  Definition set_partition_problem (n : nat) : CProblem :=
    let elems := seq 0 n in
    make_problem
      (values n)
      []
      (List.map set_partition_row (nonempty_subsets elems)).

  Definition set_partition_k_row
    (slot : nat)
    (xs : list nat)
    : CRow :=
    List.map item (Slot slot :: List.map Value xs).

  Definition set_partition_k_rows
    (k n : nat)
    : list CRow :=
    let elems := seq 0 n in
    let blocks := nonempty_subsets elems in
    flat_map
      (fun s =>
        List.map
          (fun b => set_partition_k_row s b)
          blocks)
      (seq 0 k).

  (* Partition {0, ..., n-1} into exactly k nonempty blocks.

     Primary columns:
       Slot 0 ... Slot (k-1)
       Value 0 ... Value (n-1)

     Each chosen row covers:
       one block slot
       plus the elements in that block

     This gives labeled block slots, so full enumeration would contain
     duplicate labelings. For one/few demo solutions this is fine.
  *)
  Definition set_partition_k_problem (k n : nat) : CProblem :=
    make_problem
      (slots k ++ values n)
      []
      (set_partition_k_rows k n).

  Definition occurs (n : nat) : list CCol :=
    List.map Occur (seq 0 n).

  Definition multiset_partition_row (xs : list nat) : CRow :=
    List.map item (List.map Occur xs).

  (* Generate n multiset members using label_count distinct labels.
     Example:
       generated_multiset 7 3 = [0;1;2;0;1;2;0]

     If label_count = 0, return [] to avoid modulo by zero.
  *)
  Definition generated_multiset
    (n label_count : nat)
    : list nat :=
    match label_count with
    | 0 => []
    | S _ => List.map (fun i => Nat.modulo i label_count) (seq 0 n)
    end.

  Fixpoint repeat_nat (x count : nat) : list nat :=
    match count with
    | 0 => []
    | S count' => x :: repeat_nat x count'
    end.

  Fixpoint expand_counts_from
    (label : nat)
    (counts : list nat)
    : list nat :=
    match counts with
    | [] => []
    | c :: counts' =>
        repeat_nat label c ++ expand_counts_from (S label) counts'
    end.

  Definition expand_counts (counts : list nat) : list nat :=
    expand_counts_from 0 counts.

  Definition multiset_partition_problem (values0 : list nat) : CProblem :=
    let n := List.length values0 in
    let occs := seq 0 n in
    make_problem
      (occurs n)
      []
      (List.map multiset_partition_row (nonempty_subsets occs)).

  Definition multiset_partition_problem_generated (n label_count : nat)
    : CProblem := multiset_partition_problem (generated_multiset n label_count).

  Definition multiset_partition_problem_counts (counts : list nat) : CProblem :=
    multiset_partition_problem (expand_counts counts).

  Definition multiset_partition_k_row
    (slot : nat)
    (xs : list nat)
    : CRow :=
    List.map item (Slot slot :: List.map Occur xs).

  Definition multiset_partition_k_rows
    (k : nat)
    (values0 : list nat)
    : list CRow :=
    let n := List.length values0 in
    let occs := seq 0 n in
    let blocks := nonempty_subsets occs in
    flat_map
      (fun s =>
        List.map
          (fun b => multiset_partition_k_row s b)
          blocks)
      (seq 0 k).

  Definition multiset_partition_k_problem
    (k : nat)
    (values0 : list nat)
    : CProblem :=
    let n := List.length values0 in
    make_problem
      (slots k ++ occurs n)
      []
      (multiset_partition_k_rows k values0).

  Definition multiset_partition_k_problem_generated (k n label_count : nat) : CProblem :=
    multiset_partition_k_problem k (generated_multiset n label_count).

  Definition multiset_partition_k_problem_counts (k : nat) (counts : list nat) : CProblem :=
    multiset_partition_k_problem k (expand_counts counts).

  (* N-Queens *)

  Definition diag1 (r c : nat) : nat :=
    r + c.

  Definition diag2 (n r c : nat) : nat :=
    r + (n - 1 - c).

  Definition queen_row (n r c : nat) : CRow :=
    [
      item (QRow r);
      item (QCol c);
      item (QDiag1 (diag1 r c));
      item (QDiag2 (diag2 n r c))
    ].

  Definition queen_rows (n : nat) : list CRow :=
    flat_map
      (fun r =>
        List.map (fun c => queen_row n r c) (seq 0 n))
      (seq 0 n).

  Definition qrows (n : nat) : list CCol :=
    List.map QRow (seq 0 n).

  Definition qcols (n : nat) : list CCol :=
    List.map QCol (seq 0 n).

  Definition qdiag1s (n : nat) : list CCol :=
    List.map QDiag1 (seq 0 (2 * n - 1)).

  Definition qdiag2s (n : nat) : list CCol :=
    List.map QDiag2 (seq 0 (2 * n - 1)).

  Definition nqueens_problem (n : nat) : CProblem :=
    make_problem
      (qrows n ++ qcols n)
      (qdiag1s n ++ qdiag2s n)
      (queen_rows n).

End CombinatoricsDLX.

Module AssignmentDLX.

  Import ColoredDLXGeneric.

  Definition StringEq : EqType :=
    {|
      carrier := string;
      eqb := String.eqb
    |}.

  Definition AItem := Item StringEq.
  Definition ARow := Row StringEq.
  Definition AProblem := Problem StringEq.

  Definition item (col : string) (color : option string) : AItem :=
    @Build_Item StringEq col color.

  Definition append3 {A} (a b c : list A) : list A :=
    List.app a (List.app b c).

  Definition prefix (p x : string) : string :=
    String.append p x.

  Definition demand_col (d : string) : string :=
    prefix "Demand:" d.

  Definition resource_col (r : string) : string :=
    prefix "Resource:" r.

  Definition slot_col (s : string) : string :=
    prefix "Slot:" s.

  Definition resource_slot_col (r s : string) : string :=
    String.append "ResourceSlot:" (String.append r (String.append "@" s)).

  Definition capability_col (r cap : string) : string :=
    String.append "Capability:" (String.append r (String.append ":" cap)).

  Definition requirement_col (d req : string) : string :=
    String.append "Requirement:" (String.append d (String.append ":" req)).

  Definition row_for_assignment
    (demand resource slot : string)
    (capabilities requirements : list string)
    (compat_color : option string)
    : ARow :=
    append3
      [item (demand_col demand) None]
      [item (resource_slot_col resource slot) None]
      (List.app
        (List.map (fun cap => item (capability_col resource cap) compat_color) capabilities)
        (List.map (fun req => item (requirement_col demand req) compat_color) requirements)).

  Record AssignmentSpec := {
    demands : list string;
    resources : list string;
    slots : list string;

    resource_capabilities : string -> list string;
    demand_requirements : string -> list string;

    available : string -> string -> bool;
    can_satisfy : string -> string -> bool;

    compatibility_color : string -> string -> string -> option string
  }.

  Definition rows_for_spec (s : AssignmentSpec) : list ARow :=
    flat_map
      (fun d =>
        flat_map
          (fun r =>
            flat_map
              (fun t =>
                if andb (available s r t) (can_satisfy s r d)
                then
                  [row_for_assignment
                    d r t
                    (resource_capabilities s r)
                    (demand_requirements s d)
                    (compatibility_color s d r t)]
                else [])
              (slots s))
          (resources s))
      (demands s).

  Definition problem_for_spec (s : AssignmentSpec) : AProblem :=
    @Build_Problem
      StringEq
      (List.map demand_col (demands s))
      []
      (rows_for_spec s).

End AssignmentDLX.

Module GeneratedAssignmentDLX.

  Import AssignmentDLX.

  Definition generated_names
    (prefix : string)
    (n : nat)
    : list string :=
    List.map
      (fun i => String.append prefix (GeneratedWarehouse.nat_to_string (S i)))
      (seq 0 n).

  Definition has_capability
    (resource_id capability_id : nat)
    : bool :=
    Nat.eqb (Nat.modulo (resource_id + capability_id) 2) 0.

  Definition needs_requirement
    (demand_id requirement_id : nat)
    : bool :=
    Nat.eqb (Nat.modulo (demand_id + requirement_id) 2) 0.

  Definition generated_spec
    (n_demands n_resources n_slots n_caps n_reqs : nat)
    : AssignmentSpec :=

    let demands := generated_names "demand" n_demands in
    let resources := generated_names "resource" n_resources in
    let slots := generated_names "slot" n_slots in
    let caps := generated_names "cap" n_caps in
    let reqs := generated_names "req" n_reqs in

    {|
      demands := demands;
      resources := resources;
      slots := slots;

      resource_capabilities :=
        fun r =>
          match List.find (String.eqb r) resources with
          | None => []
          | Some _ => caps
          end;

      demand_requirements :=
        fun d =>
          match List.find (String.eqb d) demands with
          | None => []
          | Some _ => reqs
          end;

      available :=
        fun r s => true;

      can_satisfy :=
        fun r d => true;

      compatibility_color :=
        fun d r s => None
    |}.

  Definition generated_assignment_problem
    (n_demands n_resources n_slots n_caps n_reqs : nat)
    : AProblem :=
    problem_for_spec
      (generated_spec
        n_demands n_resources n_slots n_caps n_reqs).

  Definition indexed {A} (xs : list A) : list (nat * A) :=
    combine (seq 0 (List.length xs)) xs.

  Definition assigned_demands_for_resource_shifted
    (demands : list string)
    (n_resources witness_id resource_id : nat)
    : list string :=
    List.map snd
      (List.filter
        (fun '(di, _) =>
          Nat.eqb
            (Nat.modulo (di + witness_id) n_resources)
            resource_id)
        (indexed demands)).

  Definition nth_default {A} (default : A) (xs : list A) (i : nat) : A :=
    match nth_error xs i with
    | Some x => x
    | None => default
    end.

  Definition assigned_pair_id
    (n_resources n_slots witness_id demand_id : nat)
    : nat :=
    Nat.modulo (demand_id + witness_id) (n_resources * n_slots).

  Definition guaranteed_rows_for_witness
    (demands resources slots : list string)
    (witness_id : nat)
    : list AssignmentDLX.ARow :=
    let nr := List.length resources in
    let ns := List.length slots in
    match resources, slots with
    | [], _ => []
    | _, [] => []
    | default_r :: _, default_s :: _ =>
        List.map
          (fun '(di, demand) =>
            let pair := assigned_pair_id nr ns witness_id di in
            let ri := Nat.div pair ns in
            let si := Nat.modulo pair ns in
            let resource := nth_default default_r resources ri in
            let slot := nth_default default_s slots si in
            AssignmentDLX.row_for_assignment
              demand
              resource
              slot
              []
              []
              None)
          (indexed demands)
    end.

  Definition guaranteed_k_assignment_rows
    (demands resources slots : list string)
    (k : nat)
    : list AssignmentDLX.ARow :=
    flat_map
      (fun witness_id =>
        guaranteed_rows_for_witness demands resources slots witness_id)
      (seq 0 k).

  Definition generated_assignment_problem_guaranteed
    (n_demands n_resources n_slots n_caps n_reqs k : nat)
    : AssignmentDLX.AProblem :=
    let demands :=
      GeneratedAssignmentDLX.generated_names "demand" n_demands in
    let resources :=
      GeneratedAssignmentDLX.generated_names "resource" n_resources in
    let slots :=
      GeneratedAssignmentDLX.generated_names "slot" n_slots in

    @ColoredDLXGeneric.Build_Problem
      AssignmentDLX.StringEq
      (List.map AssignmentDLX.demand_col demands)
      []
      (guaranteed_k_assignment_rows demands resources slots k).

End GeneratedAssignmentDLX.

Definition sudoku_2x2x2x2 := match (@ColoredDLXGeneric.solve GeneralSudokuColoredDLX.SudokuEq 20 (GeneralSudokuColoredDLX.generalized_sudoku_problem 2 2 2 2)) with [] => 0 | s :: _ => List.length s end.
Program Definition sudoku_2x2x2x2_correct : sudoku_2x2x2x2 = 16 := _.

(* Definition sudoku_3x3x3x3 :=  match (@ColoredDLXGeneric.solve GeneralSudokuColoredDLX.SudokuEq 20 (GeneralSudokuColoredDLX.generalized_sudoku_problem 3 3 3 3)) with [] => 0 | s :: _ => List.length s end.
Program Definition sudoku_3x3x3x3_correct : sudoku_3x3x3x3 = 81 := _. *)

Definition item (c : DLX.Col) : DLX.Item := {| DLX.col := c; DLX.color := None |}.

Definition warehouse_case : DLX.Problem :=
  {|
    DLX.primary := ["Pencil"; "Glue"; "Paper"];
    DLX.secondary := ["W1"; "W2"; "W3"; "W4"];

    DLX.rows :=
      [
        [item "Pencil"; item "Glue"; item "W1"];
        [item "Glue"; item "Paper"; item "W2"];
        [item "Paper"; item "W3"];
        [item "Pencil"; item "W4"]
      ]
  |}.

Definition warehouse_basic := match (DLX.solve 20 warehouse_case) with [] => 0 | s => List.length s end.
Program Definition warehouse_basic_correct : warehouse_basic = 2 := _.

Definition StringEq : DLXGeneric.EqType :=
  {|
    DLXGeneric.carrier := string;
    DLXGeneric.eqb := String.eqb
  |}.

Definition warehouse_gen_case : DLXGeneric.Problem StringEq :=
  @DLXGeneric.Build_Problem
    StringEq
    ["Pencil"; "Glue"; "Paper"]
    ["W1"; "W2"; "W3"; "W4"]
    [
      ["Pencil"; "Glue"; "W1"];
      ["Glue"; "Paper"; "W2"];
      ["Paper"; "W3"];
      ["Pencil"; "W4"]
    ].

Definition warehouse_gen := match (@DLXGeneric.solve StringEq 20 warehouse_gen_case) with [] => 0 | s => List.length s end.
Program Definition warehouse_gen_correct : warehouse_gen = 2 := _.

Definition colored_warehouse_case : ColoredDLXGeneric.Problem GenericColoredProblem.StringEq :=

  @ColoredDLXGeneric.Build_Problem GenericColoredProblem.StringEq

    (* primary columns *)
    ["Pencil"; "Paper"; "Glue"]

    (* secondary columns *)
    ["Michaels"; "Walmart"; "Target"]

    (* rows *)
    [

      (* Michaels supplies Pencil + Glue in Red *)
      [
        GenericColoredProblem.citem "Pencil" (Some "Red");
        GenericColoredProblem.citem "Glue"   (Some "Red");
        GenericColoredProblem.citem "Michaels" (Some "East")
      ];

      (* Walmart supplies Paper + Glue in Blue *)
      [
        GenericColoredProblem.citem "Paper" (Some "Blue");
        GenericColoredProblem.citem "Glue"  (Some "Blue");
        GenericColoredProblem.citem "Walmart" (Some "West")
      ];

      (* Target supplies Pencil only in Blue *)
      [
        GenericColoredProblem.citem "Pencil" (Some "Blue");
        GenericColoredProblem.citem "Target" (Some "West")
      ];

      (* Michaels supplies Paper only in Red *)
      [
        GenericColoredProblem.citem "Paper" (Some "Red");
        GenericColoredProblem.citem "Michaels" (Some "East")
      ]

    ].

Definition warehouse_col := match (@ColoredDLXGeneric.solve GenericColoredProblem.StringEq 20 colored_warehouse_case) with [] => 0 | s => List.length s end.
Program Definition warehouse_col_correct : warehouse_col = 2 := _.

Definition colored_guaranteed := GeneratedWarehouse.guaranteed_k_colored_problem 10 (* items *) 4 (* sources *) 3 (* product colors *) 2 (* source requirement colors *) 5 (* guaranteed covers *).
Definition warehouse := match (@ColoredDLXGeneric.solve GenericColoredProblem.StringEq 20 colored_guaranteed) with [] => 0 | s => List.length s end.
Program Definition warehouse_correct : warehouse = 625 := _.

Definition alloc_res := GeneratedAssignmentDLX.generated_assignment_problem_guaranteed 5 (* demands *) 4 (* resources *) 3 (* slots *) 2 (* capabilities *) 2 (* requirements *) 5 (* guaranteed witness covers *).
Definition res_alloc := List.length (@ColoredDLXGeneric.solve AssignmentDLX.StringEq 64 alloc_res).
Program Definition res_alloc_correct : res_alloc = 738 := _.

(* ApiDemos.v *)
Module ApiDemos.

  Definition api_demo_tuple_3_5        (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.tuple_problem 3 5).
  Definition api_demo_permute_5_7      (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.permutation_problem 5 7).
  Definition api_demo_combine_5_7      (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.combination_problem 5 7).
  Definition api_demo_int_part_11      (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.partition_problem 11).
  Definition api_demo_int_part_k_11_7  (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.partition_problem_k 11 7).
  Definition api_demo_set_part_5       (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.set_partition_problem 5).
  Definition api_demo_set_part_k_3_5   (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.set_partition_k_problem 3 5).
  Definition api_demo_mset_part_7      (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.multiset_partition_problem_counts [1; 2; 4]).
  Definition api_demo_mset_part_k_4_12 (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.multiset_partition_k_problem 4 [1;2;4;5]).
  Definition api_demo_nqueens_7       (_ : unit) := @ColoredDLXGeneric.solve CombinatoricsDLX.CombEq 20 (CombinatoricsDLX.nqueens_problem 7).

  Definition api_demo_sudoku_rect_3x3_3x3 (_ : unit) := @ColoredDLXGeneric.solve GeneralSudokuColoredDLX.SudokuEq 20 (GeneralSudokuColoredDLX.generalized_sudoku_problem 3 3 3 3).
  Definition api_demo_sudoku_rect_4x5_5x4 (_ : unit) := @ColoredDLXGeneric.solve GeneralSudokuColoredDLX.SudokuEq 20 (GeneralSudokuColoredDLX.generalized_sudoku_problem 5 4 3 2).

  Definition api_demo_scheduling (_ : unit) := @ColoredDLXGeneric.solve AssignmentDLX.StringEq 64 (GeneratedAssignmentDLX.generated_assignment_problem_guaranteed 5 (* demands *) 4 (* resources *) 3 (* slots *) 2 (* capabilities *) 2 (* requirements *) 5 (* guaranteed witness covers *)).

  Definition api_demo_warehouse (_ : unit) := @ColoredDLXGeneric.solve GenericColoredProblem.StringEq 20 (GeneratedWarehouse.guaranteed_k_colored_problem 10 (* items *) 4 (* sources *) 3 (* product colors *) 2 (* source requirement colors *) 5 (* guaranteed covers *)).

End ApiDemos.

Program Definition tuple : (List.length (ApiDemos.api_demo_tuple_3_5 tt)) = 60 := _.
Program Definition perm  : (List.length (ApiDemos.api_demo_permute_5_7 tt)) = 2520 := _.
Program Definition comb  : (List.length (ApiDemos.api_demo_combine_5_7 tt)) = 21 := _.
Program Definition partn : (List.length (ApiDemos.api_demo_int_part_11 tt)) = 55 := _.
Program Definition partk : (List.length (ApiDemos.api_demo_int_part_k_11_7 tt)) = 5 := _.
Program Definition sets  : (List.length (ApiDemos.api_demo_set_part_5 tt)) = 877 := _.
Program Definition setk  : (List.length (ApiDemos.api_demo_set_part_k_3_5 tt)) = 150  := _.
Program Definition msets : (List.length (ApiDemos.api_demo_mset_part_7 tt)) = 877 := _.
Program Definition msetk : (List.length (ApiDemos.api_demo_mset_part_k_4_12 tt)) = 24 := _.
Program Definition nqns : (List.length (ApiDemos.api_demo_nqueens_7 tt)) = 40 := _.

Module ColoredDLXGenericProofs.

  Definition count_col_in_row
    {E : ColoredDLXGeneric.EqType}
    (c : ColoredDLXGeneric.Col E)
    (r : ColoredDLXGeneric.Row E)
    : nat :=
    if ColoredDLXGeneric.row_has_col E c r then 1 else 0.

  Definition count_col_in_solution
    {E : ColoredDLXGeneric.EqType}
    (c : ColoredDLXGeneric.Col E)
    (sol : list (ColoredDLXGeneric.Row E))
    : nat :=
    fold_right
      (fun r acc => count_col_in_row c r + acc)
      0
      sol.

  Definition primary_exactly_once
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    (sol : list (ColoredDLXGeneric.Row E))
    : Prop :=
    forall c,
      In c (ColoredDLXGeneric.primary E p) ->
      count_col_in_solution c sol = 1.

  Definition secondary_at_most_once
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    (sol : list (ColoredDLXGeneric.Row E))
    : Prop :=
    forall c,
      In c (ColoredDLXGeneric.secondary E p) ->
      count_col_in_solution c sol <= 1.

  Fixpoint row_compatible_with_all
    {E : ColoredDLXGeneric.EqType}
    (r : ColoredDLXGeneric.Row E)
    (rs : list (ColoredDLXGeneric.Row E))
    : Prop :=
    match rs with
    | [] => True
    | x :: xs =>
        ColoredDLXGeneric.conflicts_with E x r = false /\
        row_compatible_with_all r xs
    end.

  Fixpoint rows_pairwise_compatible
    {E : ColoredDLXGeneric.EqType}
    (rs : list (ColoredDLXGeneric.Row E))
    : Prop :=
    match rs with
    | [] => True
    | r :: rest =>
        row_compatible_with_all r rest /\
        rows_pairwise_compatible rest
    end.

  Definition rows_from_problem
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    (sol : list (ColoredDLXGeneric.Row E))
    : Prop :=
    forall r,
      In r sol ->
      In r (ColoredDLXGeneric.rows E p).

  Definition valid_solution
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    (sol : list (ColoredDLXGeneric.Row E))
    : Prop :=
    rows_from_problem p sol /\
    primary_exactly_once p sol /\
    rows_pairwise_compatible sol.

  Fixpoint covered_count
    {E : ColoredDLXGeneric.EqType}
    (c : ColoredDLXGeneric.Col E)
    (sol : list (ColoredDLXGeneric.Row E))
    : nat :=
    match sol with
    | [] => 0
    | r :: rs =>
        (if ColoredDLXGeneric.row_has_col E c r then 1 else 0)
        + covered_count c rs
    end.

  Definition primary_progress
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    (ps : list (ColoredDLXGeneric.Col E))
    (sol : list (ColoredDLXGeneric.Row E))
    : Prop :=
    forall c,
      In c (ColoredDLXGeneric.primary E p) ->
        (In c ps /\ count_col_in_solution c sol = 0) \/
        (~ In c ps /\ count_col_in_solution c sol = 1).

  Definition valid_colored_solution
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    (sol : list (ColoredDLXGeneric.Row E))
    : Prop :=
    primary_exactly_once p sol /\
    rows_pairwise_compatible sol.

  Definition rows_nonconflicting
    {E : ColoredDLXGeneric.EqType}
    (r1 r2 : ColoredDLXGeneric.Row E)
    : Prop :=
    ColoredDLXGeneric.conflicts_with E r1 r2 = false /\
    ColoredDLXGeneric.conflicts_with E r2 r1 = false.

  Definition primary_conflict_sound
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    : Prop :=
    forall r r0 c,
      In r (ColoredDLXGeneric.rows E p) ->
      In r0 (ColoredDLXGeneric.rows E p) ->
      In c (ColoredDLXGeneric.primary E p) ->
      r <> r0 ->
      ColoredDLXGeneric.row_has_col E c r = true ->
      ColoredDLXGeneric.row_has_col E c r0 = true ->
      ColoredDLXGeneric.conflicts_with E r r0 = true.

  Lemma remove_primary_cols_covered_by_sound :
    forall E r ps c,
      In c (@ColoredDLXGeneric.remove_primary_cols_covered_by E r ps) ->
      In c ps /\
      @ColoredDLXGeneric.row_has_col E c r = false.
  Proof.
    intros E r ps.
    induction ps as [| p ps IH]; intros c H.
    - simpl in H.
      contradiction.
    - simpl in H.
      destruct (ColoredDLXGeneric.row_has_col E p r) eqn:Hp.
      + apply IH in H.
        destruct H as [Hin Hfalse].
        split.
        * right. exact Hin.
        * exact Hfalse.
      + simpl in H.
        destruct H as [Hc | Htail].
        * subst.
          split.
          -- left. reflexivity.
          -- exact Hp.
        * apply IH in Htail.
          destruct Htail as [Hin Hfalse].
          split.
          -- right. exact Hin.
          -- exact Hfalse.
  Qed.

  Lemma remove_primary_cols_covered_by_keep :
    forall E r ps c,
      In c ps ->
      ColoredDLXGeneric.row_has_col E c r = false ->
      In c (ColoredDLXGeneric.remove_primary_cols_covered_by E r ps).
  Proof.
    intros E r ps.
    induction ps as [| x xs IH]; intros c Hin Hnot.
    - contradiction.
    - simpl.
      destruct Hin as [Hx | Htail].
      + subst x.
        rewrite Hnot.
        simpl.
        left.
        reflexivity.
      + destruct (ColoredDLXGeneric.row_has_col E x r) eqn:Hxcover.
        * apply IH; assumption.
        * simpl.
          right.
          apply IH; assumption.
  Qed.

  Lemma remove_conflicting_rows_sound :
    forall
      (E : ColoredDLXGeneric.EqType)
      (chosen : ColoredDLXGeneric.Row E)
      (rs : list (ColoredDLXGeneric.Row E))
      (r : ColoredDLXGeneric.Row E),
        In r (@ColoredDLXGeneric.remove_conflicting_rows E chosen rs) ->
        In r rs /\
        @ColoredDLXGeneric.row_eqb E chosen r = false /\
        @ColoredDLXGeneric.conflicts_with E chosen r = false.
  Proof.
    intros E chosen rs r H.
    unfold ColoredDLXGeneric.remove_conflicting_rows in H.

    apply filter_In in H.
    destruct H as [Hin Hkeep].

    apply andb_true_iff in Hkeep.
    destruct Hkeep as [Hneq Hconf].

    apply negb_true_iff in Hneq.
    apply negb_true_iff in Hconf.

    repeat split.
    - exact Hin.
    - exact Hneq.
    - exact Hconf.
  Qed.

  Lemma candidate_from_best_column :
    forall E c rs r,
      In r (filter (@ColoredDLXGeneric.row_has_col E c) rs) ->
      In r rs /\
      @ColoredDLXGeneric.row_has_col E c r = true.
  Proof.
    intros E c rs r H.
    apply List.filter_In in H.
    destruct H as [Hin Hhas].
    split; assumption.
  Qed.
  Lemma primary_progress_done :
    forall
      (E : ColoredDLXGeneric.EqType)
      (p : ColoredDLXGeneric.Problem E)
      (chosen : list (ColoredDLXGeneric.Row E)),
      primary_progress p [] chosen ->
      primary_exactly_once p chosen.
  Proof.
    intros E p chosen Hprog.
    unfold primary_exactly_once.
    intros c Hc.

    unfold primary_progress in Hprog.
    specialize (Hprog c Hc).

    destruct Hprog as [[HinEmpty _] | [_ Hcount]].
    - contradiction.
    - exact Hcount.
  Qed.

  Lemma count_col_in_solution_app :
    forall
      (E : ColoredDLXGeneric.EqType)
      (c : ColoredDLXGeneric.Col E)
      (xs ys : list (ColoredDLXGeneric.Row E)),
      count_col_in_solution c (xs ++ ys) =
      count_col_in_solution c xs + count_col_in_solution c ys.
  Proof.
    intros E c xs.
    induction xs as [| x xs IH]; intros ys.
    - simpl. reflexivity.
    - simpl.
      rewrite IH.
      lia.
  Qed.

  Definition search_state_valid
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    (ps : list (ColoredDLXGeneric.Col E))
    (rs : list (ColoredDLXGeneric.Row E))
    (chosen : list (ColoredDLXGeneric.Row E))
    : Prop :=
    (forall r,
        In r chosen ->
        In r (ColoredDLXGeneric.rows E p)) /\

    (forall r,
        In r rs ->
        In r (ColoredDLXGeneric.rows E p)) /\

    (forall c,
        In c ps ->
        In c (ColoredDLXGeneric.primary E p)) /\

    primary_progress p ps chosen /\

    rows_pairwise_compatible chosen /\

    (forall r,
        In r rs ->
          primary_progress p
            (ColoredDLXGeneric.remove_primary_cols_covered_by E r ps)
            (r :: chosen) /\
          rows_pairwise_compatible (r :: chosen)).

  Lemma count_col_in_solution_rev :
    forall
      (E : ColoredDLXGeneric.EqType)
      (c : ColoredDLXGeneric.Col E)
      (xs : list (ColoredDLXGeneric.Row E)),
      count_col_in_solution c (rev xs) =
      count_col_in_solution c xs.
  Proof.
    intros E c xs.
    induction xs as [| x xs IH].
    - simpl. reflexivity.
    - simpl.
      rewrite count_col_in_solution_app.
      simpl.
      rewrite IH.
      destruct (ColoredDLXGeneric.row_has_col E c x); lia.
  Qed.

  Lemma primary_exactly_once_rev :
    forall
      (E : ColoredDLXGeneric.EqType)
      (p : ColoredDLXGeneric.Problem E)
      (chosen : list (ColoredDLXGeneric.Row E)),
      primary_exactly_once p chosen ->
      primary_exactly_once p (rev chosen).
  Proof.
    intros E p chosen H.
    unfold primary_exactly_once in *.
    intros c Hc.
    rewrite count_col_in_solution_rev.
    apply H.
    exact Hc.
  Qed.

  Lemma secondary_at_most_once_rev :
    forall
      (E : ColoredDLXGeneric.EqType)
      (p : ColoredDLXGeneric.Problem E)
      (chosen : list (ColoredDLXGeneric.Row E)),
      secondary_at_most_once p chosen ->
      secondary_at_most_once p (rev chosen).
  Proof.
    intros E p chosen H.
    unfold secondary_at_most_once in *.
    intros c Hc.
    rewrite count_col_in_solution_rev.
    apply H.
    exact Hc.
  Qed.

  Lemma search_state_valid_done :
    forall E (p : ColoredDLXGeneric.Problem E) rs chosen,
      search_state_valid p [] rs chosen ->
      valid_solution p chosen.
  Proof.
    intros E p rs chosen Hstate.
    unfold search_state_valid in Hstate.
    unfold valid_solution.
    unfold rows_from_problem.

    destruct Hstate as
      [Hchosen [Hrs [Hps [Hprimary [Hpairwise Hsafe]]]]].

    repeat split.

    - exact Hchosen.

    - eapply primary_progress_done.
      exact Hprimary.

    - exact Hpairwise.
  Qed.

  Lemma row_compatible_with_all_app_intro :
    forall E
          (r : ColoredDLXGeneric.Row E)
          xs ys,
      row_compatible_with_all r xs ->
      row_compatible_with_all r ys ->
      row_compatible_with_all r (xs ++ ys).
  Proof.
    intros E r xs.
    induction xs as [| x xs IH]; intros ys Hxs Hys.
    - simpl. exact Hys.
    - simpl in *.
      destruct Hxs as [Hx Hrest].
      split.
      + exact Hx.
      + apply IH; assumption.
  Qed.

  Lemma row_compatible_with_all_rev :
    forall E
          (r : ColoredDLXGeneric.Row E)
          xs,
      row_compatible_with_all r xs ->
      row_compatible_with_all r (rev xs).
  Proof.
    intros E r xs.
    induction xs as [| x xs IH]; intros H.
    - simpl. exact I.
    - simpl in H.
      destruct H as [Hx Hrest].
      simpl.
      apply row_compatible_with_all_app_intro.
      + apply IH. exact Hrest.
      + simpl. split.
        * exact Hx.
        * exact I.
  Qed.

  Lemma row_compatible_with_all_sym_single :
    forall E
          (r x : ColoredDLXGeneric.Row E),
      rows_nonconflicting r x ->
      rows_nonconflicting x r.
  Proof.
    intros E r x H.
    unfold rows_nonconflicting in *.
    destruct H as [Hrx Hxr].
    split; assumption.
  Qed.

  Lemma pairwise_survives_nonconflicting_choice :
    forall E r r0 chosen,
      rows_pairwise_compatible (r :: chosen) ->
      rows_pairwise_compatible (r0 :: chosen) ->
      ColoredDLXGeneric.conflicts_with E r r0 = false ->
      rows_pairwise_compatible (r0 :: r :: chosen).
  Proof.
    intros E r r0 chosen Hpair_r Hpair_r0 Hno.
    simpl in *.

    destruct Hpair_r as [Hr_all Hchosen_pair].
    destruct Hpair_r0 as [Hr0_all _].

    repeat split.
    - exact Hno.
    - exact Hr0_all.
    - exact Hr_all.
    - exact Hchosen_pair.
  Qed.

  Lemma remove_primary_cols_covered_by_removed :
    forall E r ps c,
      In c ps ->
      ~ In c (ColoredDLXGeneric.remove_primary_cols_covered_by E r ps) ->
      ColoredDLXGeneric.row_has_col E c r = true.
  Proof.
    intros E r ps c Hin Hnot.
    destruct (ColoredDLXGeneric.row_has_col E c r) eqn:Hcover.
    - reflexivity.
    - exfalso.
      apply Hnot.
      eapply remove_primary_cols_covered_by_keep.
      + exact Hin.
      + exact Hcover.
  Qed.

  Lemma conflicts_false_no_shared_primary_col :
    forall E (p : ColoredDLXGeneric.Problem E) r r0 c,
      primary_conflict_sound p ->
      In r (ColoredDLXGeneric.rows E p) ->
      In r0 (ColoredDLXGeneric.rows E p) ->
      r <> r0 ->
      In c (ColoredDLXGeneric.primary E p) ->
      ColoredDLXGeneric.conflicts_with E r r0 = false ->
      ColoredDLXGeneric.row_has_col E c r = true ->
      ColoredDLXGeneric.row_has_col E c r0 = false.
  Proof.
    intros E p r r0 c Hsound Hr Hr0 Hneq Hc Hconf HrHas.

    destruct (ColoredDLXGeneric.row_has_col E c r0) eqn:Hr0Has.
    - pose proof
        (Hsound r r0 c Hr Hr0 Hc Hneq HrHas Hr0Has)
        as HconfTrue.
      rewrite Hconf in HconfTrue.
      discriminate.

    - reflexivity.
  Qed.

  Lemma count_col_in_solution_cons :
    forall
      (E : ColoredDLXGeneric.EqType)
      (c : ColoredDLXGeneric.Col E)
      (r : ColoredDLXGeneric.Row E)
      (sol : list (ColoredDLXGeneric.Row E)),
      count_col_in_solution c (r :: sol) =
      count_col_in_row c r + count_col_in_solution c sol.
  Proof.
    intros E c r sol.
    unfold count_col_in_solution.
    simpl.
    reflexivity.
  Qed.

  Lemma count_col_in_solution_cons_true :
    forall
      (E : ColoredDLXGeneric.EqType)
      (c : ColoredDLXGeneric.Col E)
      (r : ColoredDLXGeneric.Row E)
      (sol : list (ColoredDLXGeneric.Row E)),
      ColoredDLXGeneric.row_has_col E c r = true ->
      count_col_in_solution c (r :: sol) =
      S (count_col_in_solution c sol).
  Proof.
    intros E c r sol H.
    rewrite count_col_in_solution_cons.
    unfold count_col_in_row.
    rewrite H.
    reflexivity.
  Qed.

  Lemma count_col_in_solution_cons_false :
    forall
      (E : ColoredDLXGeneric.EqType)
      (c : ColoredDLXGeneric.Col E)
      (r : ColoredDLXGeneric.Row E)
      (sol : list (ColoredDLXGeneric.Row E)),
      ColoredDLXGeneric.row_has_col E c r = false ->
      count_col_in_solution c (r :: sol) =
      count_col_in_solution c sol.
  Proof.
    intros E c r sol H.
    rewrite count_col_in_solution_cons.
    unfold count_col_in_row.
    rewrite H.
    reflexivity.
  Qed.

  Lemma primary_progress_preserved_for_surviving_row :
    forall
      (E : ColoredDLXGeneric.EqType)
      (p : ColoredDLXGeneric.Problem E)
      ps chosen r r0,
      (forall c,
        In c (ColoredDLXGeneric.primary E p) ->
        ColoredDLXGeneric.conflicts_with E r r0 = false ->
        ColoredDLXGeneric.row_has_col E c r = true ->
        ColoredDLXGeneric.row_has_col E c r0 = false) ->
      primary_progress p ps chosen ->
      primary_progress p
        (ColoredDLXGeneric.remove_primary_cols_covered_by E r ps)
        (r :: chosen) ->
      primary_progress p
        (ColoredDLXGeneric.remove_primary_cols_covered_by E r0 ps)
        (r0 :: chosen) ->
      ColoredDLXGeneric.conflicts_with E r r0 = false ->
      primary_progress p
        (ColoredDLXGeneric.remove_primary_cols_covered_by E r0
          (ColoredDLXGeneric.remove_primary_cols_covered_by E r ps))
        (r0 :: r :: chosen).
  Proof.
    intros E p ps chosen r r0 Hprimary_no_double
          Hprogress Hprogress_r Hprogress_r0 Hno_conflict.

    unfold primary_progress in *.
    intros col Hcol.

    specialize (Hprogress col Hcol).
    specialize (Hprogress_r col Hcol).
    specialize (Hprogress_r0 col Hcol).

    destruct Hprogress_r as
      [[Hin_after_r Hcount_after_r_zero]
      | [Hnot_after_r Hcount_after_r_one]].

    - (* col is still pending after choosing r *)
      destruct (ColoredDLXGeneric.row_has_col E col r0) eqn:Hr0_has_col.

      + (* r0 covers col, so col becomes removed and count becomes 1 *)
        right.
        split.
        * intro Hin_final.
          apply remove_primary_cols_covered_by_sound in Hin_final.
          destruct Hin_final as [_ Hr0_not_has_col].
          rewrite Hr0_has_col in Hr0_not_has_col.
          discriminate.

        * 
          rewrite count_col_in_solution_cons_true.
          rewrite Hcount_after_r_zero.
          -- reflexivity.
          -- exact Hr0_has_col.

      + (* r0 does not cover col, so col remains pending and count stays 0 *)
        left.
        split.
        * eapply remove_primary_cols_covered_by_keep.
          -- exact Hin_after_r.
          -- exact Hr0_has_col.

        * simpl.
          unfold count_col_in_row.
          rewrite Hr0_has_col.
          exact Hcount_after_r_zero.

    - (* col is already not pending after choosing r *)
      right.
      split.

      + (* if it survived final removal, it would have survived after r *)
        intro Hin_final.
        apply remove_primary_cols_covered_by_sound in Hin_final.
        destruct Hin_final as [Hin_after_r_again _].
        contradiction.

      + (* adding r0 must not increase the count *)
        assert (Hr0_not_has_col :
          ColoredDLXGeneric.row_has_col E col r0 = false).
        {
          destruct Hprogress as
            [[Hin_ps Hcount_chosen_zero]
            | [Hnotin_ps Hcount_chosen_one]].

          - (* col was pending before, but not after r; therefore r covered it.
              Since r and r0 do not conflict on primary columns, r0 cannot cover it. *)
            assert (Hr_has_col :
              ColoredDLXGeneric.row_has_col E col r = true).
            {
              eapply remove_primary_cols_covered_by_removed.
              + exact Hin_ps.
              + exact Hnot_after_r.
            }

            eapply Hprimary_no_double.
            + exact Hcol.
            + exact Hno_conflict.
            + exact Hr_has_col.

          - (* col was already covered by old chosen.
              Since r0 was safe from the old state, r0 cannot cover it again. *)
            destruct Hprogress_r0 as
              [[Hin_after_r0 Hcount_r0_zero]
              | [Hnot_after_r0 Hcount_r0_one]].

            + apply remove_primary_cols_covered_by_sound in Hin_after_r0.
              destruct Hin_after_r0 as [Hin_ps_again _].
              contradiction.

            + destruct (ColoredDLXGeneric.row_has_col E col r0) eqn:Hr0_has_col.
              * simpl in Hcount_r0_one.
                unfold count_col_in_row in Hcount_r0_one.
                rewrite Hr0_has_col in Hcount_r0_one.
                rewrite Hcount_chosen_one in Hcount_r0_one.
                lia.
              * reflexivity.
        }

        simpl.
        unfold count_col_in_row.
        rewrite Hr0_not_has_col.
        exact Hcount_after_r_one.
  Qed.

  Lemma primary_conflict_sound_no_double :
    forall
      (E : ColoredDLXGeneric.EqType)
      (p : ColoredDLXGeneric.Problem E)
      (r r0 : ColoredDLXGeneric.Row E)
      (c : ColoredDLXGeneric.Col E),
      primary_conflict_sound p ->
      In r (ColoredDLXGeneric.rows E p) ->
      In r0 (ColoredDLXGeneric.rows E p) ->
      In c (ColoredDLXGeneric.primary E p) ->
      r <> r0 ->
      ColoredDLXGeneric.conflicts_with E r r0 = false ->
      ColoredDLXGeneric.row_has_col E c r = true ->
      ColoredDLXGeneric.row_has_col E c r0 = false.
  Proof.
    intros E p r r0 c Hsound Hr Hr0 Hc Hneq Hconf HrHas.

    destruct (ColoredDLXGeneric.row_has_col E c r0) eqn:Hr0Has.
    - pose proof
        (Hsound r r0 c Hr Hr0 Hc Hneq HrHas Hr0Has)
        as HconfTrue.
      rewrite Hconf in HconfTrue.
      discriminate.
    - reflexivity.
  Qed.

  Class EqTypeLaws (E : ColoredDLXGeneric.EqType) : Prop := {eqb_true_iff : forall x y : ColoredDLXGeneric.Col E, ColoredDLXGeneric.eqb E x y = true <-> x = y }.
  Definition StringEq : ColoredDLXGeneric.EqType :=
  {|
    ColoredDLXGeneric.carrier := string;
    ColoredDLXGeneric.eqb := String.eqb
  |}.
  #[global] Instance StringEq_laws : EqTypeLaws StringEq := {eqb_true_iff := String.eqb_eq}.

  Lemma option_col_eqb_true_iff :
    forall E `{EqTypeLaws E}
          (a b : option (ColoredDLXGeneric.Col E)),
      ColoredDLXGeneric.option_col_eqb E a b = true <-> a = b.
  Proof.
    intros E HE a b.
    destruct a as [a |], b as [b |]; simpl.
    - rewrite eqb_true_iff.
      split.
      + intro H. subst. reflexivity.
      + intro H. inversion H. subst. reflexivity.
    - split; intro H; discriminate.
    - split; intro H; discriminate.
    - split; intro H; reflexivity.
  Qed.

  Lemma item_eqb_true_iff :
    forall E `{EqTypeLaws E}
          (a b : ColoredDLXGeneric.Item E),
      ColoredDLXGeneric.item_eqb E a b = true <-> a = b.
  Proof.
    intros E HE a b.
    destruct a as [acol acolor].
    destruct b as [bcol bcolor].

    unfold ColoredDLXGeneric.item_eqb.
    simpl.

    split.

    - intro H.
      apply Bool.andb_true_iff in H.
      destruct H as [Hcol Hcolor].

      apply eqb_true_iff in Hcol.
      apply option_col_eqb_true_iff in Hcolor.
      subst.
      * reflexivity.
      * exact HE.

    - intro H.
      inversion H.
      subst.

      apply Bool.andb_true_iff.
      split.
      + apply eqb_true_iff.
        reflexivity.
      + apply option_col_eqb_true_iff.
        * exact HE.
        * reflexivity.
  Qed.

  Lemma row_eqb_true_iff :
    forall E `{EqTypeLaws E}
          (r1 r2 : ColoredDLXGeneric.Row E),
      ColoredDLXGeneric.row_eqb E r1 r2 = true <-> r1 = r2.
  Proof.
    intros E HE r1.
    induction r1 as [| x xs IH]; intros r2.

    - destruct r2 as [| y ys].
      + simpl.
        split; intro H.
        * reflexivity.
        * reflexivity.
      + simpl.
        split; intro H.
        * discriminate.
        * inversion H.

    - destruct r2 as [| y ys].
      + simpl.
        split; intro H.
        * discriminate.
        * inversion H.

      + simpl.
        split.

        * intro H.
          apply Bool.andb_true_iff in H.
          destruct H as [Hxy Hxs].

          apply item_eqb_true_iff in Hxy.
          -- apply IH in Hxs.
              subst.
              reflexivity.

          -- exact HE.
        *
          intro H.
          inversion H.
          subst.

          apply Bool.andb_true_iff.
          split.

          -- apply item_eqb_true_iff.
             exact HE. reflexivity.

          -- apply IH. reflexivity.
  Qed.

  Lemma row_eqb_false_neq :
    forall E `{EqTypeLaws E}
          (r1 r2 : ColoredDLXGeneric.Row E),
      ColoredDLXGeneric.row_eqb E r1 r2 = false ->
      r1 <> r2.
  Proof.
    intros E HE r1 r2 Hfalse Heq.
    subst r2.

    assert (Htrue : ColoredDLXGeneric.row_eqb E r1 r1 = true).
    {
      apply row_eqb_true_iff.
      exact HE.
      reflexivity.
    }

    rewrite Htrue in Hfalse.
    discriminate.
  Qed.

  Lemma search_state_valid_step :
    forall E,
      EqTypeLaws E ->
      forall
        (p : ColoredDLXGeneric.Problem E)
        ps rs chosen r c,
        primary_conflict_sound p ->
        search_state_valid p ps rs chosen ->
        In r rs ->
        ColoredDLXGeneric.row_has_col E c r = true ->
        search_state_valid
          p
          (ColoredDLXGeneric.remove_primary_cols_covered_by E r ps)
          (ColoredDLXGeneric.remove_conflicting_rows E r rs)
          (r :: chosen).
  Proof.
    intros E HE p ps rs chosen r c
          Hprimary_sound Hstate HrInRs HrHasCol.

    unfold search_state_valid in *.

    destruct Hstate as
      [Hchosen [Hrs [Hps [Hprogress [Hpairwise Hsafe]]]]].

    pose proof (Hsafe r HrInRs) as [Hprogress_r Hpairwise_r].

    repeat split.

    - intros x Hx.
      simpl in Hx.
      destruct Hx as [Hx | Hx].
      + subst x.
        apply Hrs.
        exact HrInRs.
      + apply Hchosen.
        exact Hx.

    - intros x Hx.
      apply remove_conflicting_rows_sound in Hx.
      destruct Hx as [HxInRs [_ _]].
      apply Hrs.
      exact HxInRs.

    - intros x Hx.
      apply remove_primary_cols_covered_by_sound in Hx.
      destruct Hx as [HxInPs _].
      apply Hps.
      exact HxInPs.

    - exact Hprogress_r.

    - destruct Hpairwise_r as [Hr_compat Hchosen_pair].
      exact Hr_compat.

    - exact Hpairwise.

    - 
      pose proof H as Hsurvives.
      apply remove_conflicting_rows_sound in Hsurvives.
      destruct Hsurvives as [Hr0InRs [HrowNeqBool HconflictFalse]].

      pose proof (Hsafe r0 Hr0InRs) as [Hprogress_r0 Hpairwise_r0].

      eapply primary_progress_preserved_for_surviving_row.

      + intros col Hcol Hconf HrHas.

        assert (Hneq : r <> r0).
        {
          eapply row_eqb_false_neq.
          + exact HE.
          + exact HrowNeqBool.
        }

        eapply primary_conflict_sound_no_double.
        -- exact Hprimary_sound.
        -- apply Hrs. exact HrInRs.
        -- apply Hrs. exact Hr0InRs.
        -- exact Hcol.
        -- exact Hneq.
        -- exact Hconf.
        -- exact HrHas.

      + exact Hprogress.
      + exact Hprogress_r.
      + exact Hprogress_r0.
      + exact HconflictFalse.
    -
      pose proof H as Hsurvives.
      apply remove_conflicting_rows_sound in Hsurvives.
      destruct Hsurvives as [_ [_ HconflictFalse]].
      exact HconflictFalse.
    -
      pose proof H as Hsurvives.
      apply remove_conflicting_rows_sound in Hsurvives.
      destruct Hsurvives as [Hr0InRs [_ _]].

      pose proof (Hsafe r0 Hr0InRs) as [_ Hpairwise_r0].

      destruct Hpairwise_r0 as [Hr0_compat Hchosen_pair].
      exact Hr0_compat.
    -
      pose proof Hpairwise_r as Hpairwise_r_copy.
      destruct Hpairwise_r_copy as [Hr_compat Hchosen_pair].
      exact Hr_compat.
    - exact Hpairwise.
  Qed.

  Lemma search_sound_acc :
    forall
      (E : ColoredDLXGeneric.EqType)
      (fuel : nat)
      (p : ColoredDLXGeneric.Problem E)
      (ps : list (ColoredDLXGeneric.Col E))
      (rs chosen sol : list (ColoredDLXGeneric.Row E)),
        EqTypeLaws E ->
        primary_conflict_sound p ->
        search_state_valid p ps rs chosen ->
        In sol (@ColoredDLXGeneric.search_fuel E fuel ps rs chosen) ->
        valid_solution p sol.
  Proof.
    intros E fuel.
    induction fuel as [| fuel IH].

    - intros p ps rs chosen sol HE Hprimary_sound Hstate Hin.
      simpl in Hin.
      contradiction.

    - intros p ps rs chosen sol HE Hprimary_sound Hstate Hin.
      simpl in Hin.
      destruct ps as [| pcol ps'].

      + simpl in Hin.
        destruct Hin as [Hsol | Hbad].
        * subst sol.
          eapply search_state_valid_done.
          exact Hstate.
        * contradiction.

      + destruct (ColoredDLXGeneric.best_column E (pcol :: ps') rs)
          as [best |] eqn:Hbest.

        * apply in_flat_map in Hin.
          destruct Hin as [r [HrCand HrRec]].

          pose proof
            (candidate_from_best_column E best rs r HrCand)
            as [HrInRs HrHasCol].

          eapply IH.
          -- exact HE.
          -- exact Hprimary_sound.
          -- eapply search_state_valid_step.
            ++ exact HE.
            ++ exact Hprimary_sound.
            ++ exact Hstate.
            ++ exact HrInRs.
            ++ exact HrHasCol.
          -- exact HrRec.

        * contradiction.
  Qed.

  Lemma initial_search_state_valid :
    forall
      (E : ColoredDLXGeneric.EqType)
      (p : ColoredDLXGeneric.Problem E),
      search_state_valid
        p
        (ColoredDLXGeneric.primary E p)
        (ColoredDLXGeneric.rows E p)
        [].
  Proof.
    intros E p.
    unfold search_state_valid.
    repeat split.

    - (* chosen rows came from original rows *)
      intros r H.
      contradiction.

    - (* remaining rows came from original rows *)
      intros r H.
      exact H.

    - (* remaining primary columns came from original primary columns *)
      intros c H.
      exact H.

    - (* primary_progress p (primary p) [] *)
      unfold primary_progress.
      intros c Hc.
      left.
      split.
      + exact Hc.
      + unfold count_col_in_solution.
        simpl.
        reflexivity.

    - (* rows_pairwise_compatible [] *)
      simpl.
      unfold primary_progress.
      intros c Hc.

      destruct (ColoredDLXGeneric.row_has_col E c r) eqn:HrHas.
      +
        right.
        split.
        intro HinRemaining.
        apply remove_primary_cols_covered_by_sound in HinRemaining.
        destruct HinRemaining as [_ HnotHas].
        rewrite HrHas in HnotHas.
        discriminate.
        rewrite count_col_in_solution_cons_true.
        * reflexivity.
        * exact HrHas.
        +
          left.
          split.
          eapply remove_primary_cols_covered_by_keep.
            * exact Hc.
            * exact HrHas.
            * rewrite count_col_in_solution_cons_false.
              reflexivity.
              exact HrHas.
  Qed.

  Lemma search_sound :
    forall E fuel p sol,
      EqTypeLaws E ->
      primary_conflict_sound p ->
      In sol
        (@ColoredDLXGeneric.search_fuel
          E
          fuel
          (ColoredDLXGeneric.primary E p)
          (ColoredDLXGeneric.rows E p)
          [])
      ->
      valid_solution p sol.
  Proof.
    intros E fuel p sol HE Hprimary_sound Hin.
    eapply search_sound_acc.
    - exact HE.
    - exact Hprimary_sound.
    - apply initial_search_state_valid.
    - exact Hin.
  Qed.

  Theorem solve_sound :
    forall
      (E : ColoredDLXGeneric.EqType)
      (fuel : nat)
      (p : ColoredDLXGeneric.Problem E)
      (sol : list (ColoredDLXGeneric.Row E)),
      EqTypeLaws E ->
      primary_conflict_sound p ->
      In sol (@ColoredDLXGeneric.solve E fuel p) ->
      valid_solution p sol.
  Proof.
    intros E fuel p sol HE Hprimary_sound Hin.
    unfold ColoredDLXGeneric.solve in Hin.
    eapply search_sound.
    - exact HE.
    - exact Hprimary_sound.
    - exact Hin.
  Qed.
End ColoredDLXGenericProofs.

Module GeneratedWarehouseLemmas.

  Import GenericColoredProblem.
  Import GeneratedWarehouse.
  Import ColoredDLXGenericProofs.

  Lemma nth_option_In :
    forall (A : Type) (xs : list A) n x,
      nth_option xs n = Some x ->
      In x xs.
  Proof.
    intros A xs n x H.
    unfold nth_option in H.
    eapply nth_error_In.
    exact H.
  Qed.

  Lemma choose_color_some_in :
    forall colors idx color,
      choose_color colors idx = Some color ->
      In color colors.
  Proof.
    intros colors idx color H.
    unfold choose_color in H.

    destruct colors as [| first rest].
    - simpl in H.
      discriminate.

    - simpl in H.
      eapply nth_option_In.
      exact H.
  Qed.

  Lemma source_items_crow_color_valid :
    forall src items product_color source_color it color,
      In it (source_items_crow src items product_color source_color) ->
      ColoredDLXGeneric.item_color StringEq it = Some color ->
      source_color = Some color.
  Proof.
    intros src items product_color source_color it color Hit Hcolor.
    unfold source_items_crow in Hit.
    apply in_app_or in Hit.
    destruct Hit as [HitPrimary | HitSource].

    - apply in_map_iff in HitPrimary.
      destruct HitPrimary as [item [HitEq HitemIn]].
      subst it.
      unfold primary_citem in Hcolor.
      simpl in Hcolor.
      discriminate.

    - simpl in HitSource.
      destruct HitSource as [HitEq | Hbad].
      + subst it.
        unfold secondary_citem in Hcolor.
        simpl in Hcolor.
        exact Hcolor.
      + contradiction.
  Qed.

  Lemma generated_product_colors_valid :
    forall n_items n_sources n_colors n_reqs k row it color,
      In row
        (ColoredDLXGeneric.rows StringEq (guaranteed_k_colored_problem n_items n_sources n_colors n_reqs k)) ->
          In it row ->
          ColoredDLXGeneric.item_color StringEq it = Some color ->
          In color (generated_names "color" n_colors) \/
          In color (generated_names "req" n_reqs).
  Proof.
    intros n_items n_sources n_colors n_reqs k row it color Hrow Hit Hcolor.

    unfold guaranteed_k_colored_problem in Hrow.
    simpl in Hrow.

    (* Usually rows are produced by map/flat_map.
      So repeatedly use in_map_iff / in_flat_map. *)

    repeat
      match goal with
      | H : In _ (flat_map _ _) |- _ =>
          apply in_flat_map in H;
          destruct H as [? [? ?]]
      | H : In _ (map _ _) |- _ =>
          apply in_map_iff in H;
          destruct H as [? [? ?]];
          subst
      end.

    (* Then unfold the row constructor. *)
    unfold source_items_crow in Hit.
    simpl in Hit.

    (* Now destruct membership in the row. *)
    repeat
      match goal with
      | H : In _ (_ :: _) |- _ =>
          simpl in H;
          destruct H as [H | H];
          [subst |]
      end.

    (* Each constructor case should reduce item_color. *)
    simpl in Hcolor;
    inversion Hcolor;
    subst.

    (* Then prove color came from generated_names. *)
    unfold guaranteed_k_colored_rows in Hrow.
    repeat
      match goal with
      | H : In _ (flat_map _ _) |- _ =>
          apply in_flat_map in H;
          destruct H as [? [? ?]]
      | H : In _ (map _ _) |- _ =>
          apply in_map_iff in H;
          destruct H as [? [? ?]];
          subst
      end.

   unfold guaranteed_rows_for_witness_colored in H1.
   repeat
    match goal with
    | H : In _ (flat_map _ _) |- _ =>
        apply in_flat_map in H;
        destruct H as [? [? ?]]
    | H : In _ (map _ _) |- _ =>
        apply in_map_iff in H;
        destruct H as [? [? ?]];
        subst
    end.

    destruct x0 as [si src].
    simpl in Hit.
      pose proof
        (source_items_crow_color_valid
          src
          (assigned_items_for_source_shifted
              (generated_names "item" n_items)
              (Datatypes.length (generated_names "src" n_sources))
              x
              si)
          (choose_color (generated_names "color" n_colors) (x + si))
          (choose_color (generated_names "req" n_reqs) si)
          it
          color
          Hit
          Hcolor)
        as Hsource_color.

      right.
      eapply choose_color_some_in.
      exact Hsource_color.
  Qed.

  #[global] Instance StringEq_laws :
    ColoredDLXGenericProofs.EqTypeLaws StringEq.
  Proof.
    constructor.
    intros x y.
    apply String.eqb_eq.
  Qed.

  Lemma item_has_col_same_witness :
    forall E,
      ColoredDLXGenericProofs.EqTypeLaws E ->
      forall
        (c : ColoredDLXGeneric.Col E)
        (it : ColoredDLXGeneric.Item E)
        (r0 : ColoredDLXGeneric.Row E),
        ColoredDLXGeneric.item_has_col E c it = true ->
        ColoredDLXGeneric.row_has_col E c r0 = true ->
        ColoredDLXGeneric.row_has_col E
          (ColoredDLXGeneric.item_col E it)
          r0 = true.
  Proof.
    intros E HE c it r0 HitHasC Hr0HasC.

    unfold ColoredDLXGeneric.row_has_col in *.

    apply existsb_exists in Hr0HasC.
    destruct Hr0HasC as [it0 [Hit0InR0 Hit0HasC]].

    apply existsb_exists.
    exists it0.
    split.
    - exact Hit0InR0.

    - unfold ColoredDLXGeneric.item_has_col in *.

      apply eqb_true_iff.

      apply eqb_true_iff in HitHasC.
      apply eqb_true_iff in Hit0HasC.

      subst c.
      exact Hit0HasC.
  Qed.

  (* #[global] Instance Generic_StringEq_laws :
    ColoredDLXGenericProofs.EqTypeLaws GenericColoredProblem.StringEq.
  Proof.
    constructor.
    intros x y.
    apply String.eqb_eq.
  Qed. *)

  Definition primary_items_uncolored
    {E : ColoredDLXGeneric.EqType}
    (p : ColoredDLXGeneric.Problem E)
    : Prop :=
    forall row it c,
      In row (ColoredDLXGeneric.rows E p) ->
      In it row ->
      In c (ColoredDLXGeneric.primary E p) ->
      ColoredDLXGeneric.item_has_col E c it = true ->
      ColoredDLXGeneric.item_color E it = None.

  Lemma primary_items_uncolored_implies_primary_conflict_sound :
    forall E,
      ColoredDLXGenericProofs.EqTypeLaws E ->
      forall (p : ColoredDLXGeneric.Problem E),
        primary_items_uncolored p ->
        primary_conflict_sound p.
  Proof.
    intros E HE p Huncolored.
    unfold primary_conflict_sound.
    intros r r0 c Hr Hr0 Hc Hneq HrHas Hr0Has.

    unfold ColoredDLXGeneric.row_has_col in HrHas.
    apply existsb_exists in HrHas.
    destruct HrHas as [it [HitInR HitHasC]].

    unfold ColoredDLXGeneric.conflicts_with.
    apply existsb_exists.
    exists it.
    split.
    - exact HitInR.

    - assert
        (Hr0HasItCol :
          ColoredDLXGeneric.row_has_col E
            (ColoredDLXGeneric.item_col E it)
            r0 = true).
      {
        eapply item_has_col_same_witness.
        - exact HE.
        - exact HitHasC.
        - exact Hr0Has.
      }

      rewrite Hr0HasItCol.

      assert
        (HitColorNone :
          ColoredDLXGeneric.item_color E it = None).
      {
        eapply Huncolored.
        - exact Hr.
        - exact HitInR.
        - exact Hc.
        - exact HitHasC.
      }

      rewrite HitColorNone.
      reflexivity.
  Qed.

  Lemma source_items_crow_primary_global_uncolored :
    forall src items product_color source_color it c,
      In it (source_items_crow src items product_color source_color) ->
      src <> c ->
      ColoredDLXGeneric.item_has_col StringEq c it = true ->
      ColoredDLXGeneric.item_color StringEq it = None.
  Proof.
    intros src items product_color source_color it c Hit Hsrc_ne_c HitHasC.
    unfold source_items_crow in Hit.
    apply in_app_or in Hit.
    destruct Hit as [HitPrimary | HitSource].

    - apply in_map_iff in HitPrimary.
      destruct HitPrimary as [item [HitEq HitemIn]].
      subst it.
      unfold primary_citem.
      simpl.
      reflexivity.

    - simpl in HitSource.
      destruct HitSource as [HitEq | Hbad].
      + subst it.
        unfold secondary_citem in HitHasC.
        simpl in HitHasC.
        unfold ColoredDLXGeneric.item_has_col in HitHasC.
        apply String.eqb_eq in HitHasC.
        subst.
        contradiction.
      + contradiction.
  Qed.

  Lemma label_item_src_neq :
    forall i j,
      label "item" i <> label "src" j.
  Proof.
    intros i j H.
    unfold label in H.
    discriminate H.
  Qed.

  Lemma generated_item_src_disjoint :
    forall n_items n_sources x,
      In x (generated_names "item" n_items) ->
      In x (generated_names "src" n_sources) ->
      False.
  Proof.
    intros n_items n_sources x Hitem Hsrc.
    unfold generated_names in *.

    apply in_map_iff in Hitem.
    destruct Hitem as [i [Hx_item Hi]].

    apply in_map_iff in Hsrc.
    destruct Hsrc as [j [Hx_src Hj]].

    subst x.

    eapply label_item_src_neq.
    symmetry.
    exact Hx_src.
  Qed.

  Lemma generated_src_not_item :
    forall n_items n_sources src c,
      In src (generated_names "src" n_sources) ->
      In c (generated_names "item" n_items) ->
      src <> c.
  Proof.
    intros n_items n_sources src c Hsrc Hc Heq.
    subst src.
    eapply generated_item_src_disjoint.
    - exact Hc.
    - exact Hsrc.
  Qed.

  Lemma indexed_in_snd :
    forall A (xs : list A) i x,
      In (i, x) (indexed xs) ->
      In x xs.
  Proof.
    intros A xs i x H.
    unfold indexed in H.
    eapply in_combine_r.
    exact H.
  Qed.

  Lemma guaranteed_k_colored_rows_primary_items_uncolored :
    forall n_items n_sources n_colors n_reqs k row it c,
      In row
        (guaranteed_k_colored_rows
          (generated_names "item" n_items)
          (generated_names "src" n_sources)
          (generated_names "color" n_colors)
          (generated_names "req" n_reqs)
          k) ->
      In it row ->
      In c (generated_names "item" n_items) ->
      ColoredDLXGeneric.item_has_col StringEq c it = true ->
      ColoredDLXGeneric.item_color StringEq it = None.
  Proof.
    intros n_items n_sources n_colors n_reqs k row it c
          Hrow Hit Hc HitHasC.

    unfold guaranteed_k_colored_rows in Hrow.

    apply in_flat_map in Hrow.
    destruct Hrow as [witness_id [HwitnessIn HrowInWitness]].

    unfold guaranteed_rows_for_witness_colored in HrowInWitness.

    apply in_map_iff in HrowInWitness.
    destruct HrowInWitness as [[si src] [HrowEq HsrcIndexed]].
    subst row.
    simpl in Hit.

    eapply source_items_crow_primary_global_uncolored.

    - exact Hit.

    - eapply generated_src_not_item.
      + eapply indexed_in_snd.
        exact HsrcIndexed.
      + exact Hc.

    - exact HitHasC.
  Qed.

  Lemma guaranteed_k_colored_problem_primary_items_uncolored :
    forall n_items n_sources n_colors n_reqs k,
      primary_items_uncolored
        (guaranteed_k_colored_problem
          n_items n_sources n_colors n_reqs k).
  Proof.
    intros n_items n_sources n_colors n_reqs k.
    unfold primary_items_uncolored.
    intros row it c Hrow Hit Hc HitHasC.

    unfold guaranteed_k_colored_problem in *.
    simpl in *.

    (* Hrow is now membership in guaranteed_k_colored_rows ... *)
    eapply guaranteed_k_colored_rows_primary_items_uncolored.
    - exact Hrow.
    - exact Hit.
    - exact Hc.
    - exact HitHasC.
  Qed.

  Lemma guaranteed_k_colored_problem_primary_conflict_sound :
    forall n_items n_sources n_colors n_reqs k,
      primary_conflict_sound
        (guaranteed_k_colored_problem
          n_items n_sources n_colors n_reqs k).
  Proof.
    intros n_items n_sources n_colors n_reqs k.
    eapply primary_items_uncolored_implies_primary_conflict_sound.
    - apply StringEq_laws.
    - apply guaranteed_k_colored_problem_primary_items_uncolored.
  Qed.

  Theorem guaranteed_k_demo_sound :
    forall sol,
      In sol
        (@ColoredDLXGeneric.solve
          GenericColoredProblem.StringEq
          20
          (guaranteed_k_colored_problem 10 4 3 2 5)) ->
      valid_solution
        (guaranteed_k_colored_problem 10 4 3 2 5)
        sol.
  Proof.
    intros sol H.
    eapply solve_sound.
    - apply StringEq_laws.
    - eapply primary_items_uncolored_implies_primary_conflict_sound.
      + apply StringEq_laws.
      + apply guaranteed_k_colored_problem_primary_items_uncolored.
    - exact H.
  Qed.

End GeneratedWarehouseLemmas.


From Stdlib Require Import Extraction.
Extraction Language OCaml.
Set Extraction Output Directory ".".

Extraction "DancingLinks.ml" 
  DLX.solve 
  DLXGeneric.solve 
  ColoredDLXGeneric.solve 
  
  GeneralSudokuDLX.generalized_sudoku_problem 
  GeneralSudokuColoredDLX.generalized_sudoku_problem

  GeneratedWarehouse.guaranteed_k_colored_problem

  CombinatoricsDLX.tuple_problem
  CombinatoricsDLX.permutation_problem
  CombinatoricsDLX.combination_problem
  CombinatoricsDLX.partition_problem
  CombinatoricsDLX.partition_problem_k
  CombinatoricsDLX.set_partition_problem
  CombinatoricsDLX.set_partition_k_problem
  CombinatoricsDLX.multiset_partition_problem
  CombinatoricsDLX.multiset_partition_k_problem
  CombinatoricsDLX.nqueens_problem

  AssignmentDLX.problem_for_spec

  GeneratedAssignmentDLX.generated_assignment_problem
  GeneratedAssignmentDLX.generated_assignment_problem_guaranteed

  ApiDemos.api_demo_tuple_3_5
  ApiDemos.api_demo_permute_5_7
  ApiDemos.api_demo_combine_5_7
  ApiDemos.api_demo_int_part_11
  ApiDemos.api_demo_int_part_k_11_7
  ApiDemos.api_demo_set_part_5
  ApiDemos.api_demo_set_part_k_3_5
  ApiDemos.api_demo_mset_part_7
  ApiDemos.api_demo_mset_part_k_4_12
  ApiDemos.api_demo_nqueens_7

.