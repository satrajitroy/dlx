
type __ = Obj.t

type unit0 =
| Tt

type bool =
| True
| False

val negb : bool -> bool

type nat =
| O
| S of nat

type 'a option =
| Some of 'a
| None

type ('a, 'b) prod =
| Pair of 'a * 'b

val fst : ('a1, 'a2) prod -> 'a1

val snd : ('a1, 'a2) prod -> 'a2

type 'a list =
| Nil
| Cons of 'a * 'a list

val length : 'a1 list -> nat

val app : 'a1 list -> 'a1 list -> 'a1 list

val add : nat -> nat -> nat

val mul : nat -> nat -> nat

val sub : nat -> nat -> nat

val eqb : bool -> bool -> bool

module Nat :
 sig
  val sub : nat -> nat -> nat

  val eqb : nat -> nat -> bool

  val leb : nat -> nat -> bool

  val ltb : nat -> nat -> bool

  val max : nat -> nat -> nat

  val divmod : nat -> nat -> nat -> nat -> (nat, nat) prod

  val div : nat -> nat -> nat

  val modulo : nat -> nat -> nat
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : nat -> nat -> nat list

val nth_error : 'a1 list -> nat -> 'a1 option

val rev : 'a1 list -> 'a1 list

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val combine : 'a1 list -> 'a2 list -> ('a1, 'a2) prod list

type ascii =
| Ascii of bool * bool * bool * bool * bool * bool * bool * bool

val eqb0 : ascii -> ascii -> bool

type string =
| EmptyString
| String of ascii * string

val eqb1 : string -> string -> bool

val append : string -> string -> string

module DLX :
 sig
  type coq_Col = string

  type coq_Color = ascii option

  type coq_Item = { col : coq_Col; color : coq_Color }

  val col : coq_Item -> coq_Col

  val color : coq_Item -> coq_Color

  type coq_Row = coq_Item list

  type coq_Problem = { primary : coq_Col list; secondary : coq_Col list;
                       rows : coq_Row list }

  val primary : coq_Problem -> coq_Col list

  val rows : coq_Problem -> coq_Row list

  val item_matches_col : coq_Col -> coq_Item -> bool

  val row_has_col : coq_Col -> coq_Row -> bool

  val row_color_for : coq_Col -> coq_Row -> coq_Color

  val compatible_on_col : coq_Col -> coq_Row -> coq_Row -> bool

  val conflicts_with : coq_Row -> coq_Row -> bool

  val remove_conflicting_rows : coq_Row -> coq_Row list -> coq_Row list

  val remove_primary_cols_covered_by : coq_Row -> coq_Col list -> coq_Col list

  val column_len : coq_Col -> coq_Row list -> nat

  val best_column_aux :
    coq_Col list -> coq_Row list -> coq_Col option -> nat -> coq_Col option

  val best_column : coq_Col list -> coq_Row list -> coq_Col option

  val search_fuel :
    nat -> coq_Col list -> coq_Row list -> coq_Row list -> coq_Row list list

  val solve : nat -> coq_Problem -> coq_Row list list
 end

module DLXGeneric :
 sig
  type coq_EqType =
    __ -> __ -> bool
    (* singleton inductive, whose constructor was Build_EqType *)

  type carrier = __

  val eqb : coq_EqType -> carrier -> carrier -> bool

  type coq_Col = carrier

  type coq_Row = coq_Col list

  type coq_Problem = { primary : coq_Col list; secondary : coq_Col list;
                       rows : coq_Row list }

  val primary : coq_EqType -> coq_Problem -> coq_Col list

  val rows : coq_EqType -> coq_Problem -> coq_Row list

  val row_has_col : coq_EqType -> coq_Col -> coq_Row -> bool

  val remove_conflicting_rows :
    coq_EqType -> coq_Row -> coq_Row list -> coq_Row list

  val remove_primary_cols_covered_by :
    coq_EqType -> coq_Row -> coq_Col list -> coq_Col list

  val column_len : coq_EqType -> coq_Col -> coq_Row list -> nat

  val best_column_aux :
    coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option -> nat ->
    coq_Col option

  val best_column :
    coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option

  val search_fuel :
    coq_EqType -> nat -> coq_Col list -> coq_Row list -> coq_Row list ->
    coq_Row list list

  val solve : coq_EqType -> nat -> coq_Problem -> coq_Row list list
 end

module ColoredDLXGeneric :
 sig
  type coq_EqType =
    __ -> __ -> bool
    (* singleton inductive, whose constructor was Build_EqType *)

  type carrier = __

  val eqb : coq_EqType -> carrier -> carrier -> bool

  type coq_Col = carrier

  type coq_Item = { item_col : coq_Col; item_color : coq_Col option }

  val item_col : coq_EqType -> coq_Item -> coq_Col

  val item_color : coq_EqType -> coq_Item -> coq_Col option

  type coq_Row = coq_Item list

  val option_col_eqb : coq_EqType -> coq_Col option -> coq_Col option -> bool

  val item_eqb : coq_EqType -> coq_Item -> coq_Item -> bool

  val row_eqb : coq_EqType -> coq_Row -> coq_Row -> bool

  type coq_Problem = { primary : coq_Col list; secondary : coq_Col list;
                       rows : coq_Row list }

  val primary : coq_EqType -> coq_Problem -> coq_Col list

  val rows : coq_EqType -> coq_Problem -> coq_Row list

  val item_has_col : coq_EqType -> coq_Col -> coq_Item -> bool

  val row_has_col : coq_EqType -> coq_Col -> coq_Row -> bool

  val color_for_col : coq_EqType -> coq_Col -> coq_Row -> coq_Col option

  val colors_compatible :
    coq_EqType -> coq_Col option -> coq_Col option -> bool

  val conflict_on_col : coq_EqType -> coq_Col -> coq_Row -> coq_Row -> bool

  val conflicts_with : coq_EqType -> coq_Row -> coq_Row -> bool

  val remove_conflicting_rows :
    coq_EqType -> coq_Row -> coq_Row list -> coq_Row list

  val remove_primary_cols_covered_by :
    coq_EqType -> coq_Row -> coq_Col list -> coq_Col list

  val column_len : coq_EqType -> coq_Col -> coq_Row list -> nat

  val best_column_aux :
    coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option -> nat ->
    coq_Col option

  val best_column :
    coq_EqType -> coq_Col list -> coq_Row list -> coq_Col option

  val search_fuel :
    coq_EqType -> nat -> coq_Col list -> coq_Row list -> coq_Row list ->
    coq_Row list list

  val solve : coq_EqType -> nat -> coq_Problem -> coq_Row list list
 end

module GeneralSudokuDLX :
 sig
  type coq_GCol =
  | Cell of nat * nat
  | RowSym of nat * nat
  | ColSym of nat * nat
  | BoxSym of nat * nat * nat

  type coq_Row = coq_GCol list

  val rows_count : nat -> nat -> nat

  val cols_count : nat -> nat -> nat

  val box_size : nat -> nat -> nat

  val max3 : nat -> nat -> nat -> nat

  val alphabet_size : nat -> nat -> nat -> nat -> nat

  val row_indices : nat -> nat -> nat list

  val col_indices : nat -> nat -> nat list

  val symbols : nat -> nat -> nat -> nat -> nat list

  val box_row_of : nat -> nat -> nat

  val box_col_of : nat -> nat -> nat

  val candidate_row : nat -> nat -> nat -> nat -> nat -> nat -> nat -> coq_Row

  val all_cells : nat -> nat -> nat -> nat -> coq_GCol list

  val all_row_symbol_constraints : nat -> nat -> nat -> nat -> coq_GCol list

  val all_col_symbol_constraints : nat -> nat -> nat -> nat -> coq_GCol list

  val all_box_symbol_constraints : nat -> nat -> nat -> nat -> coq_GCol list

  val all_candidate_rows : nat -> nat -> nat -> nat -> coq_Row list

  val generalized_sudoku_problem :
    nat -> nat -> nat -> nat -> DLXGeneric.coq_Problem
 end

module GenericColoredProblem :
 sig
  type coq_CItem = ColoredDLXGeneric.coq_Item

  type coq_CRow = ColoredDLXGeneric.coq_Row

  val citem : string -> string option -> ColoredDLXGeneric.coq_Item

  val primary_citem : string -> coq_CItem

  val secondary_citem : string -> string option -> coq_CItem

  val source_items_crow :
    string -> string list -> string option -> string option -> coq_CRow

  val indexed : 'a1 list -> (nat, 'a1) prod list
 end

module GeneratedWarehouse :
 sig
  val ascii_of_digit : nat -> ascii

  val digits_rev_fuel : nat -> nat -> nat list

  val string_of_ascii_list : ascii list -> string

  val nat_to_string : nat -> string

  val label : string -> nat -> string

  val generated_names : string -> nat -> string list

  val nth_option : 'a1 list -> nat -> 'a1 option

  val choose_color : string list -> nat -> string option

  val assigned_items_for_source_shifted :
    string list -> nat -> nat -> nat -> string list

  val guaranteed_rows_for_witness_colored :
    string list -> string list -> string list -> string list -> nat ->
    GenericColoredProblem.coq_CRow list

  val guaranteed_k_colored_rows :
    string list -> string list -> string list -> string list -> nat ->
    GenericColoredProblem.coq_CRow list

  val guaranteed_k_colored_problem :
    nat -> nat -> nat -> nat -> nat -> ColoredDLXGeneric.coq_Problem
 end

module GeneralSudokuColoredDLX :
 sig
  type coq_GCol =
  | Cell of nat * nat
  | RowSym of nat * nat
  | ColSym of nat * nat
  | BoxSym of nat * nat * nat

  type coq_SItem = ColoredDLXGeneric.coq_Item

  type coq_SRow = ColoredDLXGeneric.coq_Row

  type coq_SProblem = ColoredDLXGeneric.coq_Problem

  val sitem : coq_GCol -> coq_SItem

  val rows_count : nat -> nat -> nat

  val cols_count : nat -> nat -> nat

  val box_size : nat -> nat -> nat

  val max3 : nat -> nat -> nat -> nat

  val alphabet_size : nat -> nat -> nat -> nat -> nat

  val row_indices : nat -> nat -> nat list

  val col_indices : nat -> nat -> nat list

  val symbols : nat -> nat -> nat -> nat -> nat list

  val box_row_of : nat -> nat -> nat

  val box_col_of : nat -> nat -> nat

  val candidate_row :
    nat -> nat -> nat -> nat -> nat -> nat -> nat -> coq_SRow

  val all_cells : nat -> nat -> nat -> nat -> coq_GCol list

  val all_row_symbol_constraints : nat -> nat -> nat -> nat -> coq_GCol list

  val all_col_symbol_constraints : nat -> nat -> nat -> nat -> coq_GCol list

  val all_box_symbol_constraints : nat -> nat -> nat -> nat -> coq_GCol list

  val all_candidate_rows : nat -> nat -> nat -> nat -> coq_SRow list

  val generalized_sudoku_problem : nat -> nat -> nat -> nat -> coq_SProblem
 end

module CombinatoricsDLX :
 sig
  type coq_CCol =
  | Slot of nat
  | Value of nat
  | Occur of nat
  | PickOne
  | PartAt of nat * nat
  | QRow of nat
  | QCol of nat
  | QDiag1 of nat
  | QDiag2 of nat

  val ccol_eqb : coq_CCol -> coq_CCol -> bool

  val coq_CombEq : ColoredDLXGeneric.coq_EqType

  type coq_CItem = ColoredDLXGeneric.coq_Item

  type coq_CRow = ColoredDLXGeneric.coq_Row

  type coq_CProblem = ColoredDLXGeneric.coq_Problem

  val item : coq_CCol -> coq_CItem

  val make_problem :
    coq_CCol list -> coq_CCol list -> coq_CRow list -> coq_CProblem

  val slots : nat -> coq_CCol list

  val values : nat -> coq_CCol list

  val tuple_row : nat -> nat -> coq_CRow

  val assignment_rows : nat -> nat -> coq_CRow list

  val tuple_problem : nat -> nat -> coq_CProblem

  val permutation_problem : nat -> nat -> coq_CProblem

  val combinations_from : nat -> nat -> nat -> nat list list

  val combinations : nat -> nat -> nat list list

  val combination_cols_aux : nat -> nat list -> coq_CCol list

  val combination_row : nat list -> coq_CRow

  val combination_problem : nat -> nat -> coq_CProblem

  val sum_nat : nat list -> nat

  val nonincreasing_from : nat -> nat list -> bool

  val nonincreasing : nat list -> bool

  val is_partition_of : nat -> nat list -> bool

  val partitions_bounded : nat -> nat -> nat -> nat list list

  val partitions_of : nat -> nat list list

  val partition_cols_aux : nat -> nat list -> coq_CCol list

  val partition_row : nat list -> coq_CRow

  val partition_problem : nat -> coq_CProblem

  val has_k_parts : nat -> nat list -> bool

  val is_partition_of_k : nat -> nat -> nat list -> bool

  val partitions_of_k : nat -> nat -> nat list list

  val partition_problem_k : nat -> nat -> coq_CProblem

  val subsets : nat list -> nat list list

  val nonempty_subsets : nat list -> nat list list

  val set_partition_row : nat list -> coq_CRow

  val set_partition_problem : nat -> coq_CProblem

  val set_partition_k_row : nat -> nat list -> coq_CRow

  val set_partition_k_rows : nat -> nat -> coq_CRow list

  val set_partition_k_problem : nat -> nat -> coq_CProblem

  val occurs : nat -> coq_CCol list

  val multiset_partition_row : nat list -> coq_CRow

  val repeat_nat : nat -> nat -> nat list

  val expand_counts_from : nat -> nat list -> nat list

  val expand_counts : nat list -> nat list

  val multiset_partition_problem : nat list -> coq_CProblem

  val multiset_partition_problem_counts : nat list -> coq_CProblem

  val multiset_partition_k_row : nat -> nat list -> coq_CRow

  val multiset_partition_k_rows : nat -> nat list -> coq_CRow list

  val multiset_partition_k_problem : nat -> nat list -> coq_CProblem

  val diag1 : nat -> nat -> nat

  val diag2 : nat -> nat -> nat -> nat

  val queen_row : nat -> nat -> nat -> coq_CRow

  val queen_rows : nat -> coq_CRow list

  val qrows : nat -> coq_CCol list

  val qcols : nat -> coq_CCol list

  val qdiag1s : nat -> coq_CCol list

  val qdiag2s : nat -> coq_CCol list

  val nqueens_problem : nat -> coq_CProblem
 end

module AssignmentDLX :
 sig
  type coq_AItem = ColoredDLXGeneric.coq_Item

  type coq_ARow = ColoredDLXGeneric.coq_Row

  type coq_AProblem = ColoredDLXGeneric.coq_Problem

  val item : string -> string option -> coq_AItem

  val append3 : 'a1 list -> 'a1 list -> 'a1 list -> 'a1 list

  val prefix : string -> string -> string

  val demand_col : string -> string

  val resource_slot_col : string -> string -> string

  val capability_col : string -> string -> string

  val requirement_col : string -> string -> string

  val row_for_assignment :
    string -> string -> string -> string list -> string list -> string option
    -> coq_ARow

  type coq_AssignmentSpec = { demands : string list; resources : string list;
                              slots : string list;
                              resource_capabilities : (string -> string list);
                              demand_requirements : (string -> string list);
                              available : (string -> string -> bool);
                              can_satisfy : (string -> string -> bool);
                              compatibility_color : (string -> string ->
                                                    string -> string option) }

  val demands : coq_AssignmentSpec -> string list

  val resources : coq_AssignmentSpec -> string list

  val slots : coq_AssignmentSpec -> string list

  val resource_capabilities : coq_AssignmentSpec -> string -> string list

  val demand_requirements : coq_AssignmentSpec -> string -> string list

  val available : coq_AssignmentSpec -> string -> string -> bool

  val can_satisfy : coq_AssignmentSpec -> string -> string -> bool

  val compatibility_color :
    coq_AssignmentSpec -> string -> string -> string -> string option

  val rows_for_spec : coq_AssignmentSpec -> coq_ARow list

  val problem_for_spec : coq_AssignmentSpec -> coq_AProblem
 end

module GeneratedAssignmentDLX :
 sig
  val generated_names : string -> nat -> string list

  val generated_spec :
    nat -> nat -> nat -> nat -> nat -> AssignmentDLX.coq_AssignmentSpec

  val generated_assignment_problem :
    nat -> nat -> nat -> nat -> nat -> AssignmentDLX.coq_AProblem

  val indexed : 'a1 list -> (nat, 'a1) prod list

  val nth_default : 'a1 -> 'a1 list -> nat -> 'a1

  val assigned_pair_id : nat -> nat -> nat -> nat -> nat

  val guaranteed_rows_for_witness :
    string list -> string list -> string list -> nat ->
    AssignmentDLX.coq_ARow list

  val guaranteed_k_assignment_rows :
    string list -> string list -> string list -> nat ->
    AssignmentDLX.coq_ARow list

  val generated_assignment_problem_guaranteed :
    nat -> nat -> nat -> nat -> nat -> nat -> AssignmentDLX.coq_AProblem
 end

module ApiDemos :
 sig
  val api_demo_tuple_3_5 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_permute_5_7 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_combine_5_7 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_int_part_11 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_int_part_k_11_7 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_set_part_5 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_set_part_k_3_5 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_mset_part_7 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_mset_part_k_4_12 : unit0 -> ColoredDLXGeneric.coq_Row list list

  val api_demo_nqueens_7 : unit0 -> ColoredDLXGeneric.coq_Row list list
 end
