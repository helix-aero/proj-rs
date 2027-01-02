import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt.s20
import ProjModel.Gen.crs.s15

/-! # WKT 2: what is written of a unit, an ellipsoid, a prime meridian, a datum and a geographic CRS reads back -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.X5Wkt


open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt Gen.iso19111.wkt_import

variable {α : Type} [Num α]

/-! ## The writer -/

/-- The text of a quoted value: each quote inside is written twice. -/
def x5_quoted (s : String) : String := "\"" ++ String.ofList (s.toList.flatMap fun c => if c = '"' then ['"', '"'] else [c]) ++ "\""

private def x5_join : List String → String
  | [] => ""
  | a :: l => a ++ String.ofList (l.flatMap fun t => ',' :: t.toList)

omit [Num α] in
private theorem x5_join_snoc (l : List String) (t : String) : x5_join (l ++ [t]) = (if l = [] then "" else x5_join l ++ ",") ++ t := by
  cases l with
  | nil => simp [x5_join]
  | cons a l => apply String.toList_inj.mp; simp [x5_join]

/-- A writer inside a node whose children written so far are `kids`. -/
private def x5_in (g : WktFormatter α) (r : String) (kids : List String) : WktFormatter α :=
  { g with result := r ++ x5_join kids, stack_has_child := g.stack_has_child.push (!kids.isEmpty) }

private theorem x5_last {β : Type} (a : Array β) (b c : β) : (a.push b).setIfInBounds a.size c = a.push c := by
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_setIfInBounds (by simpa using h2), Array.getElem_push, Array.getElem_push]
    simp only [Array.size_push] at h2
    split_ifs <;> first | rfl | omega

private theorem x5_start_child (g : WktFormatter α) (r : String) (kids : List String) :
    WktFormatter.start_child (x5_in g r kids) = { g with result := r ++ (if kids = [] then "" else x5_join kids ++ ","), stack_has_child := g.stack_has_child.push true } := by
  unfold WktFormatter.start_child x5_in
  simp only [Id.run, Array.size_push, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [ite_eq_left (by omega)]
  cases kids with
  | nil => simp [Rs.idx, Rs.setIdx, x5_join, pure, x5_last]
  | cons a l =>
    have e : (r ++ x5_join (a :: l)).push ',' = r ++ (x5_join (a :: l) ++ ",") := by apply String.toList_inj.mp; simp
    simp [Rs.idx, Rs.setIdx, pure, x5_last, e]

private theorem x5_add_raw (g : WktFormatter α) (r : String) (kids : List String) (t : String) :
    WktFormatter.add_raw (x5_in g r kids) t = x5_in g r (kids ++ [t]) := by
  unfold WktFormatter.add_raw
  simp only [Id.run]
  rw [x5_start_child]
  unfold x5_in
  rw [x5_join_snoc]
  cases kids <;> simp [pure, x5_join, String.append_assoc]

private theorem x5_add_number (g : WktFormatter α) (r : String) (kids : List String) (v : α) :
    WktFormatter.add_number (x5_in g r kids) v = x5_in g r (kids ++ [format_number v g]) := by
  rw [← x5_add_raw]
  unfold WktFormatter.add_number WktFormatter.add_raw
  simp only [Id.run]
  rw [x5_start_child]
  rfl

private theorem x5_add_quoted (g : WktFormatter α) (r : String) (kids : List String) (t : String) :
    WktFormatter.add_quoted (x5_in g r kids) t = x5_in g r (kids ++ [x5_quoted t]) := by
  rw [← x5_add_raw]
  unfold WktFormatter.add_quoted WktFormatter.add_raw
  simp only [Id.run]
  rw [x5_start_child]
  have loop : ∀ (l : List Char) (f : WktFormatter α) (t : String), (forIn (m := Id) l { f with result := t } fun ch f =>
      if ch = '"' then pure (.yield { { f with result := f.result.push '"' } with result := ({ f with result := f.result.push '"' } : WktFormatter α).result.push ch })
      else pure (.yield { f with result := f.result.push ch })) = { f with result := t ++ String.ofList (l.flatMap fun c => if c = '"' then ['"', '"'] else [c]) } := by
    intro l
    induction l with
    | nil => intro f t; simp [pure]
    | cons a l ih =>
      intro f t
      rw [List.forIn_cons]
      by_cases h : a = '"'
      · subst h
        simp only [ite_true, pure_bind]
        refine (ih f ((t.push '"').push '"')).trans ?_
        rw [show (t.push '"').push '"' ++ String.ofList (l.flatMap fun c => if c = '"' then ['"', '"'] else [c]) =
          t ++ String.ofList (('"' :: l).flatMap fun c => if c = '"' then ['"', '"'] else [c]) by apply String.toList_inj.mp; simp]
      · simp only [h, ite_false, pure_bind]
        refine (ih f (t.push a)).trans ?_
        rw [show t.push a ++ String.ofList (l.flatMap fun c => if c = '"' then ['"', '"'] else [c]) =
          t ++ String.ofList ((a :: l).flatMap fun c => if c = '"' then ['"', '"'] else [c]) by apply String.toList_inj.mp; simp [h]]
  dsimp only
  rw [Rs.chars, List.forIn_toArray]
  have := loop t.toList { g with stack_has_child := g.stack_has_child.push true } ((r ++ (if kids = [] then "" else x5_join kids ++ ",")).push '"')
  erw [this]
  refine congrArg (fun q => ({ g with result := q, stack_has_child := g.stack_has_child.push true } : WktFormatter α)) (?_ :
    ((r ++ (if kids = [] then "" else x5_join kids ++ ",")).push '"' ++ String.ofList (t.toList.flatMap fun c => if c = '"' then ['"', '"'] else [c])).push '"' =
      r ++ (if kids = [] then "" else x5_join kids ++ ",") ++ x5_quoted t)
  apply String.toList_inj.mp; simp [x5_quoted]

/-- What the program is asked: WKT 2, not for ESRI, without a database. -/
private structure X5Two (g : WktFormatter α) : Prop where
  two : g.wkt2 = true
  esri : g.esri = false
  one : g.multi_line = false
  db : g.db = none
  every : g.id_on_top_only = false
  metre : g.omit_ellipsoid_metre = false
  unit : g.omit_parameter_unit_if_axis = false
  greenwich : g.omit_greenwich = false
  degree : g.prime_meridian_degree = false
  order : g.output_axis_order = true
  force : g.force_unit_keyword = false
  once : g.cs_unit_once = false
  axes : g.output_axis = .Yes
  usage : g.usage_disabled = 0

/-- The writer after the start of a node: `child` when it is inside another one. -/
private def x5_up (g : WktFormatter α) (stack : Array Bool) (id' : Bool) (own : Bool) : WktFormatter α :=
  { g with stack_has_child := stack, indent_level := g.indent_level + 1, stack_empty := g.stack_empty.push false, output_id := g.output_id.push id',
           stack_has_id := g.stack_has_id.push (own || (g.stack_has_id.back?).getD false) }

/-- Whether a node inside another one shows its identifiers. -/
private def x5_shows (g : WktFormatter α) (keyword : String) : Bool :=
  if keyword = "METHOD" ∨ keyword = "PARAMETER" then (Rs.getO g.output_id 0).getD true else (Rs.getO g.output_id 0).getD true && !(g.stack_has_id.back?).getD false

private theorem x5_start (g : WktFormatter α) (two : X5Two g) (deep : 1 ≤ g.indent_level) (r : String) (kids : List String) (keyword : String) (hk : keyword ≠ "") (own : NodeId) :
    WktFormatter.start_node (x5_in g r kids) keyword own =
      x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g keyword) (decide (own = .Present))) (r ++ (if kids = [] then "" else x5_join kids ++ ",") ++ keyword ++ "[") [] := by
  have hk' : keyword.isEmpty = false := by simpa using hk
  unfold WktFormatter.start_node x5_in
  simp only [Id.run, Array.size_push, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, two.one, two.esri, two.two, two.every, hk', Bool.false_eq_true, false_and,
    ite_false, not_false_eq_true, ite_true, true_and, and_true]
  have d : g.indent_level + 1 ≥ 2 := by omega
  rw [ite_eq_left ⟨by positivity, by omega⟩]
  have e1 : (Rs.setIdx (g.stack_has_child.push !kids.isEmpty) (↑g.stack_has_child.size) true) = g.stack_has_child.push true := by simp [Rs.setIdx, x5_last]
  have e2 : Rs.idx (g.stack_has_child.push !kids.isEmpty) ↑g.stack_has_child.size = !kids.isEmpty := by simp [Rs.idx]
  have own' : (decide (own = NodeId.Present) || (g.stack_has_id.back?).getD false) = (decide (own = NodeId.Present) || (g.stack_has_id.back?).getD false) := rfl
  rw [e1, e2]
  have text : ∀ q : String, (q ++ keyword).push '[' ++ x5_join [] = q ++ keyword ++ "[" ++ x5_join [] := by
    intro q; apply String.toList_inj.mp; simp
  have comma : (r ++ x5_join kids).push ',' = r ++ (x5_join kids ++ ",") := by apply String.toList_inj.mp; simp
  have shown : (if g.indent_level + 1 ≥ 2 ∧ (keyword = "METHOD" ∨ keyword = "PARAMETER") then (Rs.getO g.output_id 0).getD true
      else if g.indent_level + 1 ≥ 2 then (Rs.getO g.output_id 0).getD true && !(g.stack_has_id.back?).getD false else false) = x5_shows g keyword := by
    simp [d, x5_shows]
  unfold x5_up
  cases kids with
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, d, true_and, pure, ← text]
    simp [x5_shows, x5_join]
    exact ⟨two.two, two.esri, two.one, two.every⟩
  | cons a l =>
    simp only [List.isEmpty_cons, Bool.not_false, ite_true, d, true_and, pure, comma, reduceCtorEq, ite_false, ← text]
    simp [x5_shows, x5_join, String.append_assoc]
    exact ⟨two.two, two.esri, two.one, two.every⟩

/-- A node that is the whole text. -/
private theorem x5_start_top (g : WktFormatter α) (two : X5Two g) (top : g.indent_level = 0) (alone : g.stack_has_child = #[]) (empty : g.result = "") (keyword : String) (hk : keyword ≠ "") (own : NodeId) :
    WktFormatter.start_node g keyword own = x5_in (x5_up g #[] ((g.output_id.back?).getD false) (decide (own = .Present))) (keyword ++ "[") [] := by
  have hk' : keyword.isEmpty = false := by simpa using hk
  unfold WktFormatter.start_node x5_in x5_up WktFormatter.output_id_now
  simp only [Id.run, alone, empty, top, two.one, two.esri, two.two, two.every, hk']
  have text : keyword.push '[' = keyword ++ "[" ++ x5_join [] := by apply String.toList_inj.mp; simp [x5_join]
  simp [pure, text]

private theorem x5_end (g : WktFormatter α) (stack : Array Bool) (id' own : Bool) (r : String) (kids : List String) :
    WktFormatter.end_node (x5_in (x5_up g stack id' own) r kids) = { g with result := r ++ x5_join kids ++ "]", stack_has_child := stack } := by
  unfold WktFormatter.end_node x5_in x5_up
  have text : (r ++ x5_join kids).push ']' = r ++ x5_join kids ++ "]" := by apply String.toList_inj.mp; simp
  simp [Id.run, pure, text]

/-- The text of a node. -/
private def x5_node (keyword : String) (kids : List String) : String := keyword ++ "[" ++ x5_join kids ++ "]"

private theorem x5_end_child (g : WktFormatter α) (id' own : Bool) (r : String) (keyword : String) (before kids : List String) :
    WktFormatter.end_node (x5_in (x5_up g (g.stack_has_child.push true) id' own) (r ++ (if before = [] then "" else x5_join before ++ ",") ++ keyword ++ "[") kids) =
      x5_in g r (before ++ [x5_node keyword kids]) := by
  rw [x5_end]
  unfold x5_in
  rw [x5_join_snoc]
  cases before <;> simp [x5_node, String.append_assoc]

omit [Num α] in
private theorem X5Two.up {g : WktFormatter α} (h : X5Two g) (s : Array Bool) (a b : Bool) : X5Two (x5_up g s a b) := ⟨h.two, h.esri, h.one, h.db, h.every, h.metre, h.unit, h.greenwich, h.degree, h.order, h.force, h.once, h.axes, h.usage⟩

private theorem x5_id_now (g : WktFormatter α) (two : X5Two g) (stack : Array Bool) (id' own : Bool) (r : String) (kids : List String) :
    WktFormatter.output_id_now (x5_in (x5_up g stack id' own) r kids) = id' := by
  unfold WktFormatter.output_id_now x5_in x5_up
  simp [two.esri]

/-- How a code is written: a whole number as it is, anything else between quotes. -/
def x5_code (code : String) : String := if is_integer_code (α := α) code = true then code else x5_quoted code

/-- The text of a unit. -/
private def x5_unit_text (g : WktFormatter α) (keyword : String) (u : UnitOfMeasure α) : String :=
  x5_node keyword ([x5_quoted u.name, format_number u.factor g] ++ if u.code_space ≠ "" ∧ x5_shows g keyword = true then [x5_node "ID" [x5_quoted u.code_space, x5_code (α := α) u.code]] else [])

private theorem x5_export_unit (g : WktFormatter α) (two : X5Two g) (deep : 1 ≤ g.indent_level) (r : String) (kids : List String) (keyword : String) (hk : keyword ≠ "") (u : UnitOfMeasure α)
    (hu : u.kind ≠ .Time) : WktFormatter.export_unit (x5_in g r kids) u (some keyword) = x5_in g r (kids ++ [x5_unit_text g keyword u]) := by
  unfold WktFormatter.export_unit
  simp only [Id.run]
  rw [x5_start g two deep r kids keyword hk]
  generalize ho : decide (node_from_text (α := α) u.code_space = NodeId.Present) = own
  have two' := two.up (g.stack_has_child.push true) (x5_shows g keyword) own
  have deep' : 1 ≤ (x5_up g (g.stack_has_child.push true) (x5_shows g keyword) own).indent_level := by simp only [x5_up]; omega
  have name : ∀ f : WktFormatter α, f.esri = false → esri_unit_name (α := α) u.name f = u.name := by
    intro f hf; unfold esri_unit_name; simp [hf, Id.run, pure]
  have name' : ∀ (r : String) (kids : List String), esri_unit_name (α := α) u.name (x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g keyword) own) r kids) = u.name :=
    fun r kids => name _ two.esri
  rw [name', x5_add_quoted]
  simp only [hu, and_false, false_and, not_false_eq_true, ite_true]
  rw [x5_add_number, x5_id_now g two]
  unfold x5_unit_text
  by_cases c : u.code_space ≠ "" ∧ x5_shows g keyword = true
  · have c1 : (!u.code_space.isEmpty) = true := by simpa using c.1
    rw [ite_eq_left ⟨c1, c.2⟩, ite_eq_left c]
    have w2 : ∀ (r : String) (kids : List String), (x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g keyword) own) r kids).wkt2 = true := fun _ _ => two.two
    rw [w2, ite_eq_left rfl, x5_start _ two' deep' _ _ "ID" (by decide), x5_add_quoted]
    have w3 : ∀ (r : String) (kids : List String), (x5_in (x5_up (x5_up g (g.stack_has_child.push true) (x5_shows g keyword) own)
      ((x5_up g (g.stack_has_child.push true) (x5_shows g keyword) own).stack_has_child.push true) (x5_shows (x5_up g (g.stack_has_child.push true) (x5_shows g keyword) own) "ID")
      (decide (NodeId.Absent = NodeId.Present))) r kids).wkt2 = true := fun _ _ => two.two
    rw [w3]
    have code : ∀ (h : WktFormatter α) (r : String) (kids : List String), (if true = true ∧ is_integer_code (α := α) u.code = true then (pure (WktFormatter.end_node (WktFormatter.end_node ((x5_in h r kids).add_raw u.code))) : Id (WktFormatter α))
        else pure (WktFormatter.end_node (WktFormatter.end_node ((x5_in h r kids).add_quoted u.code)))) = WktFormatter.end_node (WktFormatter.end_node (x5_in h r (kids ++ [x5_code (α := α) u.code]))) := by
      intro h r kids
      unfold x5_code
      by_cases i : is_integer_code (α := α) u.code = true
      · rw [ite_eq_left ⟨rfl, i⟩, ite_eq_left i, x5_add_raw]; rfl
      · rw [ite_eq_right (fun h => i h.2), ite_eq_right i, x5_add_quoted]; rfl
    refine (code _ _ _).trans ?_
    rw [x5_end_child, x5_end_child]
    rfl
  · rw [ite_eq_right (by simpa using c), ite_eq_right c]
    exact x5_end_child g _ _ r keyword kids _

/-- What is written inside the brackets of an identifier. -/
private def x5_id_kids (i : Identifier) : List String :=
  [x5_quoted i.code_space, x5_code (α := α) i.code] ++ match i.version with
    | some v => [if is_number_token (α := α) v = true then v else x5_quoted v]
    | none => []

private theorem x5_format_ids (g : WktFormatter α) (two : X5Two g) (deep : 0 ≤ g.indent_level) (stack : Array Bool) (id' own : Bool) (r : String) (kids : List String) (ids : Array Identifier) :
    WktFormatter.format_ids (x5_in (x5_up g stack id' own) r kids) ids =
      x5_in (x5_up g stack id' own) r (kids ++ if id' = true then ids.toList.map (fun i => x5_node "ID" (x5_id_kids (α := α) i)) else []) := by
  unfold WktFormatter.format_ids
  simp only [Id.run]
  rw [x5_id_now g two]
  cases id' with
  | false => simp [pure]
  | true =>
    simp only [not_true_eq_false, ite_false, ite_true]
    rw [← Array.forIn_toList]
    have two' := two.up stack true own
    have deep' : 1 ≤ (x5_up g stack true own).indent_level := by simp only [x5_up]; omega
    generalize x5_up g stack true own = h at two' deep'
    generalize ids.toList = l
    induction l generalizing kids with
    | nil => rw [List.map_nil, List.append_nil]; rfl
    | cons i l ih =>
      rw [List.forIn_cons]
      have w : ∀ (h' : WktFormatter α) (r : String) (kids : List String), h'.wkt2 = true → (x5_in h' r kids).wkt2 = true := fun _ _ _ h => h
      have wu : ∀ a b c, (x5_up h a b c).wkt2 = true := fun _ _ _ => two'.two
      have split : ∀ (r : String) (kids : List String) (c : String), WktFormatter.split_authority (α := α) (x5_in h r kids) c = (c, none) := by
        intro r kids c
        unfold WktFormatter.split_authority
        rw [show (x5_in h r kids).db = none from two'.db]
        rfl
      have ih' := ih (kids ++ [x5_node "ID" (x5_id_kids (α := α) i)])
      rw [List.append_assoc] at ih'
      refine Eq.trans ?_ ih'
      have texts : x5_id_kids (α := α) i = [x5_quoted i.code_space, x5_code (α := α) i.code] ++ match i.version with
        | some v => [if is_number_token (α := α) v = true then v else x5_quoted v]
        | none => [] := rfl
      rw [texts]
      unfold x5_code
      cases hv : i.version with
      | none =>
        simp only [hv, split, w h _ _ two'.two, ite_true, true_and]
        rw [x5_start h two' deep' _ _ "ID" (by decide), x5_add_quoted]
        by_cases c : is_integer_code (α := α) i.code = true <;>
        simp only [w _ _ _ (wu _ _ _), true_and, Option.filter_none, c, Bool.false_eq_true, ite_true, ite_false, x5_add_raw, x5_add_quoted, x5_end_child, w h _ _ two'.two, not_true_eq_false, List.nil_append, List.append_nil, List.cons_append] <;> rfl
      | some v =>
        simp only [hv, split, w h _ _ two'.two, ite_true, true_and]
        rw [x5_start h two' deep' _ _ "ID" (by decide), x5_add_quoted]
        by_cases c : is_integer_code (α := α) i.code = true <;> by_cases n : is_number_token (α := α) v = true <;>
        simp only [w _ _ _ (wu _ _ _), true_and, Option.filter_some, c, n, Bool.false_eq_true, ite_true, ite_false, x5_add_raw, x5_add_quoted, x5_end_child, w h _ _ two'.two, not_true_eq_false, List.nil_append, List.append_nil, List.cons_append] <;> rfl

/-- The body of an ellipsoid. -/
private def x5_ellipsoid_kids (g : WktFormatter α) (e : Ellipsoid α) : List String :=
  [x5_quoted (Ellipsoid.name (α := α) e), format_number e.semi_major.value g, format_number (Ellipsoid.inverse_flattening' (α := α) e) g,
    x5_node "LENGTHUNIT" ([x5_quoted e.semi_major.unit.name, format_number e.semi_major.unit.factor g] ++
      if e.semi_major.unit.code_space ≠ "" ∧ e.identified.identifiers = #[] then [x5_node "ID" [x5_quoted e.semi_major.unit.code_space, x5_code (α := α) e.semi_major.unit.code]] else [])] ++
    e.identified.identifiers.toList.map (fun i => x5_node "ID" (x5_id_kids (α := α) i))

private theorem x5_own (ids : Array Identifier) : decide (node_from_ids (α := α) ids = NodeId.Present) = !ids.isEmpty := by
  unfold node_from_ids; by_cases h : ids.isEmpty = true <;> simp [h]

/-- Whether a node around has an identifier: those inside then hide theirs. -/
private def x5_has (g : WktFormatter α) : Bool := (g.stack_has_id.back?).getD false

private theorem x5_shows_in (g : WktFormatter α) (first : Rs.getO g.output_id 0 = some true) (k : String) (hk : k ≠ "METHOD" ∧ k ≠ "PARAMETER") : x5_shows g k = !x5_has g := by
  unfold x5_shows x5_has
  rw [first, ite_eq_right (by tauto)]; simp

private theorem x5_first_up (g : WktFormatter α) (first : Rs.getO g.output_id 0 = some true) (s : Array Bool) (a b : Bool) : Rs.getO (x5_up g s a b).output_id 0 = some true := by
  unfold Rs.getO at first ⊢
  unfold x5_up
  simp only [Array.getElem?_push] at first ⊢
  split_ifs with h
  · simp only [Int.toNat_zero] at h first
    rw [Array.getElem?_eq_none (by omega)] at first; cases first
  · exact first

private theorem x5_has_up (g : WktFormatter α) (s : Array Bool) (a b : Bool) : x5_has (x5_up g s a b) = (b || x5_has g) := by simp [x5_has, x5_up]

/-- An ellipsoid without its codes. -/
def x5_bare (e : Ellipsoid α) : Ellipsoid α :=
  { e with identified := { e.identified with identifiers := #[] }, semi_major := { e.semi_major with unit := { e.semi_major.unit with code_space := "", code := "" } } }

private theorem x5_export_ellipsoid (g : WktFormatter α) (two : X5Two g) (deep : 0 ≤ g.indent_level) (first : Rs.getO g.output_id 0 = some true) (stack : Array Bool) (r : String)
    (e : Ellipsoid α) (hn : Ellipsoid.name (α := α) e ≠ "") (hu : e.semi_major.unit.kind ≠ .Time) (f : WktFormatter α) (w : f.wkt2 = true)
    (start : WktFormatter.start_node f "ELLIPSOID" (node_from_ids (α := α) e.identified.identifiers) = x5_in (x5_up g stack (!x5_has g) (!e.identified.identifiers.isEmpty)) r []) :
    export_ellipsoid e f = WktFormatter.end_node (x5_in (x5_up g stack (!x5_has g) (!e.identified.identifiers.isEmpty)) r (x5_ellipsoid_kids g (if x5_has g = true then x5_bare e else e))) := by
  have hn' : (Ellipsoid.name (α := α) e).isEmpty = false := by simpa using hn
  unfold export_ellipsoid
  simp only [Id.run, w, ite_true]
  rw [start]
  generalize hown : (!e.identified.identifiers.isEmpty) = own
  generalize hid : (!x5_has g) = id'
  have two' := two.up stack id' own
  have deep' : 1 ≤ (x5_up g stack id' own).indent_level := by simp only [x5_up]; omega
  have num : ∀ v : α, format_number v (x5_up g stack id' own) = format_number v g := fun _ => rfl
  have shows : x5_shows (x5_up g stack id' own) "LENGTHUNIT" = (id' && !own) := by
    rw [x5_shows_in _ (x5_first_up g first ..) _ (by decide), x5_has_up, ← hid]; cases own <;> simp
  have e1 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).esri = false := fun _ _ => two.esri
  have e2 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).wkt2 = true := fun _ _ => two.two
  have e3 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).omit_ellipsoid_metre = false := fun _ _ => two.metre
  simp only [hn', e1, e2, e3, x5_add_quoted, x5_add_number, Bool.false_eq_true, ite_false, ite_true, false_and, not_false_eq_true, and_true, true_and]
  rw [x5_export_unit _ two' deep' _ _ "LENGTHUNIT" (by decide) _ hu, x5_format_ids g two (by omega)]
  simp only [pure, List.nil_append, List.cons_append, num]
  unfold x5_ellipsoid_kids x5_unit_text
  rw [shows, num, ← hown]
  cases hh : x5_has g with
  | true => rw [hh] at hid; subst hid; simp [x5_bare, Ellipsoid.name]; rfl
  | false =>
    rw [hh] at hid; subst hid
    by_cases h : e.identified.identifiers = #[] <;> simp [h]

/-- The body of a prime meridian. -/
private def x5_meridian_kids (g : WktFormatter α) (m : PrimeMeridian α) : List String :=
  [x5_quoted (PrimeMeridian.name (α := α) m), format_number m.longitude.value g,
    x5_node "ANGLEUNIT" ([x5_quoted m.longitude.unit.name, format_number m.longitude.unit.factor g] ++
      if m.longitude.unit.code_space ≠ "" ∧ m.identified.identifiers = #[] then [x5_node "ID" [x5_quoted m.longitude.unit.code_space, x5_code (α := α) m.longitude.unit.code]] else [])] ++
    m.identified.identifiers.toList.map (fun i => x5_node "ID" (x5_id_kids (α := α) i))

/-- A prime meridian without its codes. -/
def x5_bare_meridian (m : PrimeMeridian α) : PrimeMeridian α :=
  { m with identified := { m.identified with identifiers := #[] }, longitude := { m.longitude with unit := { m.longitude.unit with code_space := "", code := "" } } }

private theorem x5_export_meridian (g : WktFormatter α) (two : X5Two g) (deep : 0 ≤ g.indent_level) (first : Rs.getO g.output_id 0 = some true) (stack : Array Bool) (r : String)
    (m : PrimeMeridian α) (hn : PrimeMeridian.name (α := α) m ≠ "") (hu : m.longitude.unit.kind ≠ .Time) (f : WktFormatter α) (two_f : X5Two f)
    (start : WktFormatter.start_node f "PRIMEM" (node_from_ids (α := α) m.identified.identifiers) = x5_in (x5_up g stack (!x5_has g) (!m.identified.identifiers.isEmpty)) r []) :
    export_prime_meridian m f = WktFormatter.end_node (x5_in (x5_up g stack (!x5_has g) (!m.identified.identifiers.isEmpty)) r (x5_meridian_kids g (if x5_has g = true then x5_bare_meridian m else m))) := by
  have hn' : (PrimeMeridian.name (α := α) m).isEmpty = false := by simpa using hn
  unfold export_prime_meridian
  simp only [Id.run, two_f.two, two_f.greenwich, two_f.esri, two_f.degree, hn', Bool.false_eq_true, false_and, and_false, ite_false]
  rw [start]
  generalize hown : (!m.identified.identifiers.isEmpty) = own
  generalize hid : (!x5_has g) = id'
  have two' := two.up stack id' own
  have deep' : 1 ≤ (x5_up g stack id' own).indent_level := by simp only [x5_up]; omega
  have num : ∀ v : α, format_number v (x5_up g stack id' own) = format_number v g := fun _ => rfl
  have shows : x5_shows (x5_up g stack id' own) "ANGLEUNIT" = (id' && !own) := by
    rw [x5_shows_in _ (x5_first_up g first ..) _ (by decide), x5_has_up, ← hid]; cases own <;> simp
  have e2 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).wkt2 = true := fun _ _ => two.two
  have e3 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).omit_parameter_unit_if_axis = false := fun _ _ => two.unit
  have e4 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).prime_meridian_degree = false := fun _ _ => two.degree
  simp only [e2, e3, e4, x5_add_quoted, x5_add_number, Bool.false_eq_true, ite_false, ite_true, Bool.false_and, not_false_eq_true]
  rw [x5_export_unit _ two' deep' _ _ "ANGLEUNIT" (by decide) _ hu, x5_format_ids g two (by omega)]
  simp only [pure, List.nil_append, List.cons_append, num]
  unfold x5_meridian_kids x5_unit_text
  rw [shows, num, ← hown]
  cases hh : x5_has g with
  | true => rw [hh] at hid; subst hid; simp [x5_bare_meridian, PrimeMeridian.name]
  | false =>
    rw [hh] at hid; subst hid
    by_cases h : m.identified.identifiers = #[] <;> simp [h]

/-- The body of a datum. -/
private def x5_datum_kids (g : WktFormatter α) (d : GeodeticReferenceFrame α) : List String :=
  [x5_quoted d.identified.name, x5_node "ELLIPSOID" (x5_ellipsoid_kids g (if (!d.identified.identifiers.isEmpty || x5_has g) = true then x5_bare d.ellipsoid else d.ellipsoid))] ++
    (match d.identified.anchor with | some a => [x5_node "ANCHOR" [x5_quoted a]] | none => []) ++
    (match d.identified.anchor_epoch with | some v => if g.keywords_2019 = true then [x5_node "ANCHOREPOCH" [format_number v g]] else [] | none => []) ++
    if x5_has g = true then [] else d.identified.identifiers.toList.map (fun i => x5_node "ID" (x5_id_kids (α := α) i))

private theorem x5_export_datum (g : WktFormatter α) (two : X5Two g) (deep : 0 ≤ g.indent_level) (first : Rs.getO g.output_id 0 = some true) (stack : Array Bool) (r : String)
    (d : GeodeticReferenceFrame α) (hd : d.identified.name ≠ "") (still : d.frame_epoch = none) (hn : Ellipsoid.name (α := α) d.ellipsoid ≠ "") (hu : d.ellipsoid.semi_major.unit.kind ≠ .Time)
    (f : WktFormatter α) (w : f.wkt2 = true)
    (start : WktFormatter.start_node f "DATUM" (node_from_ids (α := α) d.identified.identifiers) = x5_in (x5_up g stack (!x5_has g) (!d.identified.identifiers.isEmpty)) r []) :
    export_geodetic_datum d f = WktFormatter.end_node (x5_in (x5_up g stack (!x5_has g) (!d.identified.identifiers.isEmpty)) r (x5_datum_kids g d)) := by
  have hd' : d.identified.name.isEmpty = false := by simpa using hd
  unfold export_geodetic_datum
  simp only [Id.run, w, still, true_and, hd', Bool.false_eq_true, ite_false, not_true_eq_false, ite_self]
  rw [start]
  generalize hown : (!d.identified.identifiers.isEmpty) = own
  generalize hid : (!x5_has g) = id'
  have two' := two.up stack id' own
  have first' := x5_first_up g first stack id' own
  have deep' : 1 ≤ (x5_up g stack id' own).indent_level := by simp only [x5_up]; omega
  have has' := x5_has_up g stack id' own
  have e2 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).wkt2 = true := fun _ _ => two.two
  have e3 : ∀ (r : String) (kids : List String), (x5_in (x5_up g stack id' own) r kids).keywords_2019 = g.keywords_2019 := fun _ _ => rfl
  have ell : ∀ (r : String) (kids : List String), export_ellipsoid d.ellipsoid (x5_in (x5_up g stack id' own) r kids) =
      x5_in (x5_up g stack id' own) r (kids ++ [x5_node "ELLIPSOID" (x5_ellipsoid_kids g (if (own || x5_has g) = true then x5_bare d.ellipsoid else d.ellipsoid))]) := by
    intro r kids
    have := x5_start _ two' deep' r kids "ELLIPSOID" (by decide) (node_from_ids (α := α) d.ellipsoid.identified.identifiers)
    rw [x5_own, x5_shows_in _ first' _ (by decide)] at this
    rw [x5_export_ellipsoid _ two' (by omega) first' _ _ d.ellipsoid hn hu _ (e2 _ _) this, x5_end_child, has']
    rfl
  have anchor : ∀ (r : String) (kids : List String) (a : String), WktFormatter.end_node (WktFormatter.add_quoted (WktFormatter.start_node (x5_in (x5_up g stack id' own) r kids) "ANCHOR" NodeId.Absent) a) =
      x5_in (x5_up g stack id' own) r (kids ++ [x5_node "ANCHOR" [x5_quoted a]]) := by
    intro r kids a
    rw [x5_start _ two' deep' r kids "ANCHOR" (by decide), x5_add_quoted, x5_end_child]; rfl
  have epoch : ∀ (r : String) (kids : List String) (v : α), WktFormatter.end_node (WktFormatter.add_number (WktFormatter.start_node (x5_in (x5_up g stack id' own) r kids) "ANCHOREPOCH" NodeId.Absent) v) =
      x5_in (x5_up g stack id' own) r (kids ++ [x5_node "ANCHOREPOCH" [format_number v g]]) := by
    intro r kids a
    rw [x5_start _ two' deep' r kids "ANCHOREPOCH" (by decide), x5_add_number, x5_end_child]; rfl
  simp only [x5_add_quoted, ell, e2, not_true_eq_false, ite_false, ite_true]
  unfold x5_datum_kids
  rw [hown]
  cases d.identified.anchor <;> cases d.identified.anchor_epoch <;> by_cases k : g.keywords_2019 = true <;>
    simp only [e3, k, ite_true, ite_false, anchor, epoch, Bool.false_eq_true, pure] <;> rw [x5_format_ids g two (by omega), ← hid] <;> cases x5_has g <;> simp

/-! ## The tree of what is written -/

/-- A quoted text, as the reader holds it. -/
private def x5_q (s : String) : WktNode := ⟨"\"" ++ s ++ "\"", #[]⟩

private theorem x5_bytes_app (a b : List Char) : Rs.bytesOf (a ++ b) = Rs.bytesOf a + Rs.bytesOf b := by simp [Rs.bytesOf]

private theorem x5_slen (s : String) : Rs.slen s = (Rs.bytesOf s.toList : Int) := by
  have key : ∀ l : List Char, (String.ofList l).utf8ByteSize = Rs.bytesOf l := by
    intro l
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
        rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
      rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton]
      simp [Rs.bytesOf]
  have := key s.toList
  rw [String.ofList_toList] at this
  unfold Rs.slen; exact_mod_cast this

private theorem x5_take (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have e : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [e, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

private theorem x5_q_list (s : String) : (x5_q s).value.toList = '"' :: (s.toList ++ ['"']) := by simp [x5_q]

private theorem x5_q_shape (s : String) : Rs.slen (x5_q s).value = (Rs.bytesOf s.toList : Int) + 2 ∧ Rs.startsWith (x5_q s).value (Rs.pChar '"') = true ∧
    Rs.endsWith (x5_q s).value (Rs.pChar '"') = true ∧ Rs.sliceStr (x5_q s).value 1 (Rs.slen (x5_q s).value - 1) = s := by
  have q1 : Char.utf8Size '"' = 1 := by decide
  have hl : Rs.slen (x5_q s).value = (Rs.bytesOf s.toList : Int) + 2 := by
    rw [x5_slen, x5_q_list, show '"' :: (s.toList ++ ['"']) = ['"'] ++ (s.toList ++ ['"']) from rfl, x5_bytes_app, x5_bytes_app]
    simp [Rs.bytesOf, q1]; ring
  refine ⟨hl, ?_, ?_, ?_⟩
  · unfold Rs.startsWith; rw [x5_q_list]; simp [Rs.pChar, Rs.pFn]
  · unfold Rs.endsWith
    rw [List.any_eq_true]
    refine ⟨s.toList.length + 1, by rw [← String.length_toList, x5_q_list]; simp, ?_⟩
    rw [← String.length_toList (s := (x5_q s).value), x5_q_list, show '"' :: (s.toList ++ ['"']) = ('"' :: s.toList) ++ ['"'] from rfl, List.drop_left' (by simp)]
    simp [Rs.pChar, Rs.pFn]
  · rw [hl]
    unfold Rs.sliceStr Rs.getStr
    rw [ite_eq_right (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega), x5_q_list]
    have e1 : ((Rs.bytesOf s.toList : Int) + 2 - 1).toNat = Rs.bytesOf ('"' :: s.toList) := by
      have : Rs.bytesOf ('"' :: s.toList) = 1 + Rs.bytesOf s.toList := by simp [Rs.bytesOf, q1]
      omega
    have e2 : (1 : Int).toNat = Rs.bytesOf ['"'] := by simp [Rs.bytesOf, q1]
    rw [e1, e2, show '"' :: (s.toList ++ ['"']) = ('"' :: s.toList) ++ ['"'] from rfl, x5_take, show ('"' :: s.toList) ++ ['"'] = ['"'] ++ (s.toList ++ ['"']) from rfl, x5_take]
    simp

private theorem x5_strip (s : String) : strip_quotes (α := α) (x5_q s) = s := by
  obtain ⟨h1, h2, h3, h4⟩ := x5_q_shape s
  unfold strip_quotes
  dsimp only
  rw [ite_eq_left ⟨⟨by rw [h1]; omega, h2⟩, h3⟩, h4]

private theorem x5_locate (a b : List Char) (ha : '"' ∉ a) (k : ℕ) : Rs.locate (Rs.pChar '"') (a ++ '"' :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons c a ih =>
    have hc : c ≠ '"' := fun e => ha (by simp [e])
    rw [List.cons_append, Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rw [Rs.pChar] at this
    rw [this]; simp; omega

private theorem x5_locate_none (a : List Char) (ha : '"' ∉ a) (k : ℕ) : Rs.locate (Rs.pChar '"') a k = none := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons c a ih =>
    have hc : c ≠ '"' := fun e => ha (by simp [e])
    rw [Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rwa [Rs.pChar] at this

private def x5_esc (l : List Char) : List Char := l.flatMap fun c => if c = '"' then ['"', '"'] else [c]

private theorem x5_esc_plain (a : List Char) (ha : '"' ∉ a) (b : List Char) : x5_esc (a ++ b) = a ++ x5_esc b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    have hc : c ≠ '"' := fun e => ha (by simp [e])
    have := ih (fun h => ha (by simp [h]))
    simp only [x5_esc] at this ⊢
    simp [hc, this]

private theorem x5_split_quote (n : ℕ) (l : List Char) (hl : l.length ≤ n) :
    ['"', '"'].intercalate ((Rs.splitGo (Rs.pChar '"') n l).map String.toList) = x5_esc l ∧ Rs.splitGo (Rs.pChar '"') n l ≠ [] := by
  induction n generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    subst this; simp [Rs.splitGo, x5_esc, List.intercalate]
  | succ n ih =>
    by_cases h : '"' ∈ l
    · obtain ⟨a, b, rfl, ha⟩ := List.eq_append_cons_of_mem h
      obtain ⟨h1, h2⟩ := ih b (by simp at hl; omega)
      have e : Rs.splitGo (Rs.pChar '"') (n + 1) (a ++ '"' :: b) = String.ofList a :: Rs.splitGo (Rs.pChar '"') n b := by
        rw [Rs.splitGo, x5_locate a b ha]
        have d : (a ++ '"' :: b).drop (0 + a.length + 1) = b := by
          rw [show a ++ '"' :: b = (a ++ ['"']) ++ b by simp]
          exact List.drop_left' (by simp)
        have t : (a ++ '"' :: b).take (0 + a.length) = a := by simp
        simp only [d, t]
      refine ⟨?_, by rw [e]; simp⟩
      rw [e, x5_esc_plain a ha, show x5_esc ('"' :: b) = '"' :: '"' :: x5_esc b by simp [x5_esc], ← h1]
      obtain ⟨p, q, hpq⟩ := List.exists_cons_of_ne_nil h2
      rw [hpq]
      simp [List.intercalate]
    · rw [Rs.splitGo, x5_locate_none l h]
      have := x5_esc_plain l h []
      rw [List.append_nil] at this
      rw [this]
      simp [List.intercalate, x5_esc]

private theorem x5_escape_q (s : String) : escape_quoted (α := α) (x5_q s).value = x5_quoted s := by
  obtain ⟨h1, h2, h3, h4⟩ := x5_q_shape s
  unfold escape_quoted
  by_cases e : s = ""
  · subst e
    rw [ite_eq_right (by rw [h1]; simp [Rs.bytesOf])]
    rfl
  · have pos : 0 < Rs.bytesOf s.toList := by
      have : s.toList ≠ [] := fun h => e (String.toList_inj.mp (by simpa using h))
      obtain ⟨c, t, h⟩ := List.exists_cons_of_ne_nil this
      rw [h]; have := c.utf8Size_pos; simp [Rs.bytesOf]; omega
    rw [ite_eq_left ⟨⟨by rw [h1]; omega, h2⟩, h3⟩, h4]
    apply String.toList_inj.mp
    have := (x5_split_quote s.length s.toList (by rw [String.length_toList])).1
    simp only [Id.run, pure, String.toList_push, String.toList_append, Rs.replace, Rs.split, String.toList_intercalate, x5_quoted, String.toList_ofList]
    simp only [x5_esc] at this
    simp [this]

/-- A word that starts with something else than a letter. -/
private def X5Mark (v : String) : Prop := ∃ c t, v.toList = c :: t ∧ Rs.isAlpha (Rs.cp c) = false

private theorem x5_not_keyword {v : String} (h : X5Mark v) (k : String) (hk : ((k.toList.head?.map fun c => Rs.isAlpha (Rs.cp (Rs.lowerC c))) = some true)) : ci_eq (α := α) v k = false := by
  obtain ⟨c, t, hv, hc⟩ := h
  have hc' : Rs.lowerC c = c := by
    unfold Rs.lowerC
    rw [ite_eq_right]
    intro u; simp [Rs.isAlpha, u] at hc
  unfold ci_eq Rs.eqIgnoreCase
  rw [beq_eq_false_iff_ne]
  intro e
  have e := congrArg String.toList e
  simp only [Rs.lower, String.toList_ofList, hv] at e
  cases hh : k.toList with
  | nil => rw [hh] at hk; simp at hk
  | cons d r =>
    rw [hh] at hk e
    simp only [List.map_cons, List.cons.injEq, List.head?_cons, Option.map_some, Option.some.injEq] at hk e
    rw [← e.1, hc', hc] at hk
    exact Bool.false_ne_true hk

private theorem x5_q_mark (s : String) : X5Mark (x5_q s).value := ⟨'"', _, x5_q_list s, by decide⟩

private theorem x5_mark_leaf {v : String} (h : X5Mark v) (q : ∀ t, v.toList ≠ '"' :: t) : escape_quoted (α := α) v = v ∧ strip_quotes (α := α) ⟨v, #[]⟩ = v := by
  have : Rs.startsWith v (Rs.pChar '"') = false := by
    obtain ⟨c, t, hv, _⟩ := h
    unfold Rs.startsWith
    rw [hv]
    by_cases e : c = '"'
    · subst e; exact absurd hv (q t)
    · simp [Rs.pChar, Rs.pFn, e]
  constructor
  · unfold escape_quoted; rw [ite_eq_right (by simp [this])]; rfl
  · unfold strip_quotes; dsimp only; rw [ite_eq_right (by simp [this])]

private theorem x5_mark_word (k : String) (h : k.toList.head? ≠ some '"') : escape_quoted (α := α) k = k := by
  have : Rs.startsWith k (Rs.pChar '"') = false := by
    unfold Rs.startsWith
    cases hk : k.toList with
    | nil => simp [Rs.pChar, Rs.pFn]
    | cons c t => rw [hk] at h; simp [Rs.pChar, Rs.pFn] at h ⊢; exact h
  unfold escape_quoted; rw [ite_eq_right (by simp [this])]; rfl

/-- `s` is the text of the tree `t`, which has at most `n` levels. -/
private def X5Says (α : Type) [Num α] (n : ℕ) (t : WktNode) (s : String) : Prop := ∀ m, n ≤ m → WktNode.to_wkt.deep (α := α) m t = s

private theorem x5_says_leaf (n : ℕ) (hn : 1 ≤ n) (v s : String) (h : escape_quoted (α := α) v = s) : X5Says α n ⟨v, #[]⟩ s := by
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  change WktNode.to_wkt.once (α := α) _ _ = s
  unfold WktNode.to_wkt.once
  simp [Id.run, pure, h]

private theorem x5_says_node (n : ℕ) (k : String) (hk : escape_quoted (α := α) k = k) (kids : List WktNode) (texts : List String) (ne : kids ≠ [])
    (h : List.Forall₂ (X5Says α n) kids texts) : X5Says α (n + 1) ⟨k, kids.toArray⟩ (x5_node k texts) := by
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hm : n ≤ m := by omega
  change WktNode.to_wkt.once (α := α) (WktNode.to_wkt.deep (α := α) m) _ = _
  have loop : ∀ (l : List WktNode) (ts : List String), List.Forall₂ (X5Says α n) l ts → ∀ (j : ℕ) (out : String),
      (forIn (m := Id) (l.mapIdx fun i x => (((i + (j + 1) : ℕ) : Int), x)) out
        (fun (x : Int × WktNode) (s : String) => (if x.1 > 0 then pure (.yield (s.push ',' ++ WktNode.to_wkt.deep (α := α) m x.2))
          else pure (.yield (s ++ WktNode.to_wkt.deep (α := α) m x.2)) : Id (ForInStep String)))) = out ++ String.ofList (ts.flatMap fun t => ',' :: t.toList) := by
    intro l ts h
    induction h with
    | nil => intro j out; simp [pure]
    | @cons a t l ts ha _ ih =>
      intro j out
      rw [List.mapIdx_cons, List.forIn_cons]
      have pos : ((0 + (j + 1) : ℕ) : Int) > 0 := by omega
      simp only [pos, ite_true, pure_bind, show ∀ i, i + 1 + (j + 1) = i + (j + 1 + 1) by intro i; ring]
      refine (ih (j + 1) _).trans ?_
      rw [ha m hm]
      apply String.toList_inj.mp; simp
  unfold WktNode.to_wkt.once
  cases h with
  | nil => exact absurd rfl ne
  | @cons a t l ts ha hl =>
    simp only [Id.run, hk]
    rw [ite_eq_left (by simp)]
    have := loop l ts hl 0 ((k.push '[') ++ t)
    rw [← Array.forIn_toList, Array.toList_mapIdx, List.mapIdx_cons, List.forIn_cons]
    have z : ¬ (((0 : ℕ) : Int), a).1 > 0 := by simp
    rw [ite_eq_right z, pure_bind]
    simp only [ha m hm]
    refine (congrArg (fun q : String => q.push ']') this).trans ?_
    apply String.toList_inj.mp; simp [x5_node, x5_join]

private theorem x5_says_top (n : ℕ) (hn : n ≤ 1000) (t : WktNode) (s : String) (h : X5Says α n t s) : WktNode.to_wkt (α := α) t = s :=
  h (Rs.loopFuel + 1) (by unfold Rs.loopFuel; omega)

/-! ## The reader -/

private def x5_code_node (α : Type) [Num α] (code : String) : WktNode := if is_integer_code (α := α) code = true then ⟨code, #[]⟩ else x5_q code

private def x5_version_node (α : Type) [Num α] (v : String) : WktNode := if is_number_token (α := α) v = true then ⟨v, #[]⟩ else x5_q v

private def x5_id_node (α : Type) [Num α] (i : Identifier) : WktNode :=
  ⟨"ID", ([x5_q i.code_space, x5_code_node α i.code] ++ match i.version with | some v => [x5_version_node α v] | none => []).toArray⟩

private theorem x5_digit_mark {t : String} (ne : t.isEmpty = false) (h : ∀ c ∈ t.toList, Rs.isDigit (Rs.cp c) = true ∨ c = '.' ∨ c = '-' ∨ c = '+') : X5Mark t ∧ ∀ r, t.toList ≠ '"' :: r := by
  have : t.toList ≠ [] := by intro e; rw [show t = "" from String.toList_inj.mp (by simpa using e)] at ne; simp at ne
  obtain ⟨c, r, hc⟩ := List.exists_cons_of_ne_nil this
  have := h c (by rw [hc]; simp)
  constructor
  · refine ⟨c, r, hc, ?_⟩
    rcases this with d | d | d | d
    · simp only [Rs.isDigit, Bool.and_eq_true, decide_eq_true_eq] at d
      simp [Rs.isAlpha, Rs.isUpper, Rs.isLower]; omega
    all_goals subst d; decide
  · intro r' e
    rw [hc] at e
    obtain ⟨rfl, _⟩ := List.cons.inj e
    revert this; decide

private theorem x5_code_leaf (code : String) : escape_quoted (α := α) (x5_code_node α code).value = x5_code (α := α) code ∧ strip_quotes (α := α) (x5_code_node α code) = code ∧ (x5_code_node α code).children = #[] := by
  unfold x5_code_node x5_code
  by_cases h : is_integer_code (α := α) code = true
  · rw [ite_eq_left h, ite_eq_left h]
    unfold is_integer_code at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Rs.chars, List.all_toArray, List.all_eq_true] at h
    obtain ⟨m, q⟩ := x5_digit_mark h.1 (fun c hc => .inl (h.2 c hc))
    exact ⟨(x5_mark_leaf m q).1, (x5_mark_leaf m q).2, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨x5_escape_q code, x5_strip code, rfl⟩

private theorem x5_version_leaf (v : String) : escape_quoted (α := α) (x5_version_node α v).value = (if is_number_token (α := α) v = true then v else x5_quoted v) ∧
    strip_quotes (α := α) (x5_version_node α v) = v ∧ (x5_version_node α v).children = #[] := by
  unfold x5_version_node
  by_cases h : is_number_token (α := α) v = true
  · rw [ite_eq_left h, ite_eq_left h]
    unfold is_number_token at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Rs.chars, List.all_toArray, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨m, q⟩ := x5_digit_mark h.1 (fun c hc => by have := h.2 c hc; tauto)
    exact ⟨(x5_mark_leaf m q).1, (x5_mark_leaf m q).2, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨x5_escape_q v, x5_strip v, rfl⟩

private theorem x5_eta (t : WktNode) : t = ⟨t.value, t.children⟩ := by cases t; rfl

private theorem x5_id_says (i : Identifier) : X5Says α 2 (x5_id_node α i) (x5_node "ID" (x5_id_kids (α := α) i)) := by
  refine x5_says_node 1 "ID" (x5_mark_word "ID" (by decide)) _ _ (by simp) ?_
  have q := x5_says_leaf (α := α) 1 le_rfl _ _ (x5_escape_q i.code_space)
  have c : X5Says α 1 (x5_code_node α i.code) (x5_code (α := α) i.code) := by
    have := x5_code_leaf (α := α) i.code
    have h := x5_says_leaf (α := α) 1 le_rfl _ _ this.1
    rw [← this.2.2, ← x5_eta] at h
    exact h
  unfold x5_id_kids
  cases i.version with
  | none => exact .cons q (.cons c .nil)
  | some v =>
    have := x5_version_leaf (α := α) v
    have h := x5_says_leaf (α := α) 1 le_rfl _ _ this.1
    rw [← this.2.2, ← x5_eta] at h
    exact .cons q (.cons c (.cons h .nil))

/-- An identifier that WKT can hold: authority, code, and a version that is not the empty text. -/
def X5Plain (i : Identifier) : Prop := i = { code_space := i.code_space, code := i.code, version := i.version, authority_citation := none, uri := none, description := none } ∧ i.version ≠ some ""

private theorem x5_build_id (p : WktParser α) (hp : p.db = none) (i : Identifier) (hi : X5Plain i) (parent : WktNode) (h : ci_eq (α := α) parent.value "CONVERSION" = false) :
    WktParser.build_id p (x5_id_node α i) parent = .ok (i, p) := by
  obtain ⟨cs, code, version, a, b, c⟩ := i
  obtain ⟨hi, hv⟩ := hi
  simp only [Identifier.mk.injEq, true_and] at hi
  obtain ⟨rfl, rfl, rfl⟩ := hi
  have hc := (x5_code_leaf (α := α) code).2.1
  unfold WktParser.build_id x5_id_node
  cases version with
  | none => simp [h, Rs.idx, x5_strip, hc, Identifier.new, pure, Except.pure, bind, Except.bind]
  | some v =>
    have hv' : v ≠ "" := fun e => hv (by rw [e])
    simp [h, Rs.idx, x5_strip, hc, hp, (x5_version_leaf (α := α) v).2, hv', Identifier.new, Identifier.with_version, Id.run, pure, Except.pure, bind, Except.bind]

private theorem x5_no_child (k : String) (kids : List WktNode) (names : Array String) (h : ∀ c ∈ kids, ∀ n ∈ names.toList, ci_eq (α := α) c.value n = false) :
    WktNode.child (α := α) ⟨k, kids.toArray⟩ names = none := by
  unfold WktNode.child
  simp only [List.find?_toArray, List.find?_eq_none]
  intro c hc
  rw [Bool.not_eq_true, ← Array.any_toList, List.any_eq_false]
  intro n hn
  rw [h c hc n hn]; exact Bool.false_ne_true

/-- The words under which the reader looks for the properties of an object. -/
private def x5_words : List String := ["ID", "AUTHORITY", "REMARK", "USAGE", "SCOPE", "AREA", "BBOX", "VERTICALEXTENT", "TIMEEXTENT", "VERSION", "EXTENSION"]

private theorem x5_loop {P E : Type} (p : P) (f : WktNode → P × Array Identifier → Except E (ForInStep (P × Array Identifier))) (l : List WktNode) (ids : List Identifier)
    (h1 : ∀ c ∈ l, ∀ a, f c (p, a) = .ok (.yield (p, a))) (h2 : ∀ i ∈ ids, ∀ a, f (x5_id_node α i) (p, a) = .ok (.yield (p, a.push i))) :
    forIn (l ++ ids.map (x5_id_node α)) (p, #[]) f = .ok (p, ids.toArray) := by
  have second : ∀ (ids : List Identifier) (a : Array Identifier), (∀ i ∈ ids, ∀ a, f (x5_id_node α i) (p, a) = .ok (.yield (p, a.push i))) →
      forIn (ids.map (x5_id_node α)) (p, a) f = .ok (p, a ++ ids.toArray) := by
    intro ids
    induction ids with
    | nil => intro a _; simp [pure, Except.pure]
    | cons i ids ih =>
      intro a h
      rw [List.map_cons, List.forIn_cons, h i (by simp)]
      refine (ih (a.push i) (fun j hj => h j (by simp [hj]))).trans ?_
      rw [show a.push i ++ ids.toArray = a ++ (i :: ids).toArray by apply Array.toList_inj.mp; simp]
  induction l with
  | nil => rw [List.nil_append, second ids #[] h2]; simp
  | cons c l ih =>
    rw [List.cons_append, List.forIn_cons, h1 c (by simp)]
    exact ih (fun d hd => h1 d (by simp [hd]))

private theorem x5_id_size (i : Identifier) : ∃ n, (x5_id_node α i).children.size = n + 2 := by
  obtain ⟨cs, code, version, a, b, c⟩ := i
  cases version with
  | none => exact ⟨0, rfl⟩
  | some v => exact ⟨1, rfl⟩

private theorem x5_properties (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (k : String)
    (hk : ∀ w ∈ ["CONVERSION", "GEOGCS", "GEOCCS", "PROJCS"], ci_eq (α := α) k w = false) (name : String)
    (h1 : Rs.stripSuffix name (Rs.pStr " (deprecated)") = none) (h2 : Rs.find name (Rs.pStr " (EPSG ID ") = none)
    (rest : List WktNode) (hr : ∀ c ∈ rest, ∀ w ∈ x5_words, ci_eq (α := α) c.value w = false) (ids : List Identifier) (hi : ∀ i ∈ ids, X5Plain i) :
    WktParser.properties p ⟨k, (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray⟩ NameInNode.Present =
      .ok ({ name := name, identifiers := ids.toArray, remarks := "", deprecated := false, domains := #[], version := none, extension_proj4 := "" }, p) := by
  have quiet : ∀ c ∈ x5_q name :: rest, ∀ w ∈ x5_words, ci_eq (α := α) c.value w = false := by
    intro c hc w hw
    rcases List.mem_cons.1 hc with rfl | hc
    · refine x5_not_keyword (x5_q_mark name) w ?_
      revert w; decide
    · exact hr c hc w hw
  have away : ∀ w ∈ x5_words, w ≠ "ID" → ∀ c ∈ x5_q name :: (rest ++ ids.map (x5_id_node α)), ci_eq (α := α) c.value w = false := by
    intro w hw nw c hc
    rw [← List.cons_append] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact quiet c hc w hw
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      show Rs.eqIgnoreCase "ID" w = false
      revert w; decide
  have gone : ∀ w ∈ x5_words, w ≠ "ID" → WktNode.child (α := α) ⟨k, (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray⟩ #[w] = none :=
    fun w hw nw => x5_no_child _ _ _ (fun c hc n hn => by rw [show n = w by simpa using hn]; exact away w hw nw c hc)
  have strip := x5_strip (α := α) name
  have ne : (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray.isEmpty = false := by simp
  have first : Rs.idx (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray 0 = x5_q name := rfl
  have g1 := hk "GEOGCS" (by simp)
  have g2 := hk "GEOCCS" (by simp)
  have g3 := hk "PROJCS" (by simp)
  unfold WktParser.properties
  dsimp only
  rw [List.forIn_toArray]
  rw [← List.cons_append, x5_loop (α := α) p _ (x5_q name :: rest) ids]
  · rw [List.cons_append]
    have g4 : WktNode.children_named (α := α) ⟨k, (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray⟩ "USAGE" = #[] := by
      unfold WktNode.children_named
      rw [Array.filter_eq_empty_iff]
      intro c hc
      rw [away "USAGE" (by decide) (by decide) c (by simpa using hc)]; exact Bool.false_ne_true
    simp only [bind, Except.bind, pure, Except.pure, first, strip, ne, h1, h2, g1, g2, g3, g4, he, gone "REMARK" (by decide) (by decide), Bool.false_eq_true, ite_true, ite_false, ite_self, false_and]
    have dom : WktParser.build_domain p ⟨k, (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray⟩ = .ok (none, p) := by
      unfold WktParser.build_domain
      simp [gone "SCOPE" (by decide) (by decide), gone "AREA" (by decide) (by decide), gone "BBOX" (by decide) (by decide), gone "VERTICALEXTENT" (by decide) (by decide),
        gone "TIMEEXTENT" (by decide) (by decide), pure, Except.pure]
    rw [← Array.forIn_toList]
    simp [pure, Except.pure, dom, gone "VERSION" (by decide) (by decide), gone "EXTENSION" (by decide) (by decide)]
  · intro c hc a
    rw [quiet c hc "ID" (by decide), quiet c hc "AUTHORITY" (by decide)]
    simp [pure, Except.pure]
  · intro i hii a
    have e1 : ci_eq (α := α) (x5_id_node α i).value "ID" = true := by show Rs.eqIgnoreCase "ID" "ID" = true; decide
    have e2 : Int.ofNat (x5_id_node α i).children.size ≥ 2 := by
      obtain ⟨n, hn⟩ := x5_id_size (α := α) i
      rw [hn]; simp only [Int.ofNat_eq_natCast]; omega
    have e3 := x5_build_id p hp i (hi i hii) ⟨k, (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray⟩ (hk "CONVERSION" (by simp))
    simp only [e1, true_or, ite_true, e2, List.cons_append, e3]
    rfl

/-- The text written for the number `v` starts with a digit or a minus sign and is read as `x`. -/
def X5Reads (g : WktFormatter α) (v x : α) : Prop :=
  as_f64 (α := α) ⟨format_number v g, #[]⟩ = .ok x ∧ ∃ c t, (format_number v g).toList = c :: t ∧ (Rs.isDigit (Rs.cp c) = true ∨ c = '-')

/-- The text written for the number `v` is read back as `v`: so it is of a finite `f64` that fifteen digits hold. -/
def X5Kept (g : WktFormatter α) (v : α) : Prop := X5Reads g v v

private def x5_num (g : WktFormatter α) (v : α) : WktNode := ⟨format_number v g, #[]⟩

private theorem x5_kept_mark {g : WktFormatter α} {v x : α} (h : X5Reads g v x) : X5Mark (format_number v g) ∧ ∀ t, (format_number v g).toList ≠ '"' :: t := by
  obtain ⟨_, c, t, hc, d⟩ := h
  constructor
  · refine ⟨c, t, hc, ?_⟩
    rcases d with d | rfl
    · simp only [Rs.isDigit, Bool.and_eq_true, decide_eq_true_eq] at d
      simp [Rs.isAlpha, Rs.isUpper, Rs.isLower]; omega
    · decide
  · intro r e
    rw [hc] at e
    obtain ⟨rfl, _⟩ := List.cons.inj e
    revert d; decide

/-- The reader takes a factor that is almost the degree or the US foot for the degree or the US foot. -/
def x5_snap (x : α) : α :=
  if Num.abs (x - (wkt_import.DEGREE_SI : α)) < (wkt_import.REL_UNIT : α) * Num.abs x then (wkt_import.DEGREE_SI : α)
  else if Num.abs (x - (wkt_import.US_FOOT : α)) < (wkt_import.REL_UNIT : α) * Num.abs x then (wkt_import.US_FOOT : α) else x

/-- A unit that WKT 2 can hold: a kind of its own, a factor that the reader finds again from its text (the degree and the
US foot are, though fifteen digits do not hold them), and no code without an authority. -/
structure X5Unit (g : WktFormatter α) (kind : UnitKind) (u : UnitOfMeasure α) : Prop where
  kind : u.kind = kind
  factor : ∃ x, X5Reads g u.factor x ∧ x5_snap x = u.factor
  code : u.code_space = "" → u.code = ""

/-- The unit without its code. -/
def x5_uncoded (u : UnitOfMeasure α) : UnitOfMeasure α := { u with code_space := "", code := "" }

private def x5_unit_node (g : WktFormatter α) (k : String) (u : UnitOfMeasure α) (coded : Prop) [Decidable coded] : WktNode :=
  ⟨k, ([x5_q u.name, x5_num g u.factor] ++ if u.code_space ≠ "" ∧ coded then [x5_id_node α { code_space := u.code_space, code := u.code, version := none, authority_citation := none, uri := none, description := none }] else []).toArray⟩

private theorem x5_build_unit (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (g : WktFormatter α) (kind : UnitKind) (known : kind ≠ .Unknown) (k : String) (u : UnitOfMeasure α) (hu : X5Unit g kind u) (coded : Prop) [Decidable coded] :
    WktParser.build_unit p (x5_unit_node g k u coded) kind = .ok (if coded then u else x5_uncoded u, p) := by
  obtain ⟨name, factor, kind', cs, code⟩ := u
  obtain ⟨rfl, ⟨x, ⟨hf, hm⟩, snap⟩, hc⟩ := hu
  simp only at hf hm snap hc known
  have mark := x5_kept_mark ⟨hf, hm⟩
  have m1 := x5_not_keyword (α := α) (x5_q_mark name) "ID" (by decide)
  have m2 := x5_not_keyword (α := α) (x5_q_mark name) "AUTHORITY" (by decide)
  have m3 := x5_not_keyword (α := α) mark.1 "ID" (by decide)
  have m4 := x5_not_keyword (α := α) mark.1 "AUTHORITY" (by decide)
  unfold x5_snap at snap
  have hcode := (x5_code_leaf (α := α) code).2.1
  have i1 : ci_eq (α := α) "ID" "ID" = true := by show Rs.eqIgnoreCase "ID" "ID" = true; decide
  have known1 : ¬ kind' = UnitKind.Unknown := known
  unfold x5_unit_node
  by_cases c : cs ≠ "" ∧ coded
  · simp only [ite_eq_left c]
    unfold WktParser.build_unit WktNode.child
    simp [Rs.idx, x5_num, hf, m1, m2, m3, m4, x5_id_node, i1, x5_strip, hcode, known1, he, pure, Except.pure, bind, Except.bind, c.2]
    rw [← snap]
    split_ifs <;> rfl
  · simp only [ite_eq_right c]
    unfold WktParser.build_unit WktNode.child
    simp [Rs.idx, x5_num, hf, m1, m2, m3, m4, x5_strip, known1, he, pure, Except.pure, bind, Except.bind]
    have lost : (if coded then (⟨name, factor, kind', cs, code⟩ : UnitOfMeasure α) else x5_uncoded ⟨name, factor, kind', cs, code⟩) = ⟨name, factor, kind', "", ""⟩ := by
      by_cases d : coded
      · have e : cs = "" := by by_contra h; exact c ⟨h, d⟩
        rw [ite_eq_left d, e, hc e]
      · rw [ite_eq_right d]; rfl
    rw [lost, ← snap]
    split_ifs <;> rfl

private theorem x5_child_at (k : String) (before : List WktNode) (c : WktNode) (after : List WktNode) (w : String) (h : ∀ b ∈ before, ci_eq (α := α) b.value w = false) (hc : ci_eq (α := α) c.value w = true) :
    WktNode.child (α := α) ⟨k, (before ++ c :: after).toArray⟩ #[w] = some c := by
  unfold WktNode.child
  simp only [List.find?_toArray, List.any_toArray, List.any_cons, List.any_nil, Bool.or_false]
  rw [List.find?_append, List.find?_eq_none.2 (fun b hb => by rw [h b hb]; exact Bool.false_ne_true), Option.none_or, List.find?_cons, hc]

private theorem x5_build_props (p : WktParser α) (n : WktNode) (q : Props α) (h : WktParser.properties p n NameInNode.Present = .ok (q, p)) : WktParser.build_properties p n = .ok (q, p) := by
  unfold WktParser.build_properties
  dsimp only
  rw [h]
  rfl

/-- What is read of an object that has a name and identifiers. -/
private theorem x5_identified (name : String) (ids : Array Identifier) :
    Props.identified (α := α) { name := name, identifiers := ids, remarks := "", deprecated := false, domains := #[], version := none, extension_proj4 := "" } =
      { Identified.named (α := α) name with identifiers := ids } := by
  unfold Props.identified Identified.named
  rfl

/-- What WKT 2 keeps of an ellipsoid: its name and identifiers, the semi-major axis as it is, and one inverse flattening
(0 for a sphere) in place of a semi-minor axis. The code of the unit goes when the ellipsoid has an identifier. -/
def x5_ellipsoid_kept (p : WktParser α) (e : Ellipsoid α) : Ellipsoid α :=
  { identified := { Identified.named (α := α) (Ellipsoid.name (α := α) e) with identifiers := e.identified.identifiers }
    semi_major := { value := e.semi_major.value, unit := if e.identified.identifiers = #[] then e.semi_major.unit else x5_uncoded e.semi_major.unit }
    inverse_flattening := some (Ellipsoid.inverse_flattening' (α := α) e), semi_minor := none
    body := WktParser.guess_body p (e.semi_major.value * e.semi_major.unit.factor) (Ellipsoid.name (α := α) e) }

/-- A name that the reader gives back as it is: not empty, without the two marks it takes off. -/
structure X5Name (s : String) : Prop where
  some' : s ≠ ""
  live : Rs.stripSuffix s (Rs.pStr " (deprecated)") = none
  plain : Rs.find s (Rs.pStr " (EPSG ID ") = none

/-- An ellipsoid that WKT 2 can hold: a name, identifiers and a unit that it can hold, numbers whose text reads back, a
semi-major axis above zero and the flattening of a real ellipsoid (squared eccentricity from 0 to 1, 1 excluded). -/
structure X5Figure (g : WktFormatter α) (e : Ellipsoid α) : Prop where
  name : X5Name (Ellipsoid.name (α := α) e)
  ids : ∀ i ∈ e.identified.identifiers, X5Plain i
  unit : X5Unit g .Linear e.semi_major.unit
  axis : X5Kept g e.semi_major.value
  shape : X5Kept g (Ellipsoid.inverse_flattening' (α := α) e)
  size : e.semi_major.value * e.semi_major.unit.factor > (0.0 : α)
  round : let f := if Num.eq (Ellipsoid.inverse_flattening' (α := α) e) (0.0 : α) then (0.0 : α) else (1.0 : α) / Ellipsoid.inverse_flattening' (α := α) e
      ¬ (f * ((2.0 : α) - f) < (0.0 : α) ∨ f * ((2.0 : α) - f) ≥ (1.0 : α))

private theorem x5_figure_bare {g : WktFormatter α} {e : Ellipsoid α} (h : X5Figure g e) : X5Figure g (x5_bare e) :=
  ⟨h.name, fun i hi => by simp [x5_bare] at hi, ⟨h.unit.kind, h.unit.factor, fun _ => rfl⟩, h.axis, h.shape, h.size, h.round⟩

private def x5_ellipsoid_node (g : WktFormatter α) (e : Ellipsoid α) : WktNode :=
  ⟨"ELLIPSOID", (x5_q (Ellipsoid.name (α := α) e) :: ([x5_num g e.semi_major.value, x5_num g (Ellipsoid.inverse_flattening' (α := α) e),
      x5_unit_node g "LENGTHUNIT" e.semi_major.unit (e.identified.identifiers = #[])] ++ e.identified.identifiers.toList.map (x5_id_node α))).toArray⟩

private theorem x5_build_ellipsoid (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (g : WktFormatter α) (e : Ellipsoid α) (h : X5Figure g e) :
    WktParser.build_ellipsoid p (x5_ellipsoid_node g e) = .ok (x5_ellipsoid_kept p e, p) := by
  obtain ⟨⟨hn, h1, h2⟩, hi, hu, ha, hf, pos, round⟩ := h
  unfold x5_ellipsoid_node
  have q : ∀ w ∈ "LENGTHUNIT" :: x5_words, (w.toList.head?.map fun c => Rs.isAlpha (Rs.cp (Rs.lowerC c))) = some true := by decide
  have quiet : ∀ b ∈ [x5_q (Ellipsoid.name (α := α) e), x5_num g e.semi_major.value, x5_num g (Ellipsoid.inverse_flattening' (α := α) e)], ∀ w ∈ "LENGTHUNIT" :: x5_words, ci_eq (α := α) b.value w = false := by
    intro b hb w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact x5_not_keyword (x5_q_mark _) w (q w hw)
    · exact x5_not_keyword (x5_kept_mark ha).1 w (q w hw)
    · exact x5_not_keyword (x5_kept_mark hf).1 w (q w hw)
  have props := x5_properties p hp he "ELLIPSOID" (by intro w hw; show Rs.eqIgnoreCase "ELLIPSOID" w = false; revert w; decide) (Ellipsoid.name (α := α) e) h1 h2
    [x5_num g e.semi_major.value, x5_num g (Ellipsoid.inverse_flattening' (α := α) e), x5_unit_node g "LENGTHUNIT" e.semi_major.unit (e.identified.identifiers = #[])]
    (by
      intro c hc w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact quiet _ (by simp) w (by simp [hw])
      · exact quiet _ (by simp) w (by simp [hw])
      · show Rs.eqIgnoreCase "LENGTHUNIT" w = false
        revert w; decide) e.identified.identifiers.toList (fun i h => hi i (by simpa using h))
  have unit := x5_build_unit p hp he g .Linear (by decide) "LENGTHUNIT" e.semi_major.unit hu (e.identified.identifiers = #[])
  have found := x5_child_at (α := α) "ELLIPSOID" [x5_q (Ellipsoid.name (α := α) e), x5_num g e.semi_major.value, x5_num g (Ellipsoid.inverse_flattening' (α := α) e)]
    (x5_unit_node g "LENGTHUNIT" e.semi_major.unit (e.identified.identifiers = #[])) (e.identified.identifiers.toList.map (x5_id_node α)) "LENGTHUNIT"
    (fun b hb => quiet b hb _ (by simp)) (by show Rs.eqIgnoreCase "LENGTHUNIT" "LENGTHUNIT" = true; decide)
  have unit_in : WktParser.unit_in p ⟨"ELLIPSOID", (x5_q (Ellipsoid.name (α := α) e) :: ([x5_num g e.semi_major.value, x5_num g (Ellipsoid.inverse_flattening' (α := α) e),
      x5_unit_node g "LENGTHUNIT" e.semi_major.unit (e.identified.identifiers = #[])] ++ e.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ .Linear =
      .ok (some (if e.identified.identifiers = #[] then e.semi_major.unit else x5_uncoded e.semi_major.unit), p) := by
    unfold WktParser.unit_in
    dsimp only
    rw [← Array.forIn_toList, List.forIn_cons]
    simp only [List.cons_append, List.nil_append] at found ⊢
    simp only [found, unit, bind, Except.bind, pure, Except.pure]
  have not_inf : ¬ (x5_num g (Ellipsoid.inverse_flattening' (α := α) e)).value = "\"inf\"" := fun h => (x5_kept_mark hf).2 _ (by
    show (x5_num g (Ellipsoid.inverse_flattening' (α := α) e)).value.toList = '"' :: "inf\"".toList
    rw [h]; decide)
  have loop : ∀ (l : List WktNode) (f : WktNode → WktParser α → Except FactoryError (ForInStep (WktParser α))), (∀ c ∈ l, f c p = .ok (.yield p)) → forIn l p f = .ok p := by
    intro l f h
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.forIn_cons, h c (by simp)]; exact ih fun d hd => h d (by simp [hd])
  have hn' : (Ellipsoid.name (α := α) e).isEmpty = false := by simpa using hn
  generalize hd : (x5_unit_node g "LENGTHUNIT" e.semi_major.unit (e.identified.identifiers = #[])) = d at props unit_in
  have dv : ci_eq (α := α) d.value "LENGTHUNIT" = true := by rw [← hd]; show Rs.eqIgnoreCase "LENGTHUNIT" "LENGTHUNIT" = true; decide
  unfold WktParser.build_ellipsoid
  have size : ¬ (Int.ofNat (x5_q (Ellipsoid.name (α := α) e) :: ([x5_num g e.semi_major.value, x5_num g (Ellipsoid.inverse_flattening' (α := α) e), d] ++
      e.identified.identifiers.toList.map (x5_id_node α))).toArray.size) < 3 := by simp; omega
  have k1 : (if e.identified.identifiers = #[] then e.semi_major.unit else x5_uncoded e.semi_major.unit).kind = .Linear := by split_ifs <;> exact hu.kind
  have k2 : (if e.identified.identifiers = #[] then e.semi_major.unit else x5_uncoded e.semi_major.unit).factor = e.semi_major.unit.factor := by split_ifs <;> rfl
  have props' := x5_build_props p _ _ props
  generalize ht : (x5_q (Ellipsoid.name (α := α) e) :: ([x5_num g e.semi_major.value, x5_num g (Ellipsoid.inverse_flattening' (α := α) e), d] ++ e.identified.identifiers.toList.map (x5_id_node α))).toArray = kids at *
  have c1 : Rs.idx kids 1 = x5_num g e.semi_major.value := by rw [← ht]; rfl
  have c2 : Rs.idx kids 2 = x5_num g (Ellipsoid.inverse_flattening' (α := α) e) := by rw [← ht]; rfl
  have c3 : Rs.slice kids 3 (Int.ofNat kids.size) = (d :: e.identified.identifiers.toList.map (x5_id_node α)).toArray := by
    rw [← ht]; unfold Rs.slice; apply Array.toList_inj.mp; simp; omega
  have n1 : as_f64 (α := α) (x5_num g e.semi_major.value) = .ok e.semi_major.value := ha.1
  have n2 : as_f64 (α := α) (x5_num g (Ellipsoid.inverse_flattening' (α := α) e)) = .ok (Ellipsoid.inverse_flattening' (α := α) e) := hf.1
  simp only [size, ite_false, unit_in, bind, Except.bind, Option.getD_some, k1, reduceCtorEq, c1, c2, c3, n1, n2, not_inf, props', hn', Bool.false_eq_true, k2]
  rw [List.forIn_toArray, loop]
  · simp only [pos, round, not_true_eq_false, ite_false, Array.toArray_toList, x5_identified]
    rfl
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [dv, pure, Except.pure]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      have : ci_eq (α := α) (x5_id_node α i).value "ID" = true := by show Rs.eqIgnoreCase "ID" "ID" = true; decide
      simp [this, pure, Except.pure]

/-- A writer of WKT 2 on one line. -/
def x5_writer (α : Type) [Num α] (year : Bool) : WktFormatter α :=
  WktFormatter.set_lines (WktFormatter.create (if year then .Wkt2_2019 else .Wkt2_2015)) .Single |>.1

private theorem x5_writer_two (year : Bool) : X5Two (x5_writer α year) := by
  cases year <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem x5_writer_has (year : Bool) : x5_has (x5_writer α year) = false := by cases year <;> rfl

private theorem x5_start_whole (year : Bool) (k : String) (hk : k ≠ "") (ids : Array Identifier) :
    WktFormatter.start_node (x5_writer α year) k (node_from_ids (α := α) ids) = x5_in (x5_up (x5_writer α year) #[] (!x5_has (x5_writer α year)) (!ids.isEmpty)) (k ++ "[") [] := by
  rw [x5_start_top _ (x5_writer_two year) (by cases year <;> rfl) (by cases year <;> rfl) (by cases year <;> rfl) k hk, x5_own]
  cases year <;> rfl

private theorem x5_unit_says (g : WktFormatter α) (k : String) (hk : k.toList.head? ≠ some '"') (u : UnitOfMeasure α) {x : α} (h : X5Reads g u.factor x) (coded : Prop) [Decidable coded] :
    X5Says α 3 (x5_unit_node g k u coded) (x5_node k ([x5_quoted u.name, format_number u.factor g] ++ if u.code_space ≠ "" ∧ coded then [x5_node "ID" [x5_quoted u.code_space, x5_code (α := α) u.code]] else [])) := by
  refine x5_says_node 2 k (x5_mark_word k hk) _ _ (by simp) ?_
  have m := x5_kept_mark h
  refine .cons (x5_says_leaf 2 (by omega) _ _ (x5_escape_q u.name)) (.cons (x5_says_leaf 2 (by omega) _ _ (x5_mark_leaf m.1 m.2).1) ?_)
  split_ifs
  · exact .cons (x5_id_says _) .nil
  · exact .nil

private theorem x5_ids_say (ids : List Identifier) : List.Forall₂ (X5Says α 3) (ids.map (x5_id_node α)) (ids.map fun i => x5_node "ID" (x5_id_kids (α := α) i)) := by
  induction ids with
  | nil => exact .nil
  | cons i ids ih => exact .cons (fun m hm => x5_id_says i m (by omega)) ih

private theorem x5_ellipsoid_says (g : WktFormatter α) (e : Ellipsoid α) (h : X5Figure g e) : X5Says α 4 (x5_ellipsoid_node g e) (x5_node "ELLIPSOID" (x5_ellipsoid_kids g e)) := by
  refine x5_says_node 3 "ELLIPSOID" (x5_mark_word _ (by decide)) _ _ (by simp) ?_
  have ma := x5_kept_mark h.axis
  have mf := x5_kept_mark h.shape
  exact .cons (x5_says_leaf 3 (by omega) _ _ (x5_escape_q _)) (.cons (x5_says_leaf 3 (by omega) _ _ (x5_mark_leaf ma.1 ma.2).1)
    (.cons (x5_says_leaf 3 (by omega) _ _ (x5_mark_leaf mf.1 mf.2).1) (.cons (x5_unit_says _ _ (by decide) _ h.unit.factor.choose_spec.1 _) (x5_ids_say _))))

/-- An ellipsoid written in WKT 2 on one line reads back: the text is that of a tree from which the reader makes an
ellipsoid with the same name, the same identifiers, the same semi-major axis in the same unit and the same inverse
flattening. For an ellipsoid that WKT 2 can hold; no database, no ESRI text. -/
theorem x5_ellipsoid_reads_back (year : Bool) (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (e : Ellipsoid α) (h : X5Figure (x5_writer α year) e) :
    ∃ tree, (export_ellipsoid e (x5_writer α year)).result = WktNode.to_wkt (α := α) tree ∧ WktParser.build_ellipsoid p tree = .ok (x5_ellipsoid_kept p e, p) := by
  refine ⟨_, ?_, x5_build_ellipsoid p hp he _ e h⟩
  have level : (x5_writer α year).indent_level = 0 := by cases year <;> rfl
  rw [x5_export_ellipsoid _ (x5_writer_two year) (by rw [level]) (by cases year <;> rfl) #[] "ELLIPSOID[" e h.name.some' (by rw [h.unit.kind]; decide) _ (x5_writer_two year).two
    (x5_start_whole year "ELLIPSOID" (by decide) _), x5_end, x5_writer_has]
  exact (x5_says_top 4 (by omega) _ _ (x5_ellipsoid_says _ e h)).symm

/-- The ellipsoid read has the size and the shape of the one written, and a second trip changes nothing. -/
theorem x5_ellipsoid_same_figure (p : WktParser α) (e : Ellipsoid α) :
    Measure.si_value (α := α) (x5_ellipsoid_kept p e).semi_major = Measure.si_value (α := α) e.semi_major ∧
    Ellipsoid.inverse_flattening' (α := α) (x5_ellipsoid_kept p e) = Ellipsoid.inverse_flattening' (α := α) e ∧
    x5_ellipsoid_kept p (x5_ellipsoid_kept p e) = x5_ellipsoid_kept p e := by
  have f : (x5_ellipsoid_kept p e).semi_major.unit.factor = e.semi_major.unit.factor := by unfold x5_ellipsoid_kept x5_uncoded; dsimp only; split_ifs <;> rfl
  refine ⟨?_, rfl, ?_⟩
  · unfold Measure.si_value; rw [f]; rfl
  · have same : (x5_ellipsoid_kept p (x5_ellipsoid_kept p e)).semi_major = (x5_ellipsoid_kept p e).semi_major := by
      show Measure.mk e.semi_major.value (if e.identified.identifiers = #[] then (if e.identified.identifiers = #[] then e.semi_major.unit else x5_uncoded e.semi_major.unit)
        else x5_uncoded (if e.identified.identifiers = #[] then e.semi_major.unit else x5_uncoded e.semi_major.unit)) = Measure.mk _ (if _ then _ else _)
      by_cases h : e.identified.identifiers = #[]
      · simp only [h, ite_true]
      · simp only [h, ite_false, x5_uncoded]
    have body : (x5_ellipsoid_kept p (x5_ellipsoid_kept p e)).body = (x5_ellipsoid_kept p e).body := by
      show WktParser.guess_body p (e.semi_major.value * (x5_ellipsoid_kept p e).semi_major.unit.factor) _ = _
      rw [f]; rfl
    calc x5_ellipsoid_kept p (x5_ellipsoid_kept p e)
        = ⟨(x5_ellipsoid_kept p e).identified, (x5_ellipsoid_kept p (x5_ellipsoid_kept p e)).semi_major, (x5_ellipsoid_kept p e).inverse_flattening, none, (x5_ellipsoid_kept p (x5_ellipsoid_kept p e)).body⟩ := rfl
      _ = x5_ellipsoid_kept p e := by rw [same, body]; rfl

/-- What WKT 2 keeps of a prime meridian: its name, its identifiers and its longitude in the same unit. The code of the
unit goes when the meridian has an identifier. -/
def x5_meridian_kept (m : PrimeMeridian α) : PrimeMeridian α :=
  { identified := { Identified.named (α := α) (PrimeMeridian.name (α := α) m) with identifiers := m.identified.identifiers }
    longitude := { value := m.longitude.value, unit := if m.identified.identifiers = #[] then m.longitude.unit else x5_uncoded m.longitude.unit } }

private theorem x5_build_meridian (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (g : WktFormatter α) (m : PrimeMeridian α)
    (h1 : Rs.stripSuffix (PrimeMeridian.name (α := α) m) (Rs.pStr " (deprecated)") = none) (h2 : Rs.find (PrimeMeridian.name (α := α) m) (Rs.pStr " (EPSG ID ") = none)
    (h3 : PrimeMeridian.name (α := α) m ≠ "Paris") (h4 : dms_prime_meridian (α := α) (PrimeMeridian.name (α := α) m) = none)
    (hi : ∀ i ∈ m.identified.identifiers, X5Plain i) (hu : X5Unit g .Angular m.longitude.unit) (hun : m.longitude.unit.name ≠ "") (ha : X5Kept g m.longitude.value) (default_unit : UnitOfMeasure α) :
    WktParser.build_prime_meridian p ⟨"PRIMEM", (x5_q (PrimeMeridian.name (α := α) m) :: ([x5_num g m.longitude.value,
      x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])] ++ m.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ default_unit = .ok (x5_meridian_kept m, p) := by
  have q : ∀ w ∈ "LENGTHUNIT" :: "ANGLEUNIT" :: x5_words, (w.toList.head?.map fun c => Rs.isAlpha (Rs.cp (Rs.lowerC c))) = some true := by decide
  have quiet : ∀ b ∈ [x5_q (PrimeMeridian.name (α := α) m), x5_num g m.longitude.value], ∀ w ∈ "LENGTHUNIT" :: "ANGLEUNIT" :: x5_words, ci_eq (α := α) b.value w = false := by
    intro b hb w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact x5_not_keyword (x5_q_mark _) w (q w hw)
    · exact x5_not_keyword (x5_kept_mark ha).1 w (q w hw)
  have props := x5_build_props p _ _ (x5_properties p hp he "PRIMEM" (by intro w hw; show Rs.eqIgnoreCase "PRIMEM" w = false; revert w; decide) (PrimeMeridian.name (α := α) m) h1 h2
    [x5_num g m.longitude.value, x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])]
    (by
      intro c hc w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact quiet _ (by simp) w (by simp [hw])
      · show Rs.eqIgnoreCase "ANGLEUNIT" w = false
        revert w; decide) m.identified.identifiers.toList (fun i h => hi i (by simpa using h)))
  have unit := x5_build_unit p hp he g .Angular (by decide) "ANGLEUNIT" m.longitude.unit hu (m.identified.identifiers = #[])
  have found := x5_child_at (α := α) "PRIMEM" [x5_q (PrimeMeridian.name (α := α) m), x5_num g m.longitude.value]
    (x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])) (m.identified.identifiers.toList.map (x5_id_node α)) "ANGLEUNIT"
    (fun b hb => quiet b hb _ (by simp)) (by show Rs.eqIgnoreCase "ANGLEUNIT" "ANGLEUNIT" = true; decide)
  have missing : WktNode.child (α := α) ⟨"PRIMEM", (x5_q (PrimeMeridian.name (α := α) m) :: ([x5_num g m.longitude.value,
      x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])] ++ m.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ #["LENGTHUNIT"] = none := by
    refine x5_no_child _ _ _ (fun c hc n hn => ?_)
    rw [show n = "LENGTHUNIT" by simpa using hn]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | rfl | rfl | ⟨i, _, rfl⟩
    · exact quiet _ (by simp) _ (by simp)
    · exact quiet _ (by simp) _ (by simp)
    · show Rs.eqIgnoreCase "ANGLEUNIT" "LENGTHUNIT" = false; decide
    · show Rs.eqIgnoreCase "ID" "LENGTHUNIT" = false; decide
  have unit_in : WktParser.unit_in p ⟨"PRIMEM", (x5_q (PrimeMeridian.name (α := α) m) :: ([x5_num g m.longitude.value,
      x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])] ++ m.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ .Angular =
      .ok (some (if m.identified.identifiers = #[] then m.longitude.unit else x5_uncoded m.longitude.unit), p) := by
    unfold WktParser.unit_in
    dsimp only
    rw [← Array.forIn_toList, List.forIn_cons]
    simp only [List.cons_append, List.nil_append] at found missing ⊢
    simp only [missing, bind, Except.bind, pure, Except.pure]
    rw [List.forIn_cons]
    simp only [found, unit, bind, Except.bind, pure, Except.pure]
  have k1 : (if m.identified.identifiers = #[] then m.longitude.unit else x5_uncoded m.longitude.unit).kind = .Angular := by split_ifs <;> exact hu.kind
  have k2 : (if m.identified.identifiers = #[] then m.longitude.unit else x5_uncoded m.longitude.unit).name.isEmpty = false := by split_ifs <;> simpa [x5_uncoded] using hun
  have strip := x5_strip (α := α) (PrimeMeridian.name (α := α) m)
  have n1 : as_f64 (α := α) (x5_num g m.longitude.value) = .ok m.longitude.value := ha.1
  unfold WktParser.build_prime_meridian
  have size : ¬ (Int.ofNat (x5_q (PrimeMeridian.name (α := α) m) :: ([x5_num g m.longitude.value, x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])] ++
      m.identified.identifiers.toList.map (x5_id_node α))).toArray.size) < 2 := by simp; omega
  generalize ht : (x5_q (PrimeMeridian.name (α := α) m) :: ([x5_num g m.longitude.value, x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])] ++
      m.identified.identifiers.toList.map (x5_id_node α))).toArray = kids at *
  have c0 : Rs.idx kids 0 = x5_q (PrimeMeridian.name (α := α) m) := by rw [← ht]; rfl
  have c1 : Rs.idx kids 1 = x5_num g m.longitude.value := by rw [← ht]; rfl
  simp only [size, ite_false, unit_in, bind, Except.bind, Option.getD_some, k1, reduceCtorEq, false_or, c0, c1, n1, strip, props, k2, Bool.false_eq_true, h3, h4, false_and, he, pure, Except.pure,
    Array.toArray_toList]
  rfl

/-- A prime meridian written in WKT 2 on one line reads back: same name, same identifiers, same longitude in the same
unit, whatever unit the text around gives by default. Same conditions as for an ellipsoid; not for Paris and the
meridians whose longitude the reader corrects by their name. -/
theorem x5_meridian_reads_back (year : Bool) (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (m : PrimeMeridian α) (hn : PrimeMeridian.name (α := α) m ≠ "")
    (h1 : Rs.stripSuffix (PrimeMeridian.name (α := α) m) (Rs.pStr " (deprecated)") = none) (h2 : Rs.find (PrimeMeridian.name (α := α) m) (Rs.pStr " (EPSG ID ") = none)
    (h3 : PrimeMeridian.name (α := α) m ≠ "Paris") (h4 : dms_prime_meridian (α := α) (PrimeMeridian.name (α := α) m) = none)
    (hi : ∀ i ∈ m.identified.identifiers, X5Plain i) (hu : X5Unit (x5_writer α year) .Angular m.longitude.unit) (hun : m.longitude.unit.name ≠ "")
    (ha : X5Kept (x5_writer α year) m.longitude.value) (default_unit : UnitOfMeasure α) :
    ∃ tree, (export_prime_meridian m (x5_writer α year)).result = WktNode.to_wkt (α := α) tree ∧ WktParser.build_prime_meridian p tree default_unit = .ok (x5_meridian_kept m, p) := by
  refine ⟨_, ?_, x5_build_meridian p hp he _ m h1 h2 h3 h4 hi hu hun ha default_unit⟩
  have level : (x5_writer α year).indent_level = 0 := by cases year <;> rfl
  rw [x5_export_meridian _ (x5_writer_two year) (by rw [level]) (by cases year <;> rfl) #[] "PRIMEM[" m hn (by rw [hu.kind]; decide) _ (x5_writer_two year)
    (x5_start_whole year "PRIMEM" (by decide) _), x5_end, x5_writer_has]
  symm
  refine x5_says_top 4 (by omega) _ _ (x5_says_node 3 "PRIMEM" (x5_mark_word _ (by decide)) _ _ (by simp) ?_)
  have ma := x5_kept_mark ha
  exact .cons (x5_says_leaf 3 (by omega) _ _ (x5_escape_q _)) (.cons (x5_says_leaf 3 (by omega) _ _ (x5_mark_leaf ma.1 ma.2).1)
    (.cons (x5_unit_says _ _ (by decide) _ hu.factor.choose_spec.1 _) (x5_ids_say _)))

/-! ## The datum -/

private theorem x5_child_of (k : String) (before : List WktNode) (c : WktNode) (after : List WktNode) (names : Array String)
    (h : ∀ b ∈ before, ∀ n ∈ names.toList, ci_eq (α := α) b.value n = false) (hc : ∃ n ∈ names.toList, ci_eq (α := α) c.value n = true) :
    WktNode.child (α := α) ⟨k, (before ++ c :: after).toArray⟩ names = some c := by
  unfold WktNode.child
  have c' : (names.any fun name => ci_eq (α := α) c.value name) = true := by
    rw [← Array.any_toList, List.any_eq_true]; exact hc
  simp only [List.find?_toArray]
  rw [List.find?_append, List.find?_eq_none.2 (fun b hb => by
    rw [Bool.not_eq_true, ← Array.any_toList, List.any_eq_false]
    intro n hn; rw [h b hb n hn]; exact Bool.false_ne_true), Option.none_or, List.find?_cons, c']

private def x5_leaf_node (k : String) (leaf : WktNode) : WktNode := ⟨k, #[leaf]⟩

private def x5_datum_nodes (g : WktFormatter α) (d : GeodeticReferenceFrame α) : List WktNode :=
  (match d.identified.anchor with | some a => [x5_leaf_node "ANCHOR" (x5_q a)] | none => []) ++
    (match d.identified.anchor_epoch with | some v => if g.keywords_2019 = true then [x5_leaf_node "ANCHOREPOCH" (x5_num g v)] else [] | none => [])

private def x5_datum_node (g : WktFormatter α) (d : GeodeticReferenceFrame α) : WktNode :=
  ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid) :: x5_datum_nodes g d) ++
    d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩

/-- A datum that WKT 2 can hold: its name is none of those that the reader takes for another (the ensembles, WGS_1984
and the names in D_ of ESRI), its epoch of anchor reads back, it does not move. -/
structure X5Datum (g : WktFormatter α) (d : GeodeticReferenceFrame α) : Prop where
  name : X5Name d.identified.name
  own : d.identified.name ≠ "WGS_1984" ∧ former_datum_name (α := α) d.identified.name = none ∧ Rs.startsWith d.identified.name (Rs.pStr "D_") = false
  ids : ∀ i ∈ d.identified.identifiers, X5Plain i
  ellipsoid : X5Figure g d.ellipsoid
  epoch : ∀ v, d.identified.anchor_epoch = some v → X5Kept g v
  still : d.frame_epoch = none

/-- What WKT 2 keeps of a datum: its name, its identifiers, its anchor (the epoch in the 2019 edition only) and its
ellipsoid, whose codes go when the datum has an identifier. The prime meridian is written beside it. -/
def x5_datum_kept (p : WktParser α) (recent : Bool) (d : GeodeticReferenceFrame α) (meridian : PrimeMeridian α) : GeodeticReferenceFrame α :=
  { identified := { Identified.named (α := α) d.identified.name with
      identifiers := d.identified.identifiers, anchor := d.identified.anchor, anchor_epoch := if recent = true then d.identified.anchor_epoch else none }
    ellipsoid := x5_ellipsoid_kept p (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid)
    prime_meridian := meridian, frame_epoch := none, deformation_model := none }

private theorem x5_build_datum (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (g : WktFormatter α) (d : GeodeticReferenceFrame α) (h : X5Datum g d) (meridian : PrimeMeridian α)
    (earth : (x5_ellipsoid_kept p d.ellipsoid).body = "Earth" ∨ PrimeMeridian.name (α := α) meridian ≠ "Greenwich") :
    WktParser.build_geodetic_datum p (x5_datum_node g d) meridian none = .ok (WktObject.GeodeticDatum (x5_datum_kept p g.keywords_2019 d meridian), p) := by
  obtain ⟨⟨hn, h1, h2⟩, ⟨n1, n2, n3⟩, hi, hell, hep, still⟩ := h
  have fig : X5Figure g (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid) := by
    split_ifs
    · exact hell
    · exact x5_figure_bare hell
  have body : (x5_ellipsoid_kept p (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid)).body = (x5_ellipsoid_kept p d.ellipsoid).body := by split_ifs <;> rfl
  have ell := x5_build_ellipsoid p hp he g _ fig
  have value : (x5_ellipsoid_node g (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid)).value = "ELLIPSOID" := rfl
  unfold x5_datum_node x5_datum_kept
  generalize (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid) = e at *
  have extra : ∀ c ∈ x5_datum_nodes g d, c.value = "ANCHOR" ∨ c.value = "ANCHOREPOCH" := by
    unfold x5_datum_nodes
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · split at hc
      · rw [List.mem_singleton.1 hc]; exact .inl rfl
      · cases hc
    · split at hc
      · split_ifs at hc
        · rw [List.mem_singleton.1 hc]; exact .inr rfl
        · cases hc
      · cases hc
  have q : ∀ w ∈ ["ELLIPSOID", "SPHEROID", "ANCHOR", "ANCHOREPOCH", "TOWGS84"] ++ x5_words, (w.toList.head?.map fun c => Rs.isAlpha (Rs.cp (Rs.lowerC c))) = some true := by decide
  have quiet : ∀ w ∈ ["ELLIPSOID", "SPHEROID", "ANCHOR", "ANCHOREPOCH", "TOWGS84"] ++ x5_words, ci_eq (α := α) (x5_q d.identified.name).value w = false :=
    fun w hw => x5_not_keyword (x5_q_mark _) w (q w hw)
  have props := x5_build_props p _ _ (x5_properties p hp he "DATUM" (by intro w hw; show Rs.eqIgnoreCase "DATUM" w = false; revert w; decide) d.identified.name h1 h2
    (x5_ellipsoid_node g e :: x5_datum_nodes g d)
    (by
      intro c hc w hw
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [value]; show Rs.eqIgnoreCase "ELLIPSOID" w = false; revert w; decide
      · rcases extra c hc with v | v <;> rw [v]
        · show Rs.eqIgnoreCase "ANCHOR" w = false; revert w; decide
        · show Rs.eqIgnoreCase "ANCHOREPOCH" w = false; revert w; decide) d.identified.identifiers.toList (fun i h => hi i (by simpa using h)))
  have other : ∀ (w : String), w ∈ ["TOWGS84", "EXTENSION", "ANCHOR", "ANCHOREPOCH"] → (∀ c ∈ x5_datum_nodes g d, ci_eq (α := α) c.value w = false) →
      WktNode.child (α := α) ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ #[w] = none := by
    intro w hw hx
    refine x5_no_child _ _ _ (fun c hc n hn => ?_)
    rw [show n = w by simpa using hn]
    rcases List.mem_cons.1 hc with rfl | hc
    · refine quiet w ?_
      clear hx hn
      revert w; decide
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · rw [value]; show Rs.eqIgnoreCase "ELLIPSOID" w = false; clear hx hc hn; revert w; decide
      · exact hx c hc
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      show Rs.eqIgnoreCase "ID" w = false; clear hx hc hn; revert w; decide
  have no : ∀ w ∈ ["TOWGS84", "EXTENSION"], ∀ c ∈ x5_datum_nodes g d, ci_eq (α := α) c.value w = false := by
    intro w hw c hc
    rcases extra c hc with v | v <;> rw [v]
    · show Rs.eqIgnoreCase "ANCHOR" w = false; revert w; decide
    · show Rs.eqIgnoreCase "ANCHOREPOCH" w = false; revert w; decide
  have no1 := other "TOWGS84" (by simp) (no _ (by simp))
  have no2 := other "EXTENSION" (by simp) (no _ (by simp))
  have found : WktNode.child (α := α) ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩
      #["ELLIPSOID", "SPHEROID"] = some (x5_ellipsoid_node g e) := by
    refine x5_child_of "DATUM" [x5_q d.identified.name] _ _ _ (fun b hb n hn => ?_) ⟨"ELLIPSOID", by simp, ?_⟩
    · rw [List.mem_singleton.1 hb]
      refine quiet n ?_
      revert n; decide
    · rw [value]; show Rs.eqIgnoreCase "ELLIPSOID" "ELLIPSOID" = true; decide
  have w1 : ci_eq (α := α) "ANCHOR" "ANCHOR" = true := by show Rs.eqIgnoreCase _ _ = true; decide
  have w2 : ci_eq (α := α) "ANCHOR" "ANCHOREPOCH" = false := by show Rs.eqIgnoreCase _ _ = false; decide
  have w3 : ci_eq (α := α) "ANCHOREPOCH" "ANCHOREPOCH" = true := by show Rs.eqIgnoreCase _ _ = true; decide
  have w4 : ci_eq (α := α) "ANCHOREPOCH" "ANCHOR" = false := by show Rs.eqIgnoreCase _ _ = false; decide
  have w5 : ∀ w ∈ ["ANCHOR", "ANCHOREPOCH"], ci_eq (α := α) (x5_ellipsoid_node g e).value w = false := by
    intro w hw; rw [value]; show Rs.eqIgnoreCase "ELLIPSOID" w = false; revert w; decide
  have anchor : WktParser.anchor_of p ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ =
      .ok (d.identified.anchor, p) := by
    unfold WktParser.anchor_of
    cases ha : d.identified.anchor with
    | none =>
      rw [other "ANCHOR" (by simp) (by
        intro c hc
        unfold x5_datum_nodes at hc
        rw [ha] at hc
        simp only [List.nil_append] at hc
        split at hc
        · split_ifs at hc
          · rw [List.mem_singleton.1 hc]; exact w4
          · cases hc
        · cases hc)]
      rfl
    | some a =>
      have : WktNode.child (α := α) ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ #["ANCHOR"] =
          some (x5_leaf_node "ANCHOR" (x5_q a)) := by
        unfold x5_datum_nodes
        rw [ha]
        refine x5_child_of "DATUM" [x5_q d.identified.name, x5_ellipsoid_node g e] _ _ _ (fun b hb n hn => ?_) ⟨"ANCHOR", by simp, w1⟩
        rw [show n = "ANCHOR" by simpa using hn]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact quiet _ (by simp)
        · exact w5 _ (by simp)
      rw [this]
      simp [x5_leaf_node, Rs.idx, x5_strip, pure, Except.pure]
  have epoch : WktParser.anchor_epoch_of p ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ =
      .ok (if g.keywords_2019 = true then d.identified.anchor_epoch else none, p) := by
    unfold WktParser.anchor_epoch_of
    have missing : (d.identified.anchor_epoch = none ∨ ¬ g.keywords_2019 = true) →
        WktNode.child (α := α) ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ #["ANCHOREPOCH"] = none := by
      intro hh
      refine other "ANCHOREPOCH" (by simp) (fun c hc => ?_)
      unfold x5_datum_nodes at hc
      rcases List.mem_append.1 hc with hc | hc
      · split at hc
        · rw [List.mem_singleton.1 hc]; exact w2
        · cases hc
      · split at hc
        · rename_i v hv
          rcases hh with hh | hh
          · rw [hh] at hv; cases hv
          · rw [ite_eq_right hh] at hc; cases hc
        · cases hc
    cases ha : d.identified.anchor_epoch with
    | none => rw [missing (.inl ha), ite_self]; rfl
    | some v =>
      by_cases k : g.keywords_2019 = true
      · have : WktNode.child (α := α) ⟨"DATUM", (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray⟩ #["ANCHOREPOCH"] =
            some (x5_leaf_node "ANCHOREPOCH" (x5_num g v)) := by
          have split : x5_datum_nodes g d = (match d.identified.anchor with | some a => [x5_leaf_node "ANCHOR" (x5_q a)] | none => []) ++ [x5_leaf_node "ANCHOREPOCH" (x5_num g v)] := by
            unfold x5_datum_nodes; rw [ha]; simp only [k, ite_true]
          have shape : ∀ (a b : WktNode) (l : List WktNode) (c : WktNode) (r : List WktNode), a :: ((b :: (l ++ [c])) ++ r) = (a :: b :: l) ++ c :: r := by intros; simp
          rw [split, shape]
          refine x5_child_of "DATUM" _ _ _ _ (fun b hb n hn => ?_) ⟨"ANCHOREPOCH", by simp, w3⟩
          rw [show n = "ANCHOREPOCH" by simpa using hn]
          simp only [List.mem_cons, List.mem_append] at hb
          rcases hb with rfl | rfl | hb
          · exact quiet _ (by simp)
          · exact w5 _ (by simp)
          · split at hb
            · rw [List.mem_singleton.1 hb]; exact w2
            · cases hb
        have num : as_f64 (α := α) (x5_num g v) = .ok v := (hep v ha).1
        rw [this, ite_eq_left k]
        simp [x5_leaf_node, Rs.idx, num, pure, Except.pure, Except.map, bind, Except.bind]
      · rw [missing (.inr k), ite_eq_right k]; rfl
  generalize ht : (x5_q d.identified.name :: ((x5_ellipsoid_node g e :: x5_datum_nodes g d) ++ d.identified.identifiers.toList.map (x5_id_node α))).toArray = kids at *
  have c0 : Rs.idx kids 0 = x5_q d.identified.name := by rw [← ht]; rfl
  unfold WktParser.build_geodetic_datum
  have towgs : WktParser.read_towgs84 p ⟨"DATUM", kids⟩ = .ok p := by unfold WktParser.read_towgs84; rw [no1]; rfl
  have strip := x5_strip (α := α) d.identified.name
  have still' : ¬ ((x5_ellipsoid_kept p e).body ≠ "Earth" ∧ PrimeMeridian.name (α := α) meridian = "Greenwich") := by rw [body]; tauto
  simp only [found, props, bind, Except.bind, c0, strip, n1, n2, n3, he, hp, Bool.false_eq_true, Bool.or_self, ite_false, or_self, and_false, ell, Ellipsoid.celestial_body, still', towgs, no2, anchor, epoch,
    Array.toArray_toList, x5_identified, pure, Except.pure, ite_self, Option.filter_none, not_false_eq_true]

private theorem x5_datum_says (g : WktFormatter α) (has : x5_has g = false) (d : GeodeticReferenceFrame α) (h : X5Datum g d) : X5Says α 5 (x5_datum_node g d) (x5_node "DATUM" (x5_datum_kids g d)) := by
  have e : (if (!d.identified.identifiers.isEmpty || x5_has g) = true then x5_bare d.ellipsoid else d.ellipsoid) = (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid) := by
    rw [has]; by_cases c : d.identified.identifiers = #[] <;> simp [c]
  unfold x5_datum_kids x5_datum_node
  rw [e, has]
  have fig : X5Figure g (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid) := by
    split_ifs
    · exact h.ellipsoid
    · exact x5_figure_bare h.ellipsoid
  refine x5_says_node 4 "DATUM" (x5_mark_word _ (by decide)) _ _ (by simp) ?_
  have more : List.Forall₂ (X5Says α 4) (x5_datum_nodes g d) ((match d.identified.anchor with | some a => [x5_node "ANCHOR" [x5_quoted a]] | none => []) ++
      (match d.identified.anchor_epoch with | some v => if g.keywords_2019 = true then [x5_node "ANCHOREPOCH" [format_number v g]] else [] | none => [])) := by
    unfold x5_datum_nodes
    refine List.rel_append ?_ ?_
    · split
      · exact .cons (x5_says_node 3 "ANCHOR" (x5_mark_word _ (by decide)) [_] _ (by simp) (.cons (x5_says_leaf 3 (by omega) _ _ (x5_escape_q _)) .nil)) .nil
      · exact .nil
    · split
      · rename_i v hv
        have m := x5_kept_mark (h.epoch v hv)
        split_ifs
        · exact .cons (x5_says_node 3 "ANCHOREPOCH" (x5_mark_word _ (by decide)) [_] _ (by simp) (.cons (x5_says_leaf 3 (by omega) _ _ (x5_mark_leaf m.1 m.2).1) .nil)) .nil
        · exact .nil
      · exact .nil
  have ids : List.Forall₂ (X5Says α 4) (d.identified.identifiers.toList.map (x5_id_node α)) (d.identified.identifiers.toList.map fun i => x5_node "ID" (x5_id_kids (α := α) i)) :=
    (x5_ids_say _).imp fun _ _ h m hm => h m (by omega)
  have all := List.rel_append (List.Forall₂.cons (x5_says_leaf 4 (by omega) _ _ (x5_escape_q (α := α) d.identified.name)) (.cons (x5_ellipsoid_says g _ fig) more)) ids
  have shape : ∀ (a b : String) (A B C : List String), [a, b] ++ A ++ B ++ (if false = true then [] else C) = (a :: b :: (A ++ B)) ++ C := by intros; simp
  rw [shape]
  exact all

/-- A geodetic datum written in WKT 2 on one line reads back: the text is that of a tree from which the reader makes,
with the prime meridian given beside it, a datum of the same name, identifiers and anchor on the same ellipsoid. For a
datum that WKT 2 can hold and that does not move; on another body than the Earth the meridian is not Greenwich. -/
theorem x5_datum_reads_back (year : Bool) (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (d : GeodeticReferenceFrame α) (h : X5Datum (x5_writer α year) d) (meridian : PrimeMeridian α)
    (earth : (x5_ellipsoid_kept p d.ellipsoid).body = "Earth" ∨ PrimeMeridian.name (α := α) meridian ≠ "Greenwich") :
    ∃ tree, (export_geodetic_datum d (x5_writer α year)).result = WktNode.to_wkt (α := α) tree ∧
      WktParser.build_geodetic_datum p tree meridian none = .ok (WktObject.GeodeticDatum (x5_datum_kept p year d meridian), p) := by
  have edition : (x5_writer α year).keywords_2019 = year := by cases year <;> rfl
  have read := x5_build_datum p hp he _ d h meridian earth
  rw [edition] at read
  refine ⟨_, ?_, read⟩
  have level : (x5_writer α year).indent_level = 0 := by cases year <;> rfl
  rw [x5_export_datum _ (x5_writer_two year) (by rw [level]) (by cases year <;> rfl) #[] "DATUM[" d h.name.some' h.still h.ellipsoid.name.some' (by rw [h.ellipsoid.unit.kind]; decide) _ (x5_writer_two year).two
    (x5_start_whole year "DATUM" (by decide) _), x5_end]
  exact (x5_says_top 5 (by omega) _ _ (x5_datum_says _ (x5_writer_has year) d h)).symm

/-! ## The coordinate system of a geographic CRS -/

/-- What an axis of a geographic CRS measures. -/
inductive X5Slot | latitude | longitude | height
  deriving DecidableEq

/-- The axis of the standard for a latitude, a longitude or a height above the ellipsoid, with its unit. -/
def x5_axis (a : X5Slot × UnitOfMeasure α) : Axis α :=
  match a.1 with
  | .latitude => { name := "Latitude", abbreviation := "lat", direction := "north", unit := a.2, meridian := none, minimum := none, maximum := none, range_meaning := none }
  | .longitude => { name := "Longitude", abbreviation := "lon", direction := "east", unit := a.2, meridian := none, minimum := none, maximum := none, range_meaning := none }
  | .height => { name := "Ellipsoidal height", abbreviation := "h", direction := "up", unit := a.2, meridian := none, minimum := none, maximum := none, range_meaning := none }

private def x5_axis_words (hide : Bool) : X5Slot → String × String × String
  | .latitude => ("latitude", "north", "ANGLEUNIT")
  | .longitude => ("longitude", "east", "ANGLEUNIT")
  | .height => (if hide then "ellipsoidal height" else "ellipsoidal height (h)", "up", "LENGTHUNIT")

private def x5_axis_kids (g : WktFormatter α) (hide : Bool) (order : ℤ) (a : X5Slot × UnitOfMeasure α) : List String :=
  [x5_quoted (x5_axis_words hide a.1).1, (x5_axis_words hide a.1).2.1, x5_node "ORDER" [toString order], x5_unit_text g (x5_axis_words hide a.1).2.2 a.2]

private theorem x5_unit_none (f : WktFormatter α) (two : f.wkt2 = true) (force : f.force_unit_keyword = false) (u : UnitOfMeasure α) (k : String)
    (h : u.kind = .Angular ∧ k = "ANGLEUNIT" ∨ u.kind = .Linear ∧ k = "LENGTHUNIT") :
    WktFormatter.export_unit f u none = WktFormatter.export_unit f u (some k) := by
  have e : (if (f.force_unit_keyword = true) ∧ (u.kind ≠ UnitKind.None) then "UNIT" else (match (f.wkt2, u.kind) with | (true, UnitKind.Linear) => "LENGTHUNIT" | (true, UnitKind.Angular) => "ANGLEUNIT" | (true, UnitKind.Scale) => "SCALEUNIT" | (true, UnitKind.Time) => "TIMEUNIT" | (true, UnitKind.Parametric) => "PARAMETRICUNIT" | _ => "UNIT")) = k := by
    rw [two, force]; rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> rfl
  rw [← e]
  rfl

def x5_kind : X5Slot → UnitKind
  | .height => .Linear
  | _ => .Angular

private theorem x5_export_axis (g : WktFormatter α) (two : X5Two g) (deep : 1 ≤ g.indent_level) (units : g.output_unit.back? = some true) (r : String) (kids : List String) (hide : Bool)
    (order : ℤ) (ho : 0 < order) (a : X5Slot × UnitOfMeasure α) (h : a.2.kind = x5_kind a.1) :
    export_axis (x5_axis a) order (if hide = true then .Hide else .Show) (x5_in g r kids) = x5_in g r (kids ++ [x5_node "AXIS" (x5_axis_kids (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false) hide order a)]) := by
  have two' := two.up (g.stack_has_child.push true) (x5_shows g "AXIS") false
  have deep' : 1 ≤ (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false).indent_level := by simp only [x5_up]; omega
  have start := x5_start g two deep r kids "AXIS" (by decide) .Absent
  rw [show decide (NodeId.Absent = NodeId.Present) = false from rfl] at start
  have order_node : ∀ r kids, WktFormatter.end_node (WktFormatter.add_raw (WktFormatter.start_node (x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false) r kids) "ORDER" .Absent) (toString order)) =
      x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false) r (kids ++ [x5_node "ORDER" [toString order]]) := by
    intro r kids
    rw [x5_start _ two' deep' r kids "ORDER" (by decide), x5_add_raw, x5_end_child]; rfl
  have w1 : ∀ r kids, (x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false) r kids).wkt2 = true := fun _ _ => two.two
  have w2 : ∀ r kids, (x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false) r kids).output_axis_order = true := fun _ _ => two.order
  have w3 : ∀ r kids, WktFormatter.output_unit_now (x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false) r kids) = true := by
    intro r kids; unfold WktFormatter.output_unit_now x5_in x5_up; rw [units]; rfl
  have w4 : ∀ r kids, (x5_in (x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false) r kids).force_unit_keyword = false := fun _ _ => two.force
  have endc := x5_end_child g (x5_shows g "AXIS") false r "AXIS" kids
  generalize x5_up g (g.stack_has_child.push true) (x5_shows g "AXIS") false = f at *
  have unit : ∀ r kids k, (a.2.kind = .Angular ∧ k = "ANGLEUNIT" ∨ a.2.kind = .Linear ∧ k = "LENGTHUNIT") → WktFormatter.export_unit (x5_in f r kids) a.2 none = x5_in f r (kids ++ [x5_unit_text f k a.2]) := by
    intro r kids k hk
    rw [x5_unit_none _ (w1 _ _) (w4 _ _) _ k hk, x5_export_unit f two' deep' r kids k (by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) _ (by rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide)]
  obtain ⟨s, u⟩ := a
  simp only at h unit
  have some_kind : u.kind ≠ .None := by rw [h]; cases s <;> decide
  unfold export_axis
  have c : "Latitude".isEmpty = false ∧ "Longitude".isEmpty = false ∧ "Ellipsoidal height".isEmpty = false ∧ "lat".isEmpty = false ∧ "lon".isEmpty = false ∧ "h".isEmpty = false ∧ "ellipsoidal height".isEmpty = false := by decide
  have ne : ("Latitude" = "Easting") = False ∧ ("Latitude" = "Northing") = False ∧ ("Longitude" = "Easting") = False ∧ ("Longitude" = "Northing") = False ∧
      ("Ellipsoidal height" = "Easting") = False ∧ ("Ellipsoidal height" = "Northing") = False ∧ ("Ellipsoidal height" = "Latitude") = False ∧ ("Ellipsoidal height" = "Longitude") = False := by decide
  have l1 : (Rs.getO (Rs.chars "Latitude") 0) = some 'L' ∧ "".push (Rs.lowerC 'L') ++ String.ofList (Rs.slice (Rs.chars "Latitude") 1 (Int.ofNat (Rs.chars "Latitude").size)).toList = "latitude" := by decide
  have l2 : (Rs.getO (Rs.chars "Longitude") 0) = some 'L' ∧ "".push (Rs.lowerC 'L') ++ String.ofList (Rs.slice (Rs.chars "Longitude") 1 (Int.ofNat (Rs.chars "Longitude").size)).toList = "longitude" := by decide
  have l3 : (Rs.getO (Rs.chars "Ellipsoidal height") 0) = some 'E' ∧ "".push (Rs.lowerC 'E') ++ String.ofList (Rs.slice (Rs.chars "Ellipsoidal height") 1 (Int.ofNat (Rs.chars "Ellipsoidal height").size)).toList = "ellipsoidal height" := by decide
  have l4 : ((("ellipsoidal height".push ' ').push '(') ++ "h").push ')' = "ellipsoidal height (h)" := by decide
  have unit' : ∀ r kids, WktFormatter.export_unit (x5_in f r kids) u none = x5_in f r (kids ++ [x5_unit_text f (x5_axis_words hide s).2.2 u]) := by
    intro r kids; refine unit r kids _ ?_; rw [h]; cases s <;> simp [x5_kind, x5_axis_words]
  clear unit h units two two' deep deep'
  have ends : ∀ ks, (if (x5_in f ((r ++ if kids = [] then "" else x5_join kids ++ ",") ++ "AXIS" ++ "[") ks).keywords_2019 = true then
        (pure (x5_in f ((r ++ if kids = [] then "" else x5_join kids ++ ",") ++ "AXIS" ++ "[") ks).end_node : Id (WktFormatter α)) else
        pure (x5_in f ((r ++ if kids = [] then "" else x5_join kids ++ ",") ++ "AXIS" ++ "[") ks).end_node) = x5_in g r (kids ++ [x5_node "AXIS" ks]) := by
    intro ks; rw [ite_self, endc]; rfl
  cases s
  case height =>
    cases hide
    all_goals
      simp only [Id.run, start, x5_axis, Axis.name', Axis.abbreviation', Axis.direction', Axis.unit', UnitOfMeasure.kind', w1, w2, ho, order_node, x5_add_quoted, x5_add_raw, some_kind, ite_true, gt_iff_lt, and_self, ne_eq, not_false_eq_true,
        c, ne, l1, l2, l3, l4, Bool.false_eq_true, not_true_eq_false, ite_false, decide_false, Bool.false_and, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_or, decide_true, or_self, w3,
        unit', Option.isSome_none, false_and, true_and, and_false, reduceCtorEq, ends]
    · refine (ite_eq_right (fun (h : _ ∨ False) => h.elim (fun h => absurd (show false = true from h) (by decide)) False.elim)).trans ?_
      rfl
    · rfl
  all_goals
    simp only [Id.run, start, x5_axis, Axis.name', Axis.abbreviation', Axis.direction', Axis.unit', UnitOfMeasure.kind', w1, w2, ho, order_node, x5_add_quoted, x5_add_raw, some_kind, ite_true, gt_iff_lt, and_self, ne_eq, not_false_eq_true,
      c, ne, l1, l2, l3, l4, Bool.false_eq_true, not_true_eq_false, ite_false, decide_false, Bool.false_and, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_or, decide_true, or_self, w3,
      unit', Option.isSome_none, false_and, true_and, and_false, reduceCtorEq, ends, ite_self]
    rfl

/-- The writer among the axes, which stand beside the node of the system and not inside it. -/
private def x5_among (g : WktFormatter α) : WktFormatter α :=
  { g with stack_has_child := g.stack_has_child.push true, indent_level := g.indent_level + 1, stack_empty := g.stack_empty.push true, output_id := g.output_id.push (x5_shows g ""),
           stack_has_id := g.stack_has_id.push (x5_has g), output_unit := g.output_unit.push true }

private theorem x5_start_among (g : WktFormatter α) (two : X5Two g) (deep : 1 ≤ g.indent_level) (r : String) (kids : List String) (ne : kids ≠ []) :
    (let f := WktFormatter.start_node (x5_in g r kids) "" .Absent; { f with output_unit := f.output_unit.push true }) = x5_in (x5_among g) (r ++ x5_join kids ++ ",") [] := by
  have none' : kids.isEmpty = false := by simpa using ne
  have e1 : Rs.setIdx (g.stack_has_child.push true) (↑g.stack_has_child.size) true = g.stack_has_child.push true := by simp [Rs.setIdx, x5_last]
  have e2 : Rs.idx (g.stack_has_child.push true) ↑g.stack_has_child.size = true := by simp [Rs.idx]
  have d : g.indent_level + 1 ≥ 2 := by omega
  have comma : (r ++ x5_join kids).push ',' = r ++ (x5_join kids ++ ",") ++ x5_join [] := by apply String.toList_inj.mp; simp [x5_join]
  unfold WktFormatter.start_node x5_in
  simp only [none', Bool.not_false, Id.run, Array.size_push, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, two.one, two.esri, two.two, two.every, Bool.false_eq_true, false_and,
    ite_false, not_false_eq_true, ite_true, true_and, and_true, show "".isEmpty = true from rfl, not_true_eq_false]
  rw [ite_eq_left ⟨by positivity, by omega⟩, e1, e2]
  simp only [ite_true, d, true_and, pure, comma]
  simp [x5_among, x5_shows, x5_has, String.append_assoc]
  exact ⟨two.two, two.esri, two.one, two.every⟩

private theorem x5_end_among (g : WktFormatter α) (r : String) (kids more : List String) (ne : kids ≠ []) (ne' : more ≠ []) :
    WktFormatter.end_node (let f := x5_in (x5_among g) (r ++ x5_join kids ++ ",") more; { f with output_unit := f.output_unit.pop }) = x5_in g r (kids ++ more) := by
  have text : r ++ x5_join kids ++ "," ++ x5_join more = r ++ x5_join (kids ++ more) := by
    apply String.toList_inj.mp
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil ne'
    simp [x5_join]
  unfold WktFormatter.end_node x5_in x5_among
  have none' : (kids ++ more).isEmpty = false := by simp [ne]
  simp [Id.run, pure, text, none', ne]

/-- The text of a unit where an object around has or has not an identifier. -/
private def x5_unit_shown (g : WktFormatter α) (k : String) (u : UnitOfMeasure α) : String :=
  x5_node k ([x5_quoted u.name, format_number u.factor g] ++ if u.code_space ≠ "" ∧ x5_has g = false then [x5_node "ID" [x5_quoted u.code_space, x5_code (α := α) u.code]] else [])

private def x5_axis_texts (g : WktFormatter α) (hide : Bool) (axes : List (X5Slot × UnitOfMeasure α)) : List String :=
  axes.mapIdx fun i a => x5_node "AXIS" [x5_quoted (x5_axis_words hide a.1).1, (x5_axis_words hide a.1).2.1, x5_node "ORDER" [toString ((i : ℤ) + 1)], x5_unit_shown g (x5_axis_words hide a.1).2.2 a.2]

private theorem x5_axis_among (g : WktFormatter α) (two : X5Two g) (deep : 1 ≤ g.indent_level) (first : Rs.getO g.output_id 0 = some true) (r : String) (kids : List String) (hide : Bool)
    (order : ℤ) (ho : 0 < order) (a : X5Slot × UnitOfMeasure α) (h : a.2.kind = x5_kind a.1) :
    export_axis (x5_axis a) order (if hide = true then .Hide else .Show) (x5_in (x5_among g) r kids) = x5_in (x5_among g) r (kids ++ [x5_node "AXIS"
      [x5_quoted (x5_axis_words hide a.1).1, (x5_axis_words hide a.1).2.1, x5_node "ORDER" [toString order], x5_unit_shown g (x5_axis_words hide a.1).2.2 a.2]]) := by
  have two' : X5Two (x5_among g) := ⟨two.two, two.esri, two.one, two.db, two.every, two.metre, two.unit, two.greenwich, two.degree, two.order, two.force, two.once, two.axes, two.usage⟩
  have first' : Rs.getO (x5_among g).output_id 0 = some true := x5_first_up g first #[] (x5_shows g "") false
  rw [x5_export_axis (x5_among g) two' (by simp only [x5_among]; omega) (by simp [x5_among]) r kids hide order ho a h]
  unfold x5_axis_kids x5_unit_text x5_unit_shown
  have k : (x5_axis_words hide a.1).2.2 ≠ "METHOD" ∧ (x5_axis_words hide a.1).2.2 ≠ "PARAMETER" := by cases a.1 <;> decide +revert
  rw [x5_shows_in _ (x5_first_up _ first' ..) _ k, x5_has_up]
  have has : x5_has (x5_among g) = x5_has g := by simp [x5_among, x5_has]
  rw [has]
  simp only [Bool.false_or, Bool.not_eq_true']
  rfl

/-- Whether the height is written without its letter. -/
private def x5_hides (axes : List (X5Slot × UnitOfMeasure α)) : Bool := axes.map (·.1) = [.latitude, .longitude, .height]

private theorem x5_each {β σ : Type} (A : Array β) (l : List β) (hA : A = l.toArray) (f : ℤ × β → σ → Id (ForInStep σ)) (s : σ) (good : ℕ → σ) (h0 : good 0 = s) (step : ∀ i, (hi : i < l.length) → f ((i : ℤ), l[i]) (good i) = pure (.yield (good (i + 1)))) :
    forIn (m := Id) (Array.mapIdx (fun k x => ((k : ℤ), x)) A) s f = good l.length := by
  subst hA
  rw [← Array.forIn_toList]
  have e : (Array.mapIdx (fun k x => ((k : ℤ), x)) l.toArray).toList = l.mapIdx fun k x => ((k : ℤ), x) := by simp
  rw [e, ← h0]
  clear e h0
  induction l generalizing good f with
  | nil => simp [pure]
  | cons a l ih =>
    rw [List.mapIdx_cons, List.forIn_cons]
    have h := step 0 (by simp)
    simp only [List.getElem_cons_zero] at h
    rw [h]
    have := ih (fun p s => f (p.1 + 1, p.2) s) (fun k => good (k + 1)) (fun i hi => by
      have := step (i + 1) (by simpa using hi)
      simpa using this)
    refine Eq.trans ?_ this
    have shift : (l.mapIdx fun k x => (((k + 1 : ℕ) : ℤ), x)) = (l.mapIdx fun k x => ((k : ℤ), x)).map fun p => (p.1 + 1, p.2) := by
      apply List.ext_getElem <;> simp
    rw [shift]
    show forIn (List.map _ _) (good (0 + 1)) f = _
    rw [List.forIn_map]

private theorem x5_export_cs (g : WktFormatter α) (two : X5Two g) (deep : 1 ≤ g.indent_level) (first : Rs.getO g.output_id 0 = some true) (r : String) (kids : List String) (cs : Identified α)
    (axes : List (X5Slot × UnitOfMeasure α)) (size : axes.length = 2 ∨ axes.length = 3) (kinds : ∀ a ∈ axes, a.2.kind = x5_kind a.1) :
    export_cs (.Ellipsoidal { identified := cs, axes := (axes.map x5_axis).toArray }) (x5_in g r kids) =
      x5_in g r (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]] ++ x5_axis_texts g (x5_hides axes) axes) := by
  have cs_node : ∀ own t, WktFormatter.end_node (WktFormatter.add_raw (WktFormatter.add_raw (WktFormatter.start_node (x5_in g r kids) "CS" own) "ellipsoidal") t) = x5_in g r (kids ++ [x5_node "CS" ["ellipsoidal", t]]) := by
    intro own t; rw [x5_start g two deep r kids "CS" (by decide), x5_add_raw, x5_add_raw, x5_end_child]; rfl
  have a1 : (x5_in g r kids).output_axis = .Yes := two.axes
  have a2 : (x5_in g r kids).wkt2 = true := two.two
  have w1 : ∀ r kids, (x5_in (x5_among g) r kids).wkt2 = true := fun _ _ => two.two
  have w2 : ∀ r kids, (x5_in (x5_among g) r kids).cs_unit_once = false := fun _ _ => two.once
  have ty : ∀ f : WktFormatter α, cs_wkt2_type (.Ellipsoidal { identified := cs, axes := (axes.map x5_axis).toArray }) f = "ellipsoidal" := fun _ => rfl
  have start := x5_start_among g two deep r (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]]) (by simp)
  have b1 : (WktFormatter.start_node (x5_in g r (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]])) "" .Absent).wkt2 = true := by
    have := congrArg WktFormatter.wkt2 start; exact this.trans two.two
  have b2 : (WktFormatter.start_node (x5_in g r (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]])) "" .Absent).cs_unit_once = false := by
    have := congrArg WktFormatter.cs_unit_once start; exact this.trans two.once
  have ax := fun (kids' : List String) (o : ℤ) (ho : 0 < o) a h => x5_axis_among g two deep first (r ++ x5_join (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]]) ++ ",") kids' (x5_hides axes) o ho a h
  have fin := fun more ne' => x5_end_among g r (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]]) more (by simp) ne'
  obtain ⟨A, hA⟩ : ∃ A, A = (axes.map x5_axis).toArray := ⟨_, rfl⟩
  have hA' : CoordinateSystem.axes (α := α) (.Ellipsoidal { identified := cs, axes := (axes.map x5_axis).toArray }) = A := hA.symm
  have count : toString (Int.ofNat A.size) = toString axes.length := by rw [hA]; simp; rfl
  have hide : ((((decide ((Int.ofNat A.size) = (3 : Int))) && ((Option.map (fun (axis : Axis α) => decide ((Axis.name' (α := α) axis) = "Latitude")) (Rs.getO A 0)).getD false)) &&
      ((Option.map (fun (axis : Axis α) => decide ((Axis.name' (α := α) axis) = "Longitude")) (Rs.getO A (1 : Int))).getD false)) &&
      ((Option.map (fun (axis : Axis α) => decide ((Axis.name' (α := α) axis) = "Ellipsoidal height")) (Rs.getO A (2 : Int))).getD false)) = x5_hides axes := by
    rw [hA]
    clear hA' hA kinds fin ax b1 b2 start ty count w1 w2 cs_node
    rcases axes with _ | ⟨⟨a, _⟩, _ | ⟨⟨b, _⟩, _ | ⟨⟨c, _⟩, _ | _⟩⟩⟩
    · simp at size
    · simp at size
    · cases a <;> cases b <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · simp at size
  unfold export_cs
  rw [hA']
  simp only [Id.run, a1, a2, ne_eq, not_true_eq_false, ite_false, ite_true, ty, count, cs_node]
  simp only [hide]
  generalize WktFormatter.start_node (x5_in g r (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]])) "" .Absent = f at start b1 b2
  have start' : ∀ b, b = true → ({ f with output_unit := f.output_unit.push b } : WktFormatter α) = x5_in (x5_among g) (r ++ x5_join (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]]) ++ ",") [] := by
    intro b hb; rw [hb]; exact start
  rw [start' _ (by rw [b1, b2]; simp)]
  have several : (Int.ofNat A.size) > 1 := by rw [hA]; simp; omega
  rw [x5_each A (axes.map x5_axis) hA _ (x5_in (x5_among g) (r ++ x5_join (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]]) ++ ",") []) (fun i => x5_in (x5_among g) (r ++ x5_join (kids ++ [x5_node "CS" ["ellipsoidal", toString axes.length]]) ++ ",") ((x5_axis_texts g (x5_hides axes) axes).take i)) rfl ?_]
  · have full : (x5_axis_texts g (x5_hides axes) axes).take (axes.map x5_axis).length = x5_axis_texts g (x5_hides axes) axes := by
      rw [List.take_of_length_le]; simp [x5_axis_texts]
    rw [full, LotC.id_bind, LotC.id_run, ite_eq_right (by rw [w2]; simp)]
    refine (ite_eq_left (w1 _ _)).trans ?_
    exact fin _ (by cases axes <;> simp [x5_axis_texts] at size ⊢)
  · intro i hi
    have hi' : i < axes.length := by simpa using hi
    dsimp only
    rw [w1, ite_eq_left ⟨rfl, several⟩]
    have o : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((i : ℤ) + 1)) = (i : ℤ) + 1 := by
      have : i ≤ 2 := by rcases size with s | s <;> omega
      unfold Rs.imax Rs.imin; omega
    rw [o, List.getElem_map, ax _ _ (by omega) _ (kinds _ (List.getElem_mem _))]
    have t : (x5_axis_texts g (x5_hides axes) axes).take (i + 1) = (x5_axis_texts g (x5_hides axes) axes).take i ++ [(x5_axis_texts g (x5_hides axes) axes)[i]'(by simpa [x5_axis_texts] using hi')] := by
      rw [List.take_succ_eq_append_getElem]
    rw [t]
    simp [x5_axis_texts]

/-! ## The geographic CRS -/

/-- A datum without its codes. -/
private def x5_bare_datum (d : GeodeticReferenceFrame α) : GeodeticReferenceFrame α :=
  { d with identified := { d.identified with identifiers := #[] }, ellipsoid := x5_bare d.ellipsoid }

private theorem x5_datum_kids_in (g f : WktFormatter α) (hg : x5_has g = false) (num : ∀ v : α, format_number v f = format_number v g) (year : f.keywords_2019 = g.keywords_2019) (d : GeodeticReferenceFrame α) :
    x5_datum_kids f d = x5_datum_kids g (if x5_has f = true then x5_bare_datum d else d) := by
  unfold x5_datum_kids x5_ellipsoid_kids
  simp only [num, year, hg]
  cases x5_has f <;> simp [x5_bare_datum]

private theorem x5_export_geographic (year : Bool) (cs : Identified α) (axes : List (X5Slot × UnitOfMeasure α)) (size : axes.length = 2 ∨ axes.length = 3) (kinds : ∀ a ∈ axes, a.2.kind = x5_kind a.1)
    (c : Identified α) (usage : c.domains = #[] ∧ c.remarks = "") (d : GeodeticReferenceFrame α)
    (hd : d.identified.name ≠ "") (still : d.frame_epoch = none) (hn : Ellipsoid.name (α := α) d.ellipsoid ≠ "") (hu : d.ellipsoid.semi_major.unit.kind ≠ .Time)
    (hm : PrimeMeridian.name (α := α) d.prime_meridian ≠ "") (hmu : d.prime_meridian.longitude.unit.kind ≠ .Time) (implicit : Bool) :
    (export_geographic { identified := c, datum := some d, ensemble := none, coordinate_system := { identified := cs, axes := (axes.map x5_axis).toArray }, implicit_cs := implicit } (x5_writer α year)).map (·.result) =
      .ok (x5_node (if year = true then "GEOGCRS" else "GEODCRS") ([x5_quoted c.name,
          x5_node "DATUM" (x5_datum_kids (x5_writer α year) (if c.identifiers = #[] then d else x5_bare_datum d)),
          x5_node "PRIMEM" (x5_meridian_kids (x5_writer α year) (if c.identifiers = #[] then d.prime_meridian else x5_bare_meridian d.prime_meridian)),
          x5_node "CS" ["ellipsoidal", toString axes.length]] ++
        x5_axis_texts (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) (x5_hides axes) axes ++ c.identifiers.toList.map (fun i => x5_node "ID" (x5_id_kids (α := α) i)))) := by
  have two := x5_writer_two (α := α) year
  have start := x5_start_whole (α := α) year (if year = true then "GEOGCRS" else "GEODCRS") (by cases year <;> decide) c.identifiers
  rw [x5_writer_has, Bool.not_false] at start
  have a1 := two.two
  have a2 := two.esri
  have a3 : (x5_writer α year).keywords_2019 = year := by cases year <;> rfl
  obtain ⟨a, more, ha⟩ : ∃ a more, axes = a :: more := List.exists_cons_of_ne_nil (by rintro rfl; simp at size)
  have head : Rs.getO (axes.map x5_axis).toArray 0 = some (x5_axis a) := by rw [ha]; rfl
  have anchor : ∀ f : WktFormatter α, export_geodetic_anchor (some d) none f = export_geodetic_datum d f := fun _ => rfl
  have meridian : geodetic_meridian (α := α) (some d) none = some d.prime_meridian := rfl
  have level : (x5_writer α year).indent_level = 0 := by cases year <;> rfl
  have deep : 1 ≤ (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)).indent_level := by simp only [x5_up, level]; decide
  have first : Rs.getO (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)).output_id 0 = some true := by cases year <;> rfl
  have two' := two.up #[] true (!c.identifiers.isEmpty)
  have has := x5_has_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)
  rw [x5_writer_has, Bool.or_false] at has
  have endc : ∀ r kids, (WktFormatter.end_node (x5_in (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) r kids)).result = r ++ x5_join kids ++ "]" := by
    intro r kids; rw [x5_end]
  have usage' : ∀ (r : String) (kids : List String), WktFormatter.base_usage (x5_in (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) r kids) c =
      x5_in (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) r (kids ++ c.identifiers.toList.map (fun i => x5_node "ID" (x5_id_kids (α := α) i))) := by
    intro r kids
    unfold WktFormatter.base_usage
    have loop : ∀ (s : WktFormatter α) f, (forIn (#[] : Array (ObjectDomain α)) s f : Id (WktFormatter α)) = pure s := fun _ _ => by rw [← Array.forIn_toList]; rfl
    have none' : Rs.getO (#[] : Array (ObjectDomain α)) 0 = none := rfl
    have ids := x5_format_ids (x5_writer α year) two (by rw [level]) #[] true (!c.identifiers.isEmpty) r kids c.identifiers
    simp only [Id.run, usage.1, usage.2, none', show "".isEmpty = true from rfl, not_true_eq_false, and_false, ite_false, loop, pure_bind, ite_self, ids, ite_true]
    rfl
  have num : ∀ v : α, format_number v (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) = format_number v (x5_writer α year) := fun _ => rfl
  have kept := x5_datum_kids_in (x5_writer α year) (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) (x5_writer_has year) num rfl d
  have pm : ∀ m, x5_meridian_kids (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) m = x5_meridian_kids (x5_writer α year) m := fun _ => rfl
  have cs' := fun r kids => x5_export_cs (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) two' deep first r kids cs axes size kinds
  generalize x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty) = f at *
  let g : WktFormatter α := { f with axis_angular := f.axis_angular.push (Axis.unit' (α := α) (x5_axis a)) }
  have ang : ∀ r kids, ({ x5_in f r kids with axis_angular := (x5_in f r kids).axis_angular.push (Axis.unit' (α := α) (x5_axis a)) } : WktFormatter α) = x5_in g r kids := fun _ _ => rfl
  have back : ∀ r kids, ({ x5_in g r kids with axis_angular := (x5_in g r kids).axis_angular.pop } : WktFormatter α) = x5_in f r kids := by
    intro r kids; show ({ x5_in f r kids with axis_angular := (f.axis_angular.push _).pop } : WktFormatter α) = _
    rw [Array.pop_push]; rfl
  have two_g : X5Two g := ⟨two'.two, two'.esri, two'.one, two'.db, two'.every, two'.metre, two'.unit, two'.greenwich, two'.degree, two'.order, two'.force, two'.once, two'.axes, two'.usage⟩
  have datum : ∀ r kids, export_geodetic_datum d (x5_in g r kids) = x5_in g r (kids ++ [x5_node "DATUM" (x5_datum_kids f d)]) := by
    intro r kids
    have := x5_start g two_g deep r kids "DATUM" (by decide) (node_from_ids (α := α) d.identified.identifiers)
    rw [x5_own, x5_shows_in g first _ (by decide)] at this
    rw [x5_export_datum g two_g (by change 0 ≤ f.indent_level; omega) first _ _ d hd still hn hu _ (show (x5_in g r kids).wkt2 = true from two_g.two) this, x5_end_child]
    rfl
  have prime : ∀ r kids, export_prime_meridian d.prime_meridian (x5_in g r kids) = x5_in g r (kids ++ [x5_node "PRIMEM" (x5_meridian_kids f (if x5_has f = true then x5_bare_meridian d.prime_meridian else d.prime_meridian))]) := by
    intro r kids
    have := x5_start g two_g deep r kids "PRIMEM" (by decide) (node_from_ids (α := α) d.prime_meridian.identified.identifiers)
    rw [x5_own, x5_shows_in g first _ (by decide)] at this
    rw [x5_export_meridian g two_g (by change 0 ≤ f.indent_level; omega) first _ _ d.prime_meridian hm hmu _ (show X5Two (x5_in g r kids) from ⟨two'.two, two'.esri, two'.one, two'.db, two'.every, two'.metre, two'.unit, two'.greenwich, two'.degree, two'.order, two'.force, two'.once, two'.axes, two'.usage⟩) this, x5_end_child]
    rfl
  have ext : ∀ r kids, export_extension_proj4 c (x5_in f r kids) = x5_in f r kids := by
    intro r kids
    unfold export_extension_proj4
    have w : (x5_in f r kids).wkt2 = true := two'.two
    cases c.extension_proj4 with
    | none => rfl
    | some e => simp only [Id.run, w, or_true, true_or, ite_true]; rfl
  have b1 : ∀ r kids, (x5_in f r kids).wkt2 = true := fun _ _ => two'.two
  have b2 : ∀ r kids, (x5_in f r kids).esri = false := fun _ _ => two'.esri
  have b0 : ∀ r kids, (x5_in g r kids).wkt2 = true := fun _ _ => two'.two
  have b3 : ∀ r kids, (x5_in g r kids).esri = false := fun _ _ => two'.esri
  dsimp only at ang back
  clear_value g
  unfold export_geographic export_geographic.once
  simp only [a1, a2, a3, head, Option.map_some, anchor, meridian, start, x5_add_quoted, not_true_eq_false, false_and, and_false, Bool.false_eq_true, ite_false, ite_true, List.nil_append]
  rw [ang, datum, prime, back]
  simp only [b0, b1, b2, b3, not_true_eq_false, and_false, Bool.false_eq_true, ite_false, cs', ext, usage', pure, Except.pure, Except.map, endc, kept, pm, has]
  have k : ∀ A B : GeodeticReferenceFrame α, (if (!c.identifiers.isEmpty) = true then A else B) = if c.identifiers = #[] then B else A := by
    intro A B; by_cases h : c.identifiers = #[] <;> simp [h]
  have k' : ∀ A B : PrimeMeridian α, (if (!c.identifiers.isEmpty) = true then A else B) = if c.identifiers = #[] then B else A := by
    intro A B; by_cases h : c.identifiers = #[] <;> simp [h]
  rw [k, k']
  rfl

private def x5_axis_node (g : WktFormatter α) (hide has : Bool) (i : ℕ) (a : X5Slot × UnitOfMeasure α) : WktNode :=
  ⟨"AXIS", [x5_q (x5_axis_words hide a.1).1, ⟨(x5_axis_words hide a.1).2.1, #[]⟩, ⟨"ORDER", #[⟨toString ((i : ℤ) + 1), #[]⟩]⟩, x5_unit_node g (x5_axis_words hide a.1).2.2 a.2 (has = false)].toArray⟩

private theorem x5_build_axis (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (g : WktFormatter α) (hide has : Bool) (i : ℕ) (hi : i < 3) (a : X5Slot × UnitOfMeasure α) (hu : X5Unit g (x5_kind a.1) a.2) :
    WktParser.build_axis p (x5_axis_node g hide has i a) none .Angular .Other ((i : ℤ) + 1) = .ok (x5_axis (a.1, if has = false then a.2 else x5_uncoded a.2), p) := by
  obtain ⟨s, u⟩ := a
  have unit := x5_build_unit p hp he g (x5_kind s) (by cases s <;> decide) (x5_axis_words hide s).2.2 u hu (has = false)
  have name := x5_strip (α := α) (x5_axis_words hide s).1
  have q : ∀ w ∈ ["ORDER", "LENGTHUNIT", "ANGLEUNIT", "MERIDIAN", "AXISMINVALUE", "AXISMAXVALUE", "RANGEMEANING"], (w.toList.head?.map fun c => Rs.isAlpha (Rs.cp (Rs.lowerC c))) = some true := by decide
  have quiet : ∀ w ∈ ["ORDER", "LENGTHUNIT", "ANGLEUNIT", "MERIDIAN", "AXISMINVALUE", "AXISMAXVALUE", "RANGEMEANING"], ci_eq (α := α) (x5_q (x5_axis_words hide s).1).value w = false :=
    fun w hw => x5_not_keyword (x5_q_mark _) w (q w hw)
  have words : ∀ w ∈ ["ORDER", "LENGTHUNIT", "ANGLEUNIT", "MERIDIAN", "AXISMINVALUE", "AXISMAXVALUE", "RANGEMEANING"],
      ci_eq (α := α) (x5_axis_words hide s).2.1 w = false ∧ ci_eq (α := α) "ORDER" w = decide (w = "ORDER") ∧ ci_eq (α := α) (x5_axis_words hide s).2.2 w = decide (w = (x5_axis_words hide s).2.2) := by
    show ∀ w ∈ _, Rs.eqIgnoreCase _ w = false ∧ Rs.eqIgnoreCase _ w = _ ∧ Rs.eqIgnoreCase _ w = _
    clear unit name quiet hu
    cases s <;> cases hide <;> decide
  have child : ∀ w ∈ ["ORDER", "LENGTHUNIT", "ANGLEUNIT", "MERIDIAN", "AXISMINVALUE", "AXISMAXVALUE", "RANGEMEANING"], WktNode.child (α := α) (x5_axis_node g hide has i (s, u)) #[w] =
      if w = "ORDER" then some ⟨"ORDER", #[⟨toString ((i : ℤ) + 1), #[]⟩]⟩ else if w = (x5_axis_words hide s).2.2 then some (x5_unit_node g (x5_axis_words hide s).2.2 u (has = false)) else none := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := words w hw
    unfold WktNode.child x5_axis_node
    simp only [List.find?_toArray, List.any_toArray, List.any_cons, List.any_nil, Bool.or_false, List.find?_cons, quiet w hw, h1, h2, h3, x5_unit_node, List.find?_nil]
    by_cases c : w = "ORDER"
    · simp only [c, decide_true, ite_true]
    · simp only [c, decide_false, ite_false]
      by_cases d : w = (x5_axis_words hide s).2.2
      · rw [ite_eq_left d, decide_eq_true d]
      · rw [ite_eq_right d, decide_eq_false d]
  have c0 : Rs.idx (x5_axis_node g hide has i (s, u)).children 0 = x5_q (x5_axis_words hide s).1 := rfl
  have c1 : (Rs.idx (x5_axis_node g hide has i (s, u)).children 1).value = (x5_axis_words hide s).2.1 := rfl
  have size : ¬ (Int.ofNat (x5_axis_node g hide has i (s, u)).children.size < 2) := by simp [x5_axis_node]
  have unit_in : WktParser.unit_in p (x5_axis_node g hide has i (s, u)) .Angular = .ok (some (if has = false then u else x5_uncoded u), p) := by
    unfold WktParser.unit_in
    dsimp only
    rw [← Array.forIn_toList, List.forIn_cons]
    simp only [child _ (by simp : "LENGTHUNIT" ∈ _), child _ (by simp : "ANGLEUNIT" ∈ _)]
    cases s
    all_goals simp only [x5_axis_words, x5_kind] at unit ⊢
    all_goals simp [unit, bind, Except.bind, pure, Except.pure, child _ (by simp : "ANGLEUNIT" ∈ _), x5_axis_words]
  have order : Rs.parseInt 0 (2 ^ 64 - 1) (toString ((i : ℤ) + 1)) = .ok ((i : ℤ) + 1) := by
    interval_cases i <;> decide
  have numbers : optional_number (α := α) (x5_axis_node g hide has i (s, u)) "AXISMINVALUE" = .ok none ∧ optional_number (α := α) (x5_axis_node g hide has i (s, u)) "AXISMAXVALUE" = .ok none := by
    unfold optional_number
    rw [child _ (by simp), child _ (by simp)]
    cases s <;> simp [x5_axis_words] <;> rfl
  have dir : canonical_direction (α := α) (x5_axis_words hide s).2.1 = some (x5_axis_words hide s).2.1 := by
    unfold canonical_direction; cases s <;> cases hide <;> decide
  have split : split_axis (α := α) (x5_axis_words hide s).1 = ((x5_axis (α := α) (s, u)).name, (x5_axis (α := α) (s, u)).abbreviation) := by
    unfold split_axis normalize_axis; cases s <;> cases hide <;> simp only [x5_axis_words, x5_axis] <;> decide
  have others : WktNode.child (α := α) (x5_axis_node g hide has i (s, u)) #["ORDER"] = some ⟨"ORDER", #[⟨toString ((i : ℤ) + 1), #[]⟩]⟩ ∧
      WktNode.child (α := α) (x5_axis_node g hide has i (s, u)) #["MERIDIAN"] = none ∧ WktNode.child (α := α) (x5_axis_node g hide has i (s, u)) #["RANGEMEANING"] = none := by
    rw [child _ (by simp), child _ (by simp), child _ (by simp)]
    cases s <;> simp [x5_axis_words]
  have some_name : (x5_axis (α := α) (s, u)).name.isEmpty = false ∧ (x5_axis (α := α) (s, u)).abbreviation.isEmpty = false := by cases s <;> exact ⟨rfl, rfl⟩
  have usual : ci_eq (α := α) (x5_axis_words hide s).2.1 "OTHER" = false ∧ ci_eq (α := α) (x5_axis_words hide s).2.1 "UNKNOWN" = false := by
    show Rs.eqIgnoreCase _ _ = false ∧ Rs.eqIgnoreCase _ _ = false
    cases s <;> cases hide <;> decide
  unfold WktParser.build_axis
  simp only [size, ite_false, others, show (Int.ofNat (#[(⟨toString ((i : ℤ) + 1), #[]⟩ : WktNode)]).size) = 1 from rfl, ne_eq, not_true_eq_false, show Rs.idx #[(⟨toString ((i : ℤ) + 1), #[]⟩ : WktNode)] 0 = ⟨toString ((i : ℤ) + 1), #[]⟩ from rfl,
    order, Except.mapError, c0, c1, name, split, dir, some_name, usual, unit_in, numbers, reduceCtorEq, decide_false, Bool.false_eq_true, and_false, false_and, or_self, Option.isNone_some, bind, Except.bind, pure, Except.pure]
  cases s <;> rfl

/-- The unit that stays when an object around has an identifier or not. -/
private def x5_unit_left (has : Bool) (u : UnitOfMeasure α) : UnitOfMeasure α := if has = false then u else x5_uncoded u

private def x5_axis_nodes (g : WktFormatter α) (hide has : Bool) (axes : List (X5Slot × UnitOfMeasure α)) : List WktNode := axes.mapIdx fun i a => x5_axis_node g hide has i a

private theorem x5_every {β σ : Type} {ε : Type} (l : List β) (f : ℤ × β → σ → Except ε (ForInStep σ)) (good : ℕ → σ) (step : ∀ i, (hi : i < l.length) → f ((i : ℤ), l[i]) (good i) = .ok (.yield (good (i + 1)))) :
    forIn (l.mapIdx fun k x => ((k : ℤ), x)) (good 0) f = .ok (good l.length) := by
  induction l generalizing good f with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapIdx_cons, List.forIn_cons]
    have h := step 0 (by simp)
    simp only [List.getElem_cons_zero] at h
    rw [h]
    have := ih (fun p s => f (p.1 + 1, p.2) s) (fun k => good (k + 1)) (fun i hi => by
      have := step (i + 1) (by simpa using hi)
      simpa using this)
    refine Eq.trans ?_ this
    have shift : (l.mapIdx fun k x => (((k + 1 : ℕ) : ℤ), x)) = (l.mapIdx fun k x => ((k : ℤ), x)).map fun p => (p.1 + 1, p.2) := by
      apply List.ext_getElem <;> simp
    rw [shift]
    show forIn (List.map _ _) (good (0 + 1)) f = _
    rw [List.forIn_map]

private theorem x5_build_cs (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (g : WktFormatter α) (hide has : Bool) (axes : List (X5Slot × UnitOfMeasure α)) (size : axes.length = 2 ∨ axes.length = 3)
    (hu : ∀ a ∈ axes, X5Unit g (x5_kind a.1) a.2) (node : WktNode) (keyword : node.value = "GEOGCRS" ∨ node.value = "GEODCRS") (count : WktNode.children_named (α := α) node "AXIS" = (x5_axis_nodes g hide has axes).toArray)
    (no_unit : WktParser.unit_in p node .Angular = .ok (none, p)) (default_unit : UnitOfMeasure α) :
    WktParser.build_cs p (some ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩) node default_unit =
      .ok (.Ellipsoidal { identified := Identified.default' (α := α), axes := (axes.map fun a => x5_axis (a.1, x5_unit_left has a.2)).toArray }, p) := by
  have counted : WktNode.count_named (α := α) node "AXIS" = axes.length := by
    unfold WktNode.count_named; unfold WktNode.children_named at count; rw [count]; simp [x5_axis_nodes]
  have parsed : Rs.parseInt 0 (2 ^ 64 - 1) (toString axes.length) = .ok (axes.length : ℤ) := by rcases size with s | s <;> rw [s] <;> decide
  have w1 : ci_eq (α := α) "ellipsoidal" "ellipsoidal" = true := by show Rs.eqIgnoreCase _ _ = true; decide
  have w2 : ci_eq (α := α) node.value "GEOCCS" = false ∧ ci_eq (α := α) node.value "VERT_CS" = false ∧ ci_eq (α := α) node.value "VERTCS" = false := by
    show Rs.eqIgnoreCase _ _ = false ∧ Rs.eqIgnoreCase _ _ = false ∧ Rs.eqIgnoreCase _ _ = false
    rcases keyword with k | k <;> rw [k] <;> decide
  have size' : (axes.length : ℤ) = 2 ∨ (axes.length : ℤ) = 3 := by rcases size with s | s <;> simp [s]
  have ok : ¬ ((((axes.length : ℤ) ≠ 1) ∧ ((axes.length : ℤ) ≠ 2)) ∧ ((axes.length : ℤ) ≠ 3)) := by omega
  have ok' : ¬ (((axes.length : ℤ) ≠ 2) ∧ ((axes.length : ℤ) ≠ 3)) := by omega
  let good : ℕ → WktParser α × Array (Axis α) := fun i => (p, ((axes.map fun a => x5_axis (a.1, x5_unit_left has a.2)).take i).toArray)
  unfold WktParser.build_cs
  simp only [Option.isNone_some, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure, show (Int.ofNat (#[(⟨"ellipsoidal", #[]⟩ : WktNode), ⟨toString axes.length, #[]⟩]).size < 2) = False by simp,
    show Rs.idx #[(⟨"ellipsoidal", #[]⟩ : WktNode), ⟨toString axes.length, #[]⟩] 1 = ⟨toString axes.length, #[]⟩ from rfl, show Rs.idx #[(⟨"ellipsoidal", #[]⟩ : WktNode), ⟨toString axes.length, #[]⟩] 0 = ⟨"ellipsoidal", #[]⟩ from rfl,
    parsed, Except.mapError, counted, ok, false_and, ne_eq, not_true_eq_false, w1, w2, ite_true, no_unit, or_self, count]
  rw [← Array.forIn_toList, Array.toList_mapIdx, List.toList_toArray]
  generalize hF : forIn (m := Except FactoryError) (List.mapIdx _ (x5_axis_nodes g hide has axes)) _ _ = F
  have : F = .ok (good (x5_axis_nodes g hide has axes).length) := by
    refine hF.symm.trans (x5_every (x5_axis_nodes g hide has axes) _ good ?_)
    intro i hi
    have hi' : i < axes.length := by simpa [x5_axis_nodes] using hi
    have node_i : (x5_axis_nodes g hide has axes)[i] = x5_axis_node g hide has i axes[i] := by simp [x5_axis_nodes]
    simp only [node_i, good]
    rw [x5_build_axis p hp he g hide has i (by rcases size with s | s <;> omega) axes[i] (hu _ (List.getElem_mem _))]
    have t : (axes.map fun a => x5_axis (a.1, x5_unit_left has a.2)).take (i + 1) = (axes.map fun a => x5_axis (a.1, x5_unit_left has a.2)).take i ++ [x5_axis (axes[i].1, x5_unit_left has axes[i].2)] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi')]; simp
    rw [t]
    simp [x5_unit_left]
  rw [this]
  have full : (axes.map fun a => x5_axis (a.1, x5_unit_left has a.2)).take (x5_axis_nodes g hide has axes).length = axes.map fun a => x5_axis (a.1, x5_unit_left has a.2) := by
    rw [List.take_of_length_le]; simp [x5_axis_nodes]
  simp only [good, full]
  rw [ite_eq_right (by simpa using ok')]

/-- The nodes of a geographic CRS. -/
private def x5_crs_node (α : Type) [Num α] (keyword name : String) (rest : List WktNode) (ids : List Identifier) : WktNode := ⟨keyword, (x5_q name :: (rest ++ ids.map (x5_id_node α))).toArray⟩

private def x5_parts : List String := ["DATUM", "PRIMEM", "CS", "AXIS"]

private def X5Free (w : String) : Prop := (w.toList.head?.map fun c => Rs.isAlpha (Rs.cp (Rs.lowerC c))) = some true ∧ ∀ v ∈ "ID" :: x5_parts, Rs.eqIgnoreCase v w = false

private instance (w : String) : Decidable (X5Free w) := by unfold X5Free; infer_instance

private theorem x5_part_free (name : String) (rest : List WktNode) (ids : List Identifier) (parts : ∀ c ∈ rest, c.value ∈ x5_parts) (w : String) (hw : X5Free w) :
    ∀ c ∈ x5_q name :: (rest ++ ids.map (x5_id_node α)), ci_eq (α := α) c.value w = false := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact x5_not_keyword (x5_q_mark _) w hw.1
  rcases List.mem_append.1 hc with hc | hc
  · exact hw.2 _ (List.mem_cons_of_mem _ (parts c hc))
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
    exact hw.2 "ID" (by simp)

private theorem x5_absent (keyword name : String) (rest : List WktNode) (ids : List Identifier) (parts : ∀ c ∈ rest, c.value ∈ x5_parts) (names : Array String) (h : ∀ n ∈ names.toList, X5Free n) :
    WktNode.child (α := α) (x5_crs_node α keyword name rest ids) names = none :=
  x5_no_child _ _ _ fun c hc n hn => x5_part_free name rest ids parts n (h n hn) c hc

private theorem x5_no_unit (p : WktParser α) (keyword name : String) (rest : List WktNode) (ids : List Identifier) (parts : ∀ c ∈ rest, c.value ∈ x5_parts) (kind : UnitKind) :
    WktParser.unit_in p (x5_crs_node α keyword name rest ids) kind = .ok (none, p) := by
  have a := x5_absent (α := α) keyword name rest ids parts
  have a1 := a #["LENGTHUNIT"] (by decide)
  have a2 := a #["ANGLEUNIT"] (by decide)
  have a3 := a #["SCALEUNIT"] (by decide)
  have a4 := a #["TIMEUNIT"] (by decide)
  have a5 := a #["PARAMETRICUNIT"] (by decide)
  have a6 := a #["UNIT"] (by decide)
  have a7 := a #["LINUNIT"] (by decide)
  unfold WktParser.unit_in
  dsimp only
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, a1, a2, a3, a4, a5, a6, a7, bind, Except.bind, pure, Except.pure]

private theorem x5_crs_found (keyword name : String) (dn pn cn : WktNode) (axs : List WktNode) (ids : List Identifier) (v1 : dn.value = "DATUM") (v2 : pn.value = "PRIMEM") (v3 : cn.value = "CS") (v4 : ∀ c ∈ axs, c.value = "AXIS") :
    WktNode.child (α := α) (x5_crs_node α keyword name (dn :: pn :: cn :: axs) ids) #["DATUM", "GEODETICDATUM", "TRF"] = some dn ∧
    WktNode.child (α := α) (x5_crs_node α keyword name (dn :: pn :: cn :: axs) ids) #["PRIMEM", "PRIMEMERIDIAN"] = some pn ∧
    WktNode.child (α := α) (x5_crs_node α keyword name (dn :: pn :: cn :: axs) ids) #["CS"] = some cn ∧
    WktNode.children_named (α := α) (x5_crs_node α keyword name (dn :: pn :: cn :: axs) ids) "AXIS" = axs.toArray ∧
    ∀ c ∈ dn :: pn :: cn :: axs, c.value ∈ x5_parts := by
  have hq : ∀ w ∈ ["DATUM", "GEODETICDATUM", "TRF", "PRIMEM", "PRIMEMERIDIAN", "CS", "AXIS"], ci_eq (α := α) (x5_q name).value w = false := by
    intro w hw; refine x5_not_keyword (x5_q_mark _) w ?_; clear * - hw; revert w; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine x5_child_of keyword [x5_q name] _ _ _ (fun b hb n hn => ?_) ⟨"DATUM", by simp, by rw [v1]; show Rs.eqIgnoreCase "DATUM" "DATUM" = true; decide⟩
    rw [List.mem_singleton.1 hb]; exact hq n (by simp at hn ⊢; tauto)
  · refine x5_child_of keyword [x5_q name, dn] _ _ _ (fun b hb n hn => ?_) ⟨"PRIMEM", by simp, by rw [v2]; show Rs.eqIgnoreCase "PRIMEM" "PRIMEM" = true; decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hq n (by simp at hn ⊢; tauto)
    · rw [v1]; show Rs.eqIgnoreCase "DATUM" n = false; clear * - hn; revert n; decide
  · refine x5_child_of keyword [x5_q name, dn, pn] _ _ _ (fun b hb n hn => ?_) ⟨"CS", by simp, by rw [v3]; show Rs.eqIgnoreCase "CS" "CS" = true; decide⟩
    rw [show n = "CS" by simpa using hn]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hq _ (by simp)
    · rw [v1]; show Rs.eqIgnoreCase "DATUM" _ = false; decide
    · rw [v2]; show Rs.eqIgnoreCase "PRIMEM" _ = false; decide
  · unfold WktNode.children_named x5_crs_node
    have w1 : ci_eq (α := α) "DATUM" "AXIS" = false := by show Rs.eqIgnoreCase _ _ = false; decide
    have w2 : ci_eq (α := α) "PRIMEM" "AXIS" = false := by show Rs.eqIgnoreCase _ _ = false; decide
    have w3 : ci_eq (α := α) "CS" "AXIS" = false := by show Rs.eqIgnoreCase _ _ = false; decide
    have w4 : axs.filter (fun c => ci_eq (α := α) c.value "AXIS") = axs := by
      rw [List.filter_eq_self]; intro c hc; rw [v4 c hc]; show Rs.eqIgnoreCase _ _ = true; decide
    have w5 : (ids.map (x5_id_node α)).filter (fun c => ci_eq (α := α) c.value "AXIS") = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      show ¬ Rs.eqIgnoreCase "ID" "AXIS" = true; decide
    rw [List.filter_toArray]
    simp only [List.cons_append, List.filter_cons, List.filter_append, hq "AXIS" (by simp), v1, v2, v3, w1, w2, w3, w4, w5, Bool.false_eq_true, ite_false, List.append_nil]
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · rw [v1]; decide
    · rw [v2]; decide
    · rw [v3]; decide
    · rw [v4 c hc]; decide

/-- What WKT 2 keeps of a geographic CRS: its name and identifiers, its datum with the prime meridian, its axes with their
units. When the CRS has an identifier, the codes of what is inside go. -/
def x5_geographic_kept (p : WktParser α) (recent : Bool) (c : Identified α) (d : GeodeticReferenceFrame α) (axes : List (X5Slot × UnitOfMeasure α)) : GeographicCRS α :=
  { identified := { Identified.named (α := α) c.name with identifiers := c.identifiers }
    datum := some (if c.identifiers = #[] then x5_datum_kept p recent d (x5_meridian_kept d.prime_meridian) else x5_datum_kept p recent (x5_bare_datum d) (x5_meridian_kept (x5_bare_meridian d.prime_meridian)))
    ensemble := none
    coordinate_system := { identified := Identified.default' (α := α), axes := (axes.map fun a => x5_axis (a.1, if c.identifiers = #[] then a.2 else x5_uncoded a.2)).toArray }
    implicit_cs := false }

private def x5_meridian_node (g : WktFormatter α) (m : PrimeMeridian α) : WktNode :=
  ⟨"PRIMEM", (x5_q (PrimeMeridian.name (α := α) m) :: ([x5_num g m.longitude.value, x5_unit_node g "ANGLEUNIT" m.longitude.unit (m.identified.identifiers = #[])] ++ m.identified.identifiers.toList.map (x5_id_node α))).toArray⟩

private theorem x5_build_geographic (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (h1 : p.towgs84 = #[]) (h2 : p.grids = "") (g : WktFormatter α) (keyword : String) (hk : keyword = "GEOGCRS" ∨ keyword = "GEODCRS")
    (c : Identified α) (name : X5Name c.name) (hi : ∀ i ∈ c.identifiers, X5Plain i) (d : GeodeticReferenceFrame α) (hd : X5Datum g d) (m : PrimeMeridian α) (m' : PrimeMeridian α)
    (prime : ∀ u, WktParser.build_prime_meridian p (x5_meridian_node g m) u = .ok (m', p))
    (earth : (x5_ellipsoid_kept p d.ellipsoid).body = "Earth" ∨ PrimeMeridian.name (α := α) m' ≠ "Greenwich")
    (hide has : Bool) (axes : List (X5Slot × UnitOfMeasure α)) (size : axes.length = 2 ∨ axes.length = 3)
    (hu : ∀ a ∈ axes, X5Unit g (x5_kind a.1) a.2) (n : ℕ) :
    WktParser.build_geodetic_crs.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) p
      (x5_crs_node α keyword c.name (x5_datum_node g d :: x5_meridian_node g m :: ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ :: x5_axis_nodes g hide has axes) c.identifiers.toList) =
      .ok (.Crs (.Geographic
        { identified := { Identified.named (α := α) c.name with identifiers := c.identifiers }, datum := some (x5_datum_kept p g.keywords_2019 d m'), ensemble := none
          coordinate_system := { identified := Identified.default' (α := α), axes := (axes.map fun a => x5_axis (a.1, x5_unit_left has a.2)).toArray }, implicit_cs := false }), p) := by
  have axis_values : ∀ c ∈ x5_axis_nodes g hide has axes, c.value = "AXIS" := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc
    rfl
  obtain ⟨datum, meridian, system, named, parts⟩ := x5_crs_found (α := α) keyword c.name (x5_datum_node g d) (x5_meridian_node g m) ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ (x5_axis_nodes g hide has axes) c.identifiers.toList rfl rfl rfl axis_values
  have absent := x5_absent (α := α) keyword c.name _ c.identifiers.toList parts
  have no_unit := x5_no_unit p keyword c.name _ c.identifiers.toList parts
  have kw : ∀ w ∈ ["GEOGCS", "GEOCCS", "CONVERSION", "PROJCS", "BASEGEODCRS"], ci_eq (α := α) keyword w = false := by
    intro w hw
    show Rs.eqIgnoreCase _ _ = false
    revert w; rcases hk with rfl | rfl <;> decide
  have props := x5_build_props p _ _ (x5_properties p hp he keyword (by intro w hw; refine kw w ?_; clear parts absent no_unit kw; revert w; decide) c.name name.live name.plain
    (x5_datum_node g d :: x5_meridian_node g m :: ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ :: x5_axis_nodes g hide has axes)
    (by
      intro c hc w hw
      have h := parts c hc
      show Rs.eqIgnoreCase _ _ = false
      generalize c.value = v at h
      clear * - h hw
      revert v w; decide) c.identifiers.toList (fun i h => hi i (by simpa using h)))
  have built := x5_build_datum p hp he g d hd m' earth
  have cs := x5_build_cs p hp he g hide has axes size hu (x5_crs_node α keyword c.name (x5_datum_node g d :: x5_meridian_node g m :: ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ :: x5_axis_nodes g hide has axes) c.identifiers.toList) hk named (no_unit _)
  have value : (x5_crs_node α keyword c.name (x5_datum_node g d :: x5_meridian_node g m :: ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ :: x5_axis_nodes g hide has axes) c.identifiers.toList).value = keyword := rfl
  have no1 := absent #["ENSEMBLE"] (by decide)
  have no2 := absent #["DYNAMIC"] (by decide)
  change WktParser.build_properties p (x5_crs_node α _ _ _ _) = _ at props
  generalize x5_crs_node α keyword c.name (x5_datum_node g d :: x5_meridian_node g m :: ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ :: x5_axis_nodes g hide has axes) c.identifiers.toList = node at *
  have base : ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part2.iso19111_wkt_import_WktParser_geocentric_cs_of_base_id p node = (none, p) := by
    show WktParser.geocentric_cs_of_base_id.once (Gen.crs.ignf_definition.deep (α := α) n) p node = _
    unfold WktParser.geocentric_cs_of_base_id.once; simp only [Id.run, hp]; rfl
  have same : ∀ crs, ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part2.iso19111_wkt_import_WktParser_reconcile_geographic_id p crs node = (p, crs) := by
    intro crs
    show WktParser.reconcile_geographic_id.once (Gen.crs.ignf_definition.deep (α := α) n) p crs node = _
    unfold WktParser.reconcile_geographic_id.once; simp only [Id.run, hp]; rfl
  unfold WktParser.build_geodetic_crs.once
  simp only [datum, no1, no2, props, system, meridian, value, no_unit, prime, built, cs, base, same, he, h1, h2, kw _ (by simp : "GEOCCS" ∈ _), kw _ (by simp : "GEOGCS" ∈ _), kw _ (by simp : "BASEGEODCRS" ∈ _),
    Option.isNone_some, Option.isSome_none, Option.map_none, Option.getD_none, Option.getD_some, Option.filter_none, Bool.false_eq_true, false_and, and_false, ite_false, bind, Except.bind, pure, Except.pure, x5_identified,
    show (#[] : Array α).isEmpty = true from rfl, show "".isEmpty = true from rfl, not_true_eq_false, ite_self, Bool.false_and]

/-- A prime meridian that WKT 2 can hold: neither Paris nor one of those whose longitude the reader corrects by the name. -/
structure X5Meridian (g : WktFormatter α) (m : PrimeMeridian α) : Prop where
  name : X5Name (PrimeMeridian.name (α := α) m)
  own : PrimeMeridian.name (α := α) m ≠ "Paris" ∧ dms_prime_meridian (α := α) (PrimeMeridian.name (α := α) m) = none
  ids : ∀ i ∈ m.identified.identifiers, X5Plain i
  unit : X5Unit g .Angular m.longitude.unit
  named : m.longitude.unit.name ≠ ""
  longitude : X5Kept g m.longitude.value

/-- A geographic CRS that WKT 2 can hold: a static datum, two or three axes among latitude, longitude and ellipsoidal height,
in any order and each in its own unit, no area of use and no remark. -/
structure X5Geographic (g : WktFormatter α) (p : WktParser α) (crs : GeographicCRS α) (d : GeodeticReferenceFrame α) (axes : List (X5Slot × UnitOfMeasure α)) : Prop where
  name : X5Name crs.identified.name
  ids : ∀ i ∈ crs.identified.identifiers, X5Plain i
  usage : crs.identified.domains = #[] ∧ crs.identified.remarks = ""
  datum : crs.datum = some d ∧ crs.ensemble = none ∧ X5Datum g d
  meridian : X5Meridian g d.prime_meridian
  earth : (x5_ellipsoid_kept p d.ellipsoid).body = "Earth" ∨ PrimeMeridian.name (α := α) d.prime_meridian ≠ "Greenwich"
  system : crs.coordinate_system.axes = (axes.map x5_axis).toArray
  size : axes.length = 2 ∨ axes.length = 3
  units : ∀ a ∈ axes, X5Unit g (x5_kind a.1) a.2

private theorem x5_meridian_says (g : WktFormatter α) (m : PrimeMeridian α) (h : X5Meridian g m) : X5Says α 4 (x5_meridian_node g m) (x5_node "PRIMEM" (x5_meridian_kids g m)) := by
  refine x5_says_node 3 "PRIMEM" (x5_mark_word _ (by decide)) _ _ (by simp) ?_
  have ma := x5_kept_mark h.longitude
  exact .cons (x5_says_leaf 3 (by omega) _ _ (x5_escape_q _)) (.cons (x5_says_leaf 3 (by omega) _ _ (x5_mark_leaf ma.1 ma.2).1)
    (.cons (x5_unit_says _ _ (by decide) _ h.unit.factor.choose_spec.1 _) (x5_ids_say _)))

private theorem x5_axis_says (g f : WktFormatter α) (num : ∀ v : α, format_number v f = format_number v g) (hide : Bool) (i : ℕ) (hi : i < 3) (a : X5Slot × UnitOfMeasure α) (h : X5Unit g (x5_kind a.1) a.2) :
    X5Says α 4 (x5_axis_node g hide (x5_has f) i a) (x5_node "AXIS" [x5_quoted (x5_axis_words hide a.1).1, (x5_axis_words hide a.1).2.1, x5_node "ORDER" [toString ((i : ℤ) + 1)], x5_unit_shown f (x5_axis_words hide a.1).2.2 a.2]) := by
  refine x5_says_node 3 "AXIS" (x5_mark_word _ (by decide)) _ _ (by simp) ?_
  have plain : escape_quoted (α := α) (toString ((i : ℤ) + 1)) = toString ((i : ℤ) + 1) := by
    refine x5_mark_word _ ?_
    interval_cases i <;> decide
  have unit := x5_unit_says g (x5_axis_words hide a.1).2.2 (by cases a.1 <;> simp [x5_axis_words]) a.2 h.factor.choose_spec.1 (x5_has f = false)
  unfold x5_unit_shown
  rw [num]
  exact .cons (x5_says_leaf 3 (by omega) _ _ (x5_escape_q _)) (.cons (x5_says_leaf 3 (by omega) _ _ (x5_mark_word _ (by cases a.1 <;> simp [x5_axis_words])))
    (.cons (x5_says_node 2 "ORDER" (x5_mark_word _ (by decide)) [_] _ (by simp) (.cons (x5_says_leaf 2 (by omega) _ _ plain) .nil)) (.cons unit .nil)))

private theorem x5_object (p : WktParser α) (node : WktNode) (kw : is_geodetic_keyword (α := α) node.value = true) (base : WktNode.child (α := α) node #["BASEGEOGCRS", "BASEGEODCRS"] = none) (r : WktObject α) (n : ℕ)
    (read : WktParser.build_geodetic_crs.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) p node = .ok (r, p)) : WktParser.build_object.once (Gen.crs.ignf_definition.deep (α := α) (n + 2)) p node = .ok (r, p) := by
  have inner : ((Gen.crs.ignf_definition.deep (α := α) (n + 2)) ()).part2.iso19111_wkt_import_WktParser_build_geodetic_crs p node = .ok (r, p) := read
  unfold WktParser.build_object.once
  simp only [kw, base, inner, ite_true, Option.isSome_none, Bool.false_eq_true, ite_false]
  rfl

/-- A geographic CRS written in WKT 2 on one line reads back: the text is that of a tree from which the reader makes a
geographic CRS of the same name and identifiers, on the same datum, ellipsoid and prime meridian, with the same axes in the
same order and in the same units. For a CRS that WKT 2 can hold, in the 2015 and in the 2019 edition; no database, no ESRI
text, nothing left in the reader from another text. -/
theorem x5_geographic_reads_back (year : Bool) (p : WktParser α) (hp : p.db = none) (he : p.esri = false) (h1 : p.towgs84 = #[]) (h2 : p.grids = "") (crs : GeographicCRS α) (d : GeodeticReferenceFrame α)
    (axes : List (X5Slot × UnitOfMeasure α)) (h : X5Geographic (x5_writer α year) p crs d axes) :
    ∃ tree, (export_geographic crs (x5_writer α year)).map (·.result) = .ok (WktNode.to_wkt (α := α) tree) ∧
      WktParser.build_object p tree = .ok (.Crs (.Geographic (x5_geographic_kept p year crs.identified d axes)), p) := by
  obtain ⟨c, od, oe, ⟨cs, ca⟩, implicit⟩ := crs
  obtain ⟨name, ids, usage, ⟨rfl, rfl, datum⟩, meridian, earth, rfl, size, units⟩ := h
  dsimp only at name ids usage ⊢
  have edition : (x5_writer α year).keywords_2019 = year := by cases year <;> rfl
  have bare_m : X5Meridian (x5_writer α year) (if c.identifiers = #[] then d.prime_meridian else x5_bare_meridian d.prime_meridian) := by
    split_ifs
    · exact meridian
    · exact ⟨meridian.name, meridian.own, fun i hi => by simp [x5_bare_meridian] at hi, ⟨meridian.unit.kind, meridian.unit.factor, fun _ => rfl⟩, meridian.named, meridian.longitude⟩
  have bare_d : X5Datum (x5_writer α year) (if c.identifiers = #[] then d else x5_bare_datum d) := by
    split_ifs
    · exact datum
    · exact ⟨datum.name, datum.own, fun i hi => by simp [x5_bare_datum] at hi, x5_figure_bare datum.ellipsoid, datum.epoch, datum.still⟩
  have has := x5_has_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)
  rw [x5_writer_has, Bool.or_false] at has
  have written := x5_export_geographic year cs axes size (fun a ha => (units a ha).kind) c usage d datum.name.some' datum.still datum.ellipsoid.name.some' (by rw [datum.ellipsoid.unit.kind]; decide)
    meridian.name.some' (by rw [meridian.unit.kind]; decide) implicit
  have read := x5_build_geographic p hp he h1 h2 (x5_writer α year) (if year = true then "GEOGCRS" else "GEODCRS") (by cases year <;> simp) c name ids _ bare_d _ _
    (fun u => x5_build_meridian p hp he _ _ bare_m.name.live bare_m.name.plain bare_m.own.1 bare_m.own.2 bare_m.ids bare_m.unit bare_m.named bare_m.longitude u)
    (by split_ifs <;> exact earth) (x5_hides axes) (!c.identifiers.isEmpty) axes size units 999998
  have kw : is_geodetic_keyword (α := α) (if year = true then "GEOGCRS" else "GEODCRS") = true := by
    unfold is_geodetic_keyword matches_any ci_eq
    rw [← Array.any_toList]
    cases year <;> decide
  have base := x5_absent (α := α) (if year = true then "GEOGCRS" else "GEODCRS") c.name _ c.identifiers.toList
    (x5_crs_found (α := α) (if year = true then "GEOGCRS" else "GEODCRS") c.name (x5_datum_node (x5_writer α year) (if c.identifiers = #[] then d else x5_bare_datum d))
      (x5_meridian_node (x5_writer α year) (if c.identifiers = #[] then d.prime_meridian else x5_bare_meridian d.prime_meridian)) ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩
      (x5_axis_nodes (x5_writer α year) (x5_hides axes) (!c.identifiers.isEmpty) axes) c.identifiers.toList rfl rfl rfl
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc; rfl)).2.2.2.2 #["BASEGEOGCRS", "BASEGEODCRS"] (by decide)
  obtain ⟨node, hn⟩ : ∃ node, x5_crs_node α (if year = true then "GEOGCRS" else "GEODCRS") c.name (x5_datum_node (x5_writer α year) (if c.identifiers = #[] then d else x5_bare_datum d) ::
      x5_meridian_node (x5_writer α year) (if c.identifiers = #[] then d.prime_meridian else x5_bare_meridian d.prime_meridian) :: ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ ::
      x5_axis_nodes (x5_writer α year) (x5_hides axes) (!c.identifiers.isEmpty) axes) c.identifiers.toList = node := ⟨_, rfl⟩
  have value : node.value = if year = true then "GEOGCRS" else "GEODCRS" := by rw [← hn]; rfl
  rw [hn] at base read
  refine ⟨node, written.trans ?_, ?_⟩
  rotate_left
  · have kept : x5_geographic_kept p year c d axes = { identified := { Identified.named (α := α) c.name with identifiers := c.identifiers }
                                                       datum := some (x5_datum_kept p (x5_writer α year).keywords_2019 (if c.identifiers = #[] then d else x5_bare_datum d) (x5_meridian_kept (if c.identifiers = #[] then d.prime_meridian else x5_bare_meridian d.prime_meridian)))
                                                       ensemble := none, coordinate_system := { identified := Identified.default' (α := α), axes := (axes.map fun a => x5_axis (a.1, x5_unit_left (!c.identifiers.isEmpty) a.2)).toArray }, implicit_cs := false } := by
      unfold x5_geographic_kept x5_unit_left
      rw [edition]
      by_cases k : c.identifiers = #[] <;> simp [k]
    rw [kept]
    exact x5_object p node (by rw [value]; exact kw) base _ 999998 read
  · rw [← hn]
    refine congrArg Except.ok (Eq.symm ?_)
    refine x5_says_top 7 (by omega) _ _ ?_
    unfold x5_crs_node
    refine x5_says_node 6 _ (x5_mark_word _ ?_) _ _ (List.cons_ne_nil _ _) ?_
    · cases year <;> simp
    have axis_texts : List.Forall₂ (X5Says α 6) (x5_axis_nodes (x5_writer α year) (x5_hides axes) (!c.identifiers.isEmpty) axes) (x5_axis_texts (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) (x5_hides axes) axes) := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [x5_axis_nodes, x5_axis_texts], fun i h1 h2 => ?_⟩
      have hi : i < axes.length := by simpa [x5_axis_nodes] using h1
      have := x5_axis_says (x5_writer α year) (x5_up (x5_writer α year) #[] true (!c.identifiers.isEmpty)) (fun _ => rfl) (x5_hides axes) i (by rcases size with s | s <;> omega) axes[i] (units _ (List.getElem_mem _))
      rw [has] at this
      simp only [x5_axis_nodes, x5_axis_texts, List.get_eq_getElem, List.getElem_mapIdx]
      exact fun m hm => this m (by omega)
    have cs_text : X5Says α 6 ⟨"CS", #[⟨"ellipsoidal", #[]⟩, ⟨toString axes.length, #[]⟩]⟩ (x5_node "CS" ["ellipsoidal", toString axes.length]) := by
      refine x5_says_node 5 "CS" (x5_mark_word _ (by decide)) [_, _] _ (by simp) (.cons (x5_says_leaf 5 (by omega) _ _ (x5_mark_word _ (by decide))) (.cons (x5_says_leaf 5 (by omega) _ _ (x5_mark_word _ ?_)) .nil))
      rcases size with s | s <;> rw [s] <;> decide
    have ids_text : List.Forall₂ (X5Says α 6) (c.identifiers.toList.map (x5_id_node α)) (c.identifiers.toList.map fun i => x5_node "ID" (x5_id_kids (α := α) i)) :=
      (x5_ids_say _).imp fun _ _ h m hm => h m (by omega)
    exact .cons (x5_says_leaf 6 (by omega) _ _ (x5_escape_q (α := α) c.name)) (List.rel_append (.cons (fun m hm => x5_datum_says _ (x5_writer_has year) _ bare_d m (by omega))
      (.cons (fun m hm => x5_meridian_says _ _ bare_m m (by omega)) (.cons cs_text axis_texts))) ids_text)

private theorem x5_meridian_settles (m : PrimeMeridian α) : x5_meridian_kept (x5_meridian_kept m) = x5_meridian_kept m := by
  have ids : (x5_meridian_kept m).identified.identifiers = m.identified.identifiers := rfl
  have unit : (x5_meridian_kept m).longitude.unit = if m.identified.identifiers = #[] then m.longitude.unit else x5_uncoded m.longitude.unit := rfl
  rw [x5_meridian_kept, ids, unit]
  by_cases k : m.identified.identifiers = #[]
  · simp only [k, ite_true]; unfold x5_meridian_kept; simp only [k, ite_true]; rfl
  · simp only [k, ite_false]; unfold x5_meridian_kept; simp only [k, ite_false]; rfl

private theorem x5_datum_settles (p : WktParser α) (year : Bool) (d : GeodeticReferenceFrame α) (m m' : PrimeMeridian α) : x5_datum_kept p year (x5_datum_kept p year d m) m' = x5_datum_kept p year d m' := by
  have ids : (x5_datum_kept p year d m).identified.identifiers = d.identified.identifiers := rfl
  have ell : (if d.identified.identifiers = #[] then (x5_datum_kept p year d m).ellipsoid else x5_bare (x5_datum_kept p year d m).ellipsoid) = x5_ellipsoid_kept p (if d.identified.identifiers = #[] then d.ellipsoid else x5_bare d.ellipsoid) := by
    unfold x5_datum_kept
    by_cases k : d.identified.identifiers = #[] <;> simp only [k, ite_true, ite_false]
    rfl
  have epoch : (if year = true then (x5_datum_kept p year d m).identified.anchor_epoch else none) = if year = true then d.identified.anchor_epoch else none := by cases year <;> rfl
  rw [x5_datum_kept, ids, ell, epoch, (x5_ellipsoid_same_figure p _).2.2]
  rfl

/-- The geographic CRS read measures the same thing as the one written: each axis has the same name, direction and unit factor,
the ellipsoid the same size and flattening, the prime meridian the same longitude; and a second trip changes nothing. -/
theorem x5_geographic_same_place (p : WktParser α) (year : Bool) (crs : GeographicCRS α) (d : GeodeticReferenceFrame α) (axes : List (X5Slot × UnitOfMeasure α)) (h : crs.coordinate_system.axes = (axes.map x5_axis).toArray) :
    let read := x5_geographic_kept p year crs.identified d axes
    (read.coordinate_system.axes.map fun a => (a.name, a.direction, a.unit.factor)) = (crs.coordinate_system.axes.map fun a => (a.name, a.direction, a.unit.factor)) ∧
    ∃ e, read.datum = some e ∧ Measure.si_value (α := α) e.ellipsoid.semi_major = Measure.si_value (α := α) d.ellipsoid.semi_major ∧
      Ellipsoid.inverse_flattening' (α := α) e.ellipsoid = Ellipsoid.inverse_flattening' (α := α) d.ellipsoid ∧
      Measure.si_value (α := α) e.prime_meridian.longitude = Measure.si_value (α := α) d.prime_meridian.longitude ∧
      x5_geographic_kept p year read.identified e (axes.map fun a => (a.1, if crs.identified.identifiers = #[] then a.2 else x5_uncoded a.2)) = read := by
  have longitude : ∀ m : PrimeMeridian α, Measure.si_value (α := α) (x5_meridian_kept m).longitude = Measure.si_value (α := α) m.longitude := by
    intro m; unfold Measure.si_value x5_meridian_kept; by_cases k : m.identified.identifiers = #[] <;> simp [k, x5_uncoded]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [h]
    unfold x5_geographic_kept
    simp only [List.map_toArray, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    obtain ⟨s, u⟩ := a
    cases s <;> by_cases k : crs.identified.identifiers = #[] <;> simp [k, x5_axis, x5_uncoded]
  · by_cases k : crs.identified.identifiers = #[]
    · refine ⟨x5_datum_kept p year d (x5_meridian_kept d.prime_meridian), by simp [x5_geographic_kept, k], ?_, ?_, longitude _, ?_⟩
      · by_cases l : d.identified.identifiers = #[] <;> simp only [x5_datum_kept, l, ite_true, ite_false]
        · exact (x5_ellipsoid_same_figure p d.ellipsoid).1
        · exact (x5_ellipsoid_same_figure p (x5_bare d.ellipsoid)).1
      · by_cases l : d.identified.identifiers = #[] <;> simp only [x5_datum_kept, l, ite_true, ite_false] <;> rfl
      · unfold x5_geographic_kept
        simp only [k, ite_true, List.map_map]
        rw [x5_datum_settles]
        show GeographicCRS.mk _ (some (x5_datum_kept p year d (x5_meridian_kept (x5_meridian_kept d.prime_meridian)))) _ _ _ = _
        rw [x5_meridian_settles]
        rfl
    · refine ⟨x5_datum_kept p year (x5_bare_datum d) (x5_meridian_kept (x5_bare_meridian d.prime_meridian)), by simp [x5_geographic_kept, k], ?_, ?_, longitude _, ?_⟩
      · exact (x5_ellipsoid_same_figure p (x5_bare (x5_bare d.ellipsoid))).1
      · rfl
      · unfold x5_geographic_kept
        simp only [k, ite_false, List.map_map]
        have again := x5_datum_settles p year (x5_bare_datum d) (x5_meridian_kept (x5_bare_meridian d.prime_meridian)) (x5_meridian_kept (x5_bare_meridian d.prime_meridian))
        have m1 : x5_meridian_kept (x5_bare_meridian (x5_datum_kept p year (x5_bare_datum d) (x5_meridian_kept (x5_bare_meridian d.prime_meridian))).prime_meridian) = x5_meridian_kept (x5_bare_meridian d.prime_meridian) := x5_meridian_settles (x5_bare_meridian d.prime_meridian)
        have m2 : x5_bare_datum (x5_datum_kept p year (x5_bare_datum d) (x5_meridian_kept (x5_bare_meridian d.prime_meridian))) = x5_datum_kept p year (x5_bare_datum d) (x5_meridian_kept (x5_bare_meridian d.prime_meridian)) := rfl
        rw [m1, m2, again]
        rfl

end ProjModel.X5Wkt
