import ProjProofs.Reals
import ProjModel.Gen.api.point
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.proj.bounds.s00
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.convmethod.s01
import ProjModel.Gen.iso19111.shared.s02

/-! # Points, connections to the database, and the accuracy a chain stores -/

namespace ProjModel.S6Small

open ProjModel

variable {α : Type} [Num α]

/-! ### Points -/

/-- A pair gives a point with these two coordinates, at height 0 and without a time; the default point is that of the pair (0, 0). -/
theorem s6_point_of_pair (x y : α) :
    let p := Gen.api.point.Point.from_TupleFF (x, y)
    (p.x = x ∧ p.y = y ∧ p.z = (0.0 : α) ∧ p.t = Num.infinity) ∧
      Gen.api.point.Point.default' (α := α) = Gen.api.point.Point.from_TupleFF ((0.0 : α), (0.0 : α)) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- An index becomes the real number of the same value: the order of the indices is kept and no two of them meet. -/
theorem s6_index_f64 (i j : Int) :
    (Gen.proj.bounds.index_f64 i : ℝ) = i ∧ ((Gen.proj.bounds.index_f64 i : ℝ) < Gen.proj.bounds.index_f64 j ↔ i < j)
      ∧ ((Gen.proj.bounds.index_f64 i : ℝ) = Gen.proj.bounds.index_f64 j ↔ i = j) := by
  unfold Gen.proj.bounds.index_f64
  simp only [num_ofInt]
  exact ⟨trivial, Int.cast_lt, Int.cast_inj⟩

/-! ### The stored accuracy -/

private theorem s6_isSome_locate (p l : List Char) (k : Nat) (n : String) (hn : n.toList = p) :
    (Rs.locate (Rs.pStr n) l k).isSome = true ↔ p <:+: l := by
  subst hn
  induction l generalizing k with
  | nil =>
    unfold Rs.locate Rs.pStr
    cases h : n.toList <;> simp
  | cons c t ih =>
    unfold Rs.locate
    by_cases h : n.toList.isPrefixOf (c :: t) = true
    · simp only [Rs.pStr, h, ite_true, Option.isSome_some, true_iff]
      exact (List.isPrefixOf_iff_prefix.1 h).isInfix
    · have hp : ¬ n.toList <+: c :: t := fun q => h (List.isPrefixOf_iff_prefix.2 q)
      have e : Rs.pStr n (c :: t) = none := by simp only [Rs.pStr, ite_eq_right h]
      rw [e]
      dsimp only
      rw [ih, List.infix_cons_iff]
      exact ⟨.inr, fun q => q.resolve_left hp⟩

private theorem s6_contains_nines (s : String) :
    Rs.contains s (Rs.pStr "9999999999") = true ↔ (List.replicate 10 '9') <:+: s.toList :=
  s6_isSome_locate _ _ _ _ (by rfl)

seal Rs.parseF Rs.contains in
/-- The accuracy is written with 15 digits, or with 14 when ten 9 in a row are in the text, and read back; it is kept as it is when
the text is not a number. -/
theorem s6_stored_accuracy (a : α) :
    let back := fun s : String => match (Rs.parseF s : Except Unit α) with | .ok v => v | .error _ => a
    ((List.replicate 10 '9') <:+: (Num.expo 14 a).toList → Gen.iso19111.compound.stored_accuracy a = back (Num.expo 13 a)) ∧
      (¬ (List.replicate 10 '9') <:+: (Num.expo 14 a).toList → Gen.iso19111.compound.stored_accuracy a = back (Num.expo 14 a)) := by
  intro back
  have key := s6_contains_nines (Num.expo 14 a)
  have rd : ∀ s : String, ((Rs.parseF s : Except Unit α).toOption.getD a) = back s := by
    intro s
    simp only [back]
    cases (Rs.parseF s : Except Unit α) <;> rfl
  have body : Gen.iso19111.compound.stored_accuracy a
      = back (if Rs.contains (Num.expo 14 a) (Rs.pStr "9999999999") = true then Num.expo 13 a else Num.expo 14 a) := by
    rw [← rd]; rfl
  rw [body]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (key.2 h)]
  · rw [ite_eq_right (fun k => h (key.1 k))]

/-! ### Values and shared CRSs -/

/-- A measure becomes a parameter value that holds it; a CRS stored by an operation is the CRS given. -/
theorem s6_values (m m' : Gen.iso19111.model.Measure α) (c : Gen.iso19111.model.Crs α) :
    (Gen.iso19111.convmethod.passthrough m = Gen.iso19111.convmethod.passthrough m' ↔ m = m') ∧
      Gen.iso19111.convmethod.passthrough m = .Measure m ∧ c.share = c :=
  ⟨⟨fun h => by cases h; rfl, fun h => by rw [h]⟩, rfl, rfl⟩

/-- Outside of a search nothing is registered, so that a search starts from 0 whatever CRSs it is given, and leaving it keeps that mark. -/
theorem s6_registry (crs : Array (Gen.iso19111.model.Crs α)) (s : Gen.iso19111.shared.Scope) :
    Gen.iso19111.shared.is_registered (α := α) = false ∧ (Gen.iso19111.shared.enter crs).registered_before = 0 ∧
      (s.drop (α := α)).registered_before = s.registered_before :=
  ⟨rfl, rfl, rfl⟩

/-! ### Connections -/

open Gen.projdb Gen.outside

/-- Each way to open the database read only answers, and its connection gives a recorded query its rows, one for one and cell for cell; a
query that is not recorded is an error and not an empty answer. -/
theorem s6_connections (k : Except DbFail (Connection α))
    (h : k = read_only_connection ∨ k = open_connection ∨ k = take_spare) :
    ∃ c, k = .ok c ∧ ∀ sql params,
      (∀ rows, recorded sql params = some rows →
        ∃ out, c.ask sql params = .ok out ∧ out.size = rows.size ∧
          ∀ i (hi : i < rows.size) (ho : i < out.size), out[i].cells = rows[i].map (cell_of (α := α))) ∧
      (recorded sql params = none → ∃ e, c.ask sql params = .error e) := by
  refine ⟨embedded, by rcases h with rfl | rfl | rfl <;> rfl, fun sql params => ⟨fun rows hr => ?_, fun hr => ?_⟩⟩
  · refine ⟨rows.map fun row => { cells := row.map fun cell => cell_of cell }, ?_, by simp, ?_⟩
    · simp only [embedded, hr]
    · intro i hi ho
      simp
  · exact ⟨SqlError.Other "the query is not in the record", by simp only [embedded, hr]⟩

/-- A session starts empty; there is no connection shared between threads; the slot of the process holds what opening the embedded
database gives, the connection or the error. -/
theorem s6_sessions :
    ((Session.new (α := α)).depth = 0 ∧ (Session.new (α := α)).primary = none ∧ (Session.new (α := α)).spares = #[]) ∧
      shared_read_only (α := α) = .ok none ∧ (∀ c, slot (α := α) = .ok c ↔ open_embedded (α := α) = .ok c) ∧
      ∀ e, slot (α := α) = .error e ↔ open_embedded (α := α) = .error e :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end ProjModel.S6Small
