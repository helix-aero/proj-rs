import ProjProofs.LemmasC
import ProjProofs.Core.M6CrsSteps
import ProjModel.Gen.crs.s01
import ProjModel.Gen.crs.s07

/-! # `crs`: what is read of `proj.db`

Over any `Num`. The rows of the database are not in the model: a statement here holds for every row. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6CrsRows

open Gen.crs LotC

variable {α : Type} [Num α]

/-- A value read by `query_row` was read in the first row answered. -/
theorem of_query {T : Type} [Inhabited T] {c : Gen.outside.Connection α} {sql : String} {ps : Array (Gen.outside.ValueRef α)}
    {read : Gen.outside.Row α → Except Gen.outside.SqlError T} {v : T} (h : c.query_row sql ps read = .ok v) :
    ∃ rows row, c.ask sql ps = .ok rows ∧ Rs.getO rows 0 = some row ∧ read row = .ok v := by
  unfold Gen.outside.Connection.query_row at h
  obtain ⟨rows, h1, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · next row hr => exact ⟨rows, row, h1, hr, h⟩
  · cases h

/-- The figure of the Earth of a CRS is read in the first row the base answers for its code: both axes are multiplied by the same factor, the one of their
unit (1 when there is none), and the flattening is the one of the row. -/
theorem n6_earth_of (c : Gen.outside.Connection α) (code : Int) (e : Earth α) (h : earth_of c code = .ok e) :
    ∃ sql rows row f a b, c.ask sql #[.Integer code] = .ok rows ∧ Rs.getO rows 0 = some row ∧ column_f64_opt (α := α) row 3 = .ok f ∧ column_f64 (α := α) row 0 = .ok a ∧ column_f64_opt (α := α) row 2 = .ok b ∧
      column_f64_opt (α := α) row 1 = .ok e.rf ∧ e.a = a * f.getD 1.0 ∧ e.b = b.map (· * f.getD 1.0) := by
  unfold earth_of at h
  obtain ⟨rows, row, q, q', h⟩ := of_query h
  obtain ⟨f, h1, h⟩ := bind_eq_ok h
  obtain ⟨a, h2, h⟩ := bind_eq_ok h
  obtain ⟨rf, h3, h⟩ := bind_eq_ok h
  obtain ⟨b, h4, h⟩ := bind_eq_ok h
  cases h
  exact ⟨_, rows, row, f, a, b, q, q', h1, h2, h4, h3, rfl, rfl⟩

/-- What is loaded for a code is a geodetic or a projected CRS, read by the function of its table; any other table is refused. -/
theorem n6_load_crs (c : Gen.outside.Connection α) (code : Int) (l : Loaded) (h : load_crs c code = .ok l) :
    (∃ t, load_geodetic c code t = .ok l) ∨ load_projected c code = .ok l := by
  unfold load_crs at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · split at h
    · exact .inl ⟨_, h⟩
    · exact .inr h
    · cases h
  · cases h

/-- A projected CRS loaded is said to be one: the figure of the Earth of its base CRS was read, and its text went through `with_linear_unit`. -/
theorem n6_load_projected (c : Gen.outside.Connection α) (code : Int) (l : Loaded) (h : load_projected c code = .ok l) :
    l.kind = .Projected ∧ ∃ base e d, earth_of c base = .ok e ∧ with_linear_unit c code d = .ok l.definition := by
  unfold load_projected at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · obtain ⟨u, _, h⟩ := bind_eq_ok h
          obtain ⟨e, h2, h⟩ := bind_eq_ok h
          obtain ⟨d, h3, h⟩ := bind_eq_ok h
          cases h
          exact ⟨rfl, _, e, _, h2, h3⟩
        · cases h
    · split at h
      · obtain ⟨b, _, h⟩ := bind_eq_ok h
        obtain ⟨u, _, h⟩ := bind_eq_ok h
        obtain ⟨e, h2, h⟩ := bind_eq_ok h
        obtain ⟨d, _, h⟩ := bind_eq_ok h
        obtain ⟨d', h3, h⟩ := bind_eq_ok h
        cases h
        exact ⟨rfl, _, e, _, h2, h3⟩
      · cases h
  · cases h

end ProjModel.N6CrsRows
