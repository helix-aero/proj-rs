import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s10

/-! # Grids: how one is read from the disk, and what a step of grids is made of -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.R4Grids

open Gen.projections.gridshift LotC

variable {α : Type} [Num α]

/-- What the reading of a local grid gives, whatever it gives. By pieces: images of a TIFF, of the file that the name leads to.
Whole: the bytes of the grid, only when it could not be read by pieces. The one failure is that the grid is missing, and
then there are no bytes for this name. -/
theorem r4_read_local (name : String) (r : Except Fail (Source α)) (h : read_local (α := α) name = r) :
    (∃ path file images, Gen.gridpath.resolve (α := α) name = some path ∧ Gen.grid_file.LocalFile.open' (α := α) path = .ok file ∧
      geotiff.load_lazy (α := α) (.Local file) = .ok (some images) ∧ r = .ok (.Tiles images)) ∨
    ((∀ path file images, Gen.gridpath.resolve (α := α) name = some path → Gen.grid_file.LocalFile.open' (α := α) path = .ok file →
      geotiff.load_lazy (α := α) (.Local file) ≠ .ok (some images)) ∧
      ((∃ bytes, Gen.gridpath.read (α := α) name = some bytes ∧ r = .ok (.Bytes bytes)) ∨
       (Gen.gridpath.read (α := α) name = none ∧ r = .error .Missing))) := by
  have last : ∀ r, Rs.okOr (Option.map Source.Bytes (Gen.gridpath.read (α := α) name)) Fail.Missing = r →
      (∃ bytes, Gen.gridpath.read (α := α) name = some bytes ∧ r = .ok (.Bytes bytes)) ∨
       (Gen.gridpath.read (α := α) name = none ∧ r = (.error .Missing : Except Fail (Source α))) := by
    rintro r rfl
    cases Gen.gridpath.read (α := α) name with
    | none => exact .inr ⟨rfl, rfl⟩
    | some b => exact .inl ⟨b, rfl, rfl⟩
  unfold read_local at h
  cases h1 : Gen.gridpath.resolve (α := α) name with
  | none =>
    rw [h1] at h
    exact .inr ⟨fun p f i h => (by cases h), last r h⟩
  | some path =>
    rw [h1, Option.bind_some] at h
    cases h2 : Gen.grid_file.LocalFile.open' (α := α) path with
    | error e =>
      rw [h2] at h
      refine .inr ⟨fun p f i h h' => ?_, last r h⟩
      cases h; rw [h2] at h'; cases h'
    | ok file =>
      rw [h2] at h
      dsimp only [Except.toOption] at h
      cases h3 : geotiff.load_lazy (α := α) (.Local file) with
      | error e =>
        rw [h3] at h
        refine .inr ⟨fun p f i h h' => ?_, last r h⟩
        cases h; rw [h2] at h'; cases h'; rw [h3]; intro k; cases k
      | ok o =>
        cases o with
        | none =>
          rw [h3] at h
          refine .inr ⟨fun p f i h h' => ?_, last r h⟩
          cases h; rw [h2] at h'; cases h'; rw [h3]; intro k; cases k
        | some images =>
          rw [h3] at h
          exact .inl ⟨path, file, images, rfl, h2, h3, h.symm⟩

/-- The metadata of a file of grids: a text that is not empty is the one written for this very sample and this very key. -/
theorem r4_lookup (m : Array ((Int × String) × String)) (sample : Int) (key : String) (h : lookup (α := α) m sample key ≠ "") :
    ((sample, key), lookup (α := α) m sample key) ∈ m := by
  unfold lookup Rs.mapGet at h ⊢
  cases hf : m.find? (fun x => x.1 == (sample, key)) with
  | none => rw [hf] at h; exact absurd rfl h
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    have h1 := Array.find?_some hf
    have h2 := Array.mem_of_find?_eq_some hf
    have : e.1 = (sample, key) := by simpa using h1
    rw [← this]; exact h2

/-- `hgridshift` is made exactly when its grids are all there, its epoch is a number if given, and its end is a date. It then
works with these grids, on the ellipsoid of the step, from the epoch written, or 0. -/
theorem r4_horizontal (p : Gen.engine.Params) (f : Gen.engine.Frame α) (grids : String) (h : Horizontal α) :
    horizontal (α := α) p f grids = .ok h ↔
      ∃ sets epoch, load_all (α := α) grids (open_horizontal (α := α)) = .ok sets ∧ p.number (α := α) "t_epoch" = .ok epoch ∧
        parse_t_final (α := α) p = .ok h.t_final ∧ h.sets.grids = grids ∧ h.sets.current = some sets ∧
        h.sets.open' = open_horizontal (α := α) ∧ h.sets.network = Gen.network.context (α := α) ∧
        h.t_epoch = epoch.getD (0.0 : α) ∧ h.a = f.earth.a' ∧ h.es = f.earth.es' ∧ h.prepare = f.prepare := by
  unfold horizontal
  constructor
  · intro e
    obtain ⟨sets, h1, e⟩ := bind_eq_ok e
    obtain ⟨ep, h2, e⟩ := bind_eq_ok e
    obtain ⟨tf, h3, e⟩ := bind_eq_ok e
    cases e
    exact ⟨sets, ep, h1, h2, h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨sets, ep, h1, h2, h3, k⟩
    rw [h1, h2, h3]
    obtain ⟨⟨g1, g2, g3, g4⟩, _, _, _, _, _⟩ := h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := k
    rfl

/-- `vgridshift` is made exactly when its grids are all there, its factor and its epoch are numbers if given, and its end is
a date. It then works with these grids, on the ellipsoid of the step; without a factor, the heights of the grid are taken
away in the forward direction (-1). -/
theorem r4_vertical (p : Gen.engine.Params) (f : Gen.engine.Frame α) (grids : String) (h : Vertical α) :
    vertical (α := α) p f grids = .ok h ↔
      ∃ sets factor epoch, load_all (α := α) grids (open_vertical (α := α)) = .ok sets ∧ p.number (α := α) "multiplier" = .ok factor ∧
        p.number (α := α) "t_epoch" = .ok epoch ∧
        parse_t_final (α := α) p = .ok h.t_final ∧ h.sets.grids = grids ∧ h.sets.current = some sets ∧
        h.sets.open' = open_vertical (α := α) ∧ h.sets.network = Gen.network.context (α := α) ∧ h.multiplier = factor.getD (-1.0 : α) ∧
        h.t_epoch = epoch.getD (0.0 : α) ∧ h.a = f.earth.a' ∧ h.es = f.earth.es' ∧ h.prepare = f.prepare := by
  unfold vertical
  constructor
  · intro e
    obtain ⟨sets, h1, e⟩ := bind_eq_ok e
    obtain ⟨m, h2, e⟩ := bind_eq_ok e
    obtain ⟨ep, h3, e⟩ := bind_eq_ok e
    obtain ⟨tf, h4, e⟩ := bind_eq_ok e
    cases e
    exact ⟨sets, m, ep, h1, h2, h3, h4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨sets, m, ep, h1, h2, h3, h4, k⟩
    rw [h1, h2, h3, h4]
    obtain ⟨⟨g1, g2, g3, g4⟩, _, _, _, _, _, _⟩ := h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := k
    rfl

end ProjModel.R4Grids
