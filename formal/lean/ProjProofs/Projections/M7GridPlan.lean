import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.s05
import ProjModel.Gen.projections.gridshift.s10
import ProjModel.Gen.projections.polyhedral.s02

/-! The plan of a generic grid shift: which bands it reads, and when it is refused. -/

namespace ProjModel.Gen.projections.gridshift
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- A loop that leaves early only with "nothing" ends with no answer or with "nothing". -/
theorem m7_loop_none {β γ ρ : Type} (l : Array β) (b : γ)
    (f : β → Option (Option ρ) × γ → Id (ForInStep (Option (Option ρ) × γ)))
    (hf : ∀ x s, (∃ c, f x s = ForInStep.yield (none, c)) ∨ ∃ c, f x s = ForInStep.done (some none, c)) :
    (forIn (m := Id) l (none, b) f).1 = none ∨ (forIn (m := Id) l (none, b) f).1 = some none := by
  rw [← Array.forIn_toList]
  generalize l.toList = items
  induction items generalizing b with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    rcases hf x (none, b) with ⟨c, h⟩ | ⟨c, h⟩
    · rw [h]; exact ih c
    · rw [h]; exact Or.inr rfl

set_option maxHeartbeats 800000 in
/-- With `+no_z_transform` an accepted plan reads no height band, so the shift leaves the height alone. -/
theorem m7_plan_no_height (s : GridSet α) (id' : Int) (kind : String) (i : Interp) (p : Plan)
    (h : plan_for s id' kind i Height.Skip = some p) : p.z = none := by
  unfold plan_for at h
  simp only [Id.run] at h
  set r := forIn (m := Id) (Rs.rangeI 0 (Rs.idx s.nodes id').spp) _ _ with hr
  have q : r.1 = none ∨ r.1 = some none := by
    refine m7_loop_none _ _ _ ?_
    intro x t
    repeat' split
    all_goals first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩
  clear_value r
  clear hr
  obtain ⟨early, x, y, z, east⟩ := r
  simp only at q
  rcases q with rfl | rfl
  · simp only [pure, bind] at h
    (repeat' split at h) <;> cases h <;>
      first | rfl | exact absurd trivial (by assumption)
  · change (none : Option Plan) = some p at h
    cases h

/-- Whatever stops the grids from being read again during a computation, the answer is "network unavailable". -/
theorem m7_load_error (g : GridSets α) (e : Gen.engine.TransformError) :
    (g.load = .error e → e = Gen.engine.TransformError.NetworkUnavailable) := by
  unfold GridSets.load
  intro h
  revert h
  generalize (Gen.network.with_context (α := α) g.network fun _ => load_names (α := α) g.grids g.open') = r
  cases r <;> intro h <;> cases h
  rfl

/-- A grid read from a GeoTIFF image takes its name and its parent's name from the metadata of the image, and starts
with no child and nothing to inherit. -/
theorem m7_node_names (ifd : geotiff.RawIfd α) (h : Option (HorizSpec α)) (v : Option Int) :
    (node_from_ifd ifd h v).grid_name = lookup (α := α) ifd.meta' (-1) "grid_name" ∧
    (node_from_ifd ifd h v).parent_name = lookup (α := α) ifd.meta' (-1) "parent_grid_name" ∧
    (node_from_ifd ifd h v).children = #[] ∧ (node_from_ifd ifd h v).inherit = none ∧
    (node_from_ifd ifd h v).horizontal = h ∧ (node_from_ifd ifd h v).vertical = v := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.Gen.projections.gridshift

namespace ProjModel.Gen.projections.polyhedral
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- `tsea` without `+net` is `+net=tsea`; a net that is neither `tsea` nor `triangle` is refused by the name of the
key. -/
theorem m7_tsea_nets (p : Gen.engine.Params) :
    (p.text (α := α) "net" = none → p.flag (α := α) "net" = false → p.switch (α := α) "dual" = .ok false →
      ∃ s, tsea_spec (α := α) p = .ok s ∧ s.parents = TSEA (α := α) ∧ s.dual = false) ∧
    ∀ t, p.text (α := α) "net" = some t → t ≠ "tsea" → t ≠ "triangle" →
      tsea_spec (α := α) p = .error (Gen.engine.CreateError.IllegalValue "net") := by
  unfold tsea_spec
  constructor
  · intro h g d; simp [h, g, d]
  · intro t h h1 h2
    simp only [h]
    split <;> simp_all

end ProjModel.Gen.projections.polyhedral
