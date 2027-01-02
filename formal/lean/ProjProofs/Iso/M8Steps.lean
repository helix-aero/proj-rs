import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # Horizontal and vertical steps written as one operation -/

namespace ProjModel.M8Steps

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.compound

variable {α : Type} [Num α]

theorem based (r : Unit → Gen.crs.ignf_definition.Cycle α) (n : String) (s t : Crs α) (l : Array (CoordinateOperation α))
    (a : Option α) (p : ProjBased α) (o : CoordinateOperation α) (h : proj_based_operation.once r n s t l a p = some o) :
    ∃ k, o = .Concatenated k ∧ k.identified.name = n ∧ k.source = some s ∧ k.target = some t ∧ k.proj_based = some p := by
  unfold proj_based_operation.once at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  cases h
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- `combine` needs a geographic target. -/
theorem m8_combine (s t : Crs α) (h v : CoordinateOperation α) (x : factory.CoordinateOperationContext α)
    (k : factory.geographic_of t = none) : combine s t h v x = none := by
  unfold combine
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold combine.once
  rw [k]; rfl

/-- `horizontal_null_vertical`: from the source to the target asked for, the two names joined with ` + `, and no step inverted. -/
theorem m8_horizontal_null_vertical (s t i : Crs α) (h v o : CoordinateOperation α) (k : horizontal_null_vertical s t h v i = some o) :
    ∃ c, o = .Concatenated c ∧ c.source = some s ∧ c.target = some t ∧ c.identified.name = h.name ++ " + " ++ v.name := by
  have e (n : ℕ) (o : CoordinateOperation α)
      (k : horizontal_null_vertical.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) s t h v i = some o) :
      ∃ c, o = .Concatenated c ∧ c.source = some s ∧ c.target = some t ∧ c.identified.name = h.name ++ " + " ++ v.name := by
    unfold horizontal_null_vertical.once at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨q, hq, k⟩ := k
    obtain ⟨c, rfl, h1, h2, h3, -⟩ := based _ _ _ _ _ _ _ _ hq
    generalize derived.joint_extent (α := α) _ = d at k
    rcases d with _ | _ | d <;> cases k <;> exact ⟨_, rfl, h2, h3, h1⟩
  unfold horizontal_null_vertical at k
  rw [show Rs.loopFuel = 999999 + 1 from rfl] at k
  exact e _ o k

/-- `proj_based_horiz_vertical_horiz`: from the source to the target asked for, with the three operations given and the
interpolation CRS kept for the PROJ string. -/
theorem m8_horiz_vertical_horiz (s t i : Crs α) (f v l o : CoordinateOperation α)
    (k : proj_based_horiz_vertical_horiz s t f v l i = some o) :
    ∃ c p, o = .Concatenated c ∧ c.source = some s ∧ c.target = some t ∧ c.proj_based = some p ∧ p.horizontal = f
      ∧ p.vertical = v ∧ p.last = some l ∧ p.interpolation = i := by
  have e (n : ℕ) (o : CoordinateOperation α)
      (k : proj_based_horiz_vertical_horiz.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) s t f v l i = some o) :
      ∃ c p, o = .Concatenated c ∧ c.source = some s ∧ c.target = some t ∧ c.proj_based = some p ∧ p.horizontal = f
        ∧ p.vertical = v ∧ p.last = some l ∧ p.interpolation = i := by
    unfold proj_based_horiz_vertical_horiz.once at k
    simp only [Option.bind_eq_bind] at k
    split at k <;> split at k <;>
    · simp only [Option.bind_eq_some_iff] at k
      obtain ⟨q, hq, k⟩ := k
      obtain ⟨c, rfl, h1, h2, h3, h4⟩ := based _ _ _ _ _ _ _ _ hq
      cases k
      exact ⟨_, _, rfl, h2, h3, h4, rfl, rfl, rfl, rfl⟩
  unfold proj_based_horiz_vertical_horiz at k
  rw [show Rs.loopFuel = 999999 + 1 from rfl] at k
  exact e _ o k

/-- `update_step_end`: a step keeps its direction; when its other end is not known, it is left alone. -/
theorem m8_update_step_end (s : ConcatenatedStep α) (e : EndOfStep) (c : Crs α) :
    (update_step_end s e c).reverse = s.reverse
      ∧ (s.operation.source_shared = none → s.operation.target_shared = none → update_step_end s e c = s) := by
  unfold update_step_end
  generalize compound.set_crss_update_inverse.deep (α := α) Rs.loopFuel = r
  unfold update_step_end.once
  obtain ⟨o, b⟩ := s
  simp only []
  constructor
  · cases e <;> cases b <;> cases o.source_shared <;> cases o.target_shared <;> rfl
  · intro h k
    simp only [h, k]
    cases e <;> cases b <;> rfl

/-- `export` of an operation that is not a conversion does not look at the CRS asked for: it writes the operation. -/
theorem m8_export (o : CoordinateOperation α) (s t u v : Crs α) (db : factory.DatabaseContext α) (h : ∀ c, o ≠ .Conversion c) :
    select.export' o s t db = select.export' o u v db := by
  unfold select.export'
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold select.export'.once
  cases o with
  | Conversion c => exact absurd rfl (h c)
  | _ => rfl

end ProjModel.M8Steps
