import ProjProofs.LemmasB
import ProjModel.Gen.projections.interrupt.s02

/-! # Goode's homolosine: the Mollweide lobes meet the sinusoidal zones -/

namespace ProjModel.Gen.projections.interrupt

open Real LemmasB ProjModel.Gen.projections.sphere2

/-- The northing of a Mollweide point does not depend on its longitude. -/
theorem moll_northingE7 (lam lam' phi : ℝ) :
    (mollweide_forward lam phi).2 = (mollweide_forward lam' phi).2 := by
  have h : ∀ (k : Moll ℝ), (Moll.forward k lam phi).map Prod.snd = (Moll.forward k lam' phi).map Prod.snd := by
    intro k
    unfold Moll.forward
    simp only [bind, Except.bind, pure, Except.pure]
    repeat' split
    all_goals simp_all [Except.map]
  have g : ∀ (a b : Except Gen.engine.TransformError (ℝ × ℝ)) (d : ℝ × ℝ), a.map Prod.snd = b.map Prod.snd →
      (a.toOption.getD d).2 = (b.toOption.getD d).2 := by
    intro a b d hab
    cases a <;> cases b <;> simp_all [Except.map, Except.toOption]
  unfold mollweide_forward
  exact g _ _ _ (h _)

/-- The northern Mollweide lobes of `igh` and `igh_o`, shifted by the stored `dy0 = raw_y_gap`, put latitude
40 deg 44' 11.8" at the northing `PHI_B` of the sinusoidal zones, at every longitude: no step along the parallel. -/
theorem lobe_meetsE7 (c lam : ℝ) :
    (zone_forward (lobe true c raw_y_gap) lam PHI_B).2 = (zone_forward (lobe false c 0.0) lam PHI_B).2 := by
  have hgap : (raw_y_gap : ℝ) = PHI_B - (mollweide_forward (0.0 : ℝ) PHI_B).2 := rfl
  have hm : (zone_forward (lobe true c raw_y_gap) lam PHI_B).2 =
      (mollweide_forward (lam - deg c) PHI_B).2 + raw_y_gap := rfl
  have hs : (zone_forward (lobe false c 0.0) lam PHI_B).2 = PHI_B + (0.0 : ℝ) := rfl
  rw [hm, hs, hgap, moll_northingE7 (lam - deg c) (0.0 : ℝ)]
  simp only [num_ofScientific, lit0, nadd, nsub]
  ring

/-- The twelve lobes `Igh::new` stores: the four northern and southern Mollweide ones carry `dy0` and `-dy0`, the six
sinusoidal ones no northing offset, and every lobe puts its central meridian at its own longitude. -/
theorem Igh.new_lobesE7 : (Igh.new : Igh ℝ).dy0 = raw_y_gap ∧
    ∀ z ∈ (Igh.new : Igh ℝ).zones, z.x0 = z.lam0 ∧
      (z.moll = false → z.y0 = 0) ∧ (z.moll = true → z.y0 = raw_y_gap ∨ z.y0 = -raw_y_gap) := by
  refine ⟨rfl, fun z hz => ?_⟩
  unfold Igh.new at hz
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, ?_, ?_⟩ <;> intro h <;>
    first
    | (cases h; done)
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (show (0.0 : ℝ) = 0; norm_num)

end ProjModel.Gen.projections.interrupt
