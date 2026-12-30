import ProjProofs.Reals
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt_import.s05

/-! # What an accepted WKT node gives: numbers, units, ellipsoids -/

set_option maxRecDepth 100000

namespace ProjModel.R3Wkt

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

/-- `P` holds of the result, if there is one. -/
def Yes {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ g, x = .ok g → P g

section
variable {ε β γ : Type} {P : β → Prop}

private theorem r3_pure {x : β} (h : P x) : Yes (ε := ε) P (Pure.pure x) := by rintro _ ⟨⟩; exact h
private theorem r3_throw {e : ε} : Yes P (MonadExcept.throw e : Except ε β) := by rintro _ ⟨⟩
private theorem r3_throwBind {e : ε} {k : γ → Except ε β} : Yes P ((MonadExcept.throw e : Except ε γ) >>= k) := by rintro _ ⟨⟩
private theorem r3_bind {x : Except ε γ} {k : γ → Except ε β} (hk : ∀ r, x = .ok r → Yes P (k r)) : Yes P (x >>= k) := by
  intro g e
  cases x with
  | error e' => cases e
  | ok r => exact hk r rfl g e
private theorem r3_ite {p : Prop} [Decidable p] {x y : Except ε β} (hx : p → Yes P x) (hy : ¬p → Yes P y) :
    Yes P (if p then x else y) := by split <;> rename_i h <;> [exact hx h; exact hy h]
end

local macro "r3_go" : tactic => `(tactic| repeat' (first
  | with_reducible exact r3_throw
  | with_reducible exact r3_throwBind
  | (with_reducible apply r3_ite <;> intro _)
  | with_reducible apply r3_pure
  | (with_reducible apply r3_bind; intro _ _)
  | split))

private theorem r3_mapError {ε ε' β : Type} {x : Except ε β} {g : ε → ε'} {c : β} (h : Except.mapError g x = .ok c) : x = .ok c := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- The heights of a vertical extent are the two first numbers of the node, in metres when it has no unit. -/
theorem r3_vertical_extent (p q : WktParser ℝ) (n : WktNode) (v : VerticalExtent ℝ) (h : p.build_vertical_extent n = .ok (v, q)) :
    as_f64 (Rs.idx n.children 0) = .ok v.minimum ∧ as_f64 (Rs.idx n.children 1) = .ok v.maximum
      ∧ (n.child (α := ℝ) #["LENGTHUNIT", "UNIT"] = none → v.unit = UnitOfMeasure.metre) := by
  revert h
  suffices g : Yes (fun r : VerticalExtent ℝ × WktParser ℝ => as_f64 (Rs.idx n.children 0) = .ok r.1.minimum
      ∧ as_f64 (Rs.idx n.children 1) = .ok r.1.maximum
      ∧ (n.child (α := ℝ) #["LENGTHUNIT", "UNIT"] = none → r.1.unit = UnitOfMeasure.metre)) (p.build_vertical_extent n) from g _
  unfold WktParser.build_vertical_extent
  dsimp only
  r3_go
  all_goals dsimp only
  · refine ⟨by with_reducible assumption, by with_reducible assumption, fun h => ?_⟩
    rename_i e _ _
    rw [h] at e; cases e
  · exact ⟨by with_reducible assumption, by with_reducible assumption, fun _ => rfl⟩

/-- The epoch of a dynamic frame and that of an anchor are the number of the only child of their node. -/
theorem r3_epochs (p q : WktParser ℝ) (n : WktNode) :
    (∀ v m, p.parse_dynamic n = .ok ((v, m), q) → ∃ e, n.child (α := ℝ) #["FRAMEEPOCH"] = some e ∧ e.children.size = 1
        ∧ as_f64 (Rs.idx e.children 0) = .ok v)
      ∧ (∀ v, p.anchor_epoch_of n = .ok (some v, q) → ∃ e, n.child (α := ℝ) #["ANCHOREPOCH"] = some e ∧ e.children.size = 1
        ∧ as_f64 (Rs.idx e.children 0) = .ok v) := by
  have size : ∀ {e : WktNode}, ¬ Int.ofNat e.children.size ≠ 1 → e.children.size = 1 := by
    intro e h; rw [not_not] at h; exact Int.ofNat.inj h
  constructor
  · intro v m
    suffices g : Yes (fun r : (ℝ × Option String) × WktParser ℝ => ∃ e, n.child (α := ℝ) #["FRAMEEPOCH"] = some e ∧ e.children.size = 1
        ∧ as_f64 (Rs.idx e.children 0) = .ok r.1.1) (p.parse_dynamic n) from g _
    unfold WktParser.parse_dynamic
    dsimp only
    r3_go
    rename_i e he hs r hr
    exact ⟨e, he, size hs, r3_mapError hr⟩
  · intro v
    suffices g : Yes (fun r : Option ℝ × WktParser ℝ => ∀ v, r.1 = some v → ∃ e, n.child (α := ℝ) #["ANCHOREPOCH"] = some e ∧ e.children.size = 1
        ∧ as_f64 (Rs.idx e.children 0) = .ok v) (p.anchor_epoch_of n) from fun h => g _ h v rfl
    unfold WktParser.anchor_epoch_of
    dsimp only
    r3_go
    · rename_i e he hs r hr
      intro v hv
      change r = some v at hv
      subst hv
      refine ⟨e, he, size hs, ?_⟩
      cases w : as_f64 (α := ℝ) (Rs.idx e.children 0) with
      | error _ => rw [w] at hr; cases hr
      | ok b => rw [w] at hr; cases hr; rfl
    · intro v hv; cases hv

private theorem r3_near {f d : ℝ} (h : Num.abs (f - d) < (REL_UNIT : ℝ) * Num.abs f) : |f - d| ≤ 1.0e-10 * |f| := le_of_lt h

private theorem r3_self (f : ℝ) : |f - f| ≤ 1.0e-10 * |f| := by rw [sub_self, abs_zero]; positivity

private theorem r3_big {n : WktNode} {k : UnitKind} {f x : ℝ} (hf : as_f64 (Rs.idx n.children 1) = .ok f) (hs : Int.ofNat n.children.size ≥ 2)
    (hb : |f - x| ≤ 1.0e-10 * |f|) : ∃ f, (2 ≤ n.children.size → as_f64 (Rs.idx n.children 1) = .ok f)
        ∧ (n.children.size < 2 → k = .Time ∧ f = 0) ∧ |f - x| ≤ 1.0e-10 * |f| :=
  ⟨f, fun _ => hf, fun h => absurd (Int.ofNat_le.1 hs) (not_le.2 h), hb⟩

private theorem r3_small {n : WktNode} {k : UnitKind} {x : ℝ} (hk : ¬(Int.ofNat n.children.size < 2 ∧ k ≠ .Time))
    (hs : ¬ Int.ofNat n.children.size ≥ 2) (hb : |(0.0 : ℝ) - x| ≤ 1.0e-10 * |(0.0 : ℝ)|) :
    ∃ f, (2 ≤ n.children.size → as_f64 (Rs.idx n.children 1) = .ok f)
        ∧ (n.children.size < 2 → k = .Time ∧ f = 0) ∧ |f - x| ≤ 1.0e-10 * |f| := by
  refine ⟨0.0, fun h => absurd (Int.ofNat_le.2 h) hs, fun _ => ⟨?_, by norm_num⟩, hb⟩
  by_contra h
  exact hk ⟨not_le.1 hs, h⟩

/-- The size of a unit is the number written, or a value within 1e-10 of it (that of the degree or of the US survey foot); without a
number, 0. The kind asked for is kept when it is known. -/
theorem r3_unit (p q : WktParser ℝ) (n : WktNode) (k : UnitKind) (u : UnitOfMeasure ℝ) (h : p.build_unit n k = .ok (u, q)) :
    (∃ f, (2 ≤ n.children.size → as_f64 (Rs.idx n.children 1) = .ok f) ∧ (n.children.size < 2 → k = .Time ∧ f = 0)
        ∧ |f - u.factor| ≤ 1.0e-10 * |f|) ∧ (k ≠ .Unknown → u.kind = k) := by
  revert h
  suffices g : Yes (fun r : UnitOfMeasure ℝ × WktParser ℝ => (∃ f, (2 ≤ n.children.size → as_f64 (Rs.idx n.children 1) = .ok f)
        ∧ (n.children.size < 2 → k = .Time ∧ f = 0)
        ∧ |f - r.1.factor| ≤ 1.0e-10 * |f|) ∧ (k ≠ .Unknown → r.1.kind = k)) (p.build_unit n k) from g _
  unfold WktParser.build_unit
  dsimp only
  r3_go
  all_goals dsimp only
  all_goals (
    refine ⟨?_, ?_⟩
    · first
      | exact r3_big (by with_reducible assumption) (by with_reducible assumption) (r3_near (by with_reducible assumption))
      | exact r3_big (by with_reducible assumption) (by with_reducible assumption) (r3_self _)
      | exact r3_small (by with_reducible assumption) (by with_reducible assumption) (r3_near (by with_reducible assumption))
      | exact r3_small (by with_reducible assumption) (by with_reducible assumption) (r3_self _)
    · first
      | exact fun _ => rfl
      | exact fun h => absurd (by with_reducible assumption) h)

private theorem r3_flat (rf : ℝ) (h : ¬ ((if Num.eq rf (0.0 : ℝ) then (0.0 : ℝ) else 1.0 / rf) * (2.0 - if Num.eq rf (0.0 : ℝ) then (0.0 : ℝ) else 1.0 / rf) < 0.0
    ∨ (if Num.eq rf (0.0 : ℝ) then (0.0 : ℝ) else 1.0 / rf) * (2.0 - if Num.eq rf (0.0 : ℝ) then (0.0 : ℝ) else 1.0 / rf) ≥ 1.0)) :
    rf = 0 ∨ 1 / 2 ≤ rf ∧ rf ≠ 1 := by
  by_cases z : rf = 0
  · exact Or.inl z
  · right
    have e : ¬ Num.eq rf (0.0 : ℝ) := by rw [num_eq]; norm_num; exact z
    simp only [ite_eq_right e] at h
    change ¬ ((1.0 / rf) * (2.0 - 1.0 / rf) < 0.0 ∨ (1.0 / rf) * (2.0 - 1.0 / rf) ≥ (1.0 : ℝ)) at h
    norm_num at h
    obtain ⟨h1, h2⟩ := h
    have pos : 0 < rf := by
      by_contra n
      have : rf < 0 := lt_of_le_of_ne (not_lt.1 n) z
      have : rf⁻¹ < 0 := inv_lt_zero.2 this
      nlinarith
    have ip : 0 < rf⁻¹ := inv_pos.2 pos
    have two : rf⁻¹ ≤ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left two pos.le
      rw [mul_inv_cancel₀ z] at this; linarith
    · rintro rfl; norm_num at h2

/-- An ellipsoid accepted has the semi-major axis written, positive in metres, and the inverse flattening written: 0 for a sphere, else
at least 1/2 and not 1. (Between 1/2 and 1 the polar axis would be negative: this is not refused.) -/
theorem r3_ellipsoid (p q : WktParser ℝ) (n : WktNode) (e : Ellipsoid ℝ) (h : p.build_ellipsoid n = .ok (e, q)) :
    as_f64 (Rs.idx n.children 1) = .ok e.semi_major.value ∧ 0 < e.semi_major.value * e.semi_major.unit.factor ∧ e.semi_minor = none
      ∧ ∃ rf, e.inverse_flattening = some rf ∧ (rf = 0 ∨ 1 / 2 ≤ rf ∧ rf ≠ 1)
        ∧ ((Rs.idx n.children 2).value ≠ "\"inf\"" → as_f64 (Rs.idx n.children 2) = .ok rf) := by
  revert h
  suffices g : Yes (fun r : Ellipsoid ℝ × WktParser ℝ => as_f64 (Rs.idx n.children 1) = .ok r.1.semi_major.value
      ∧ 0 < r.1.semi_major.value * r.1.semi_major.unit.factor ∧ r.1.semi_minor = none
      ∧ ∃ rf, r.1.inverse_flattening = some rf ∧ (rf = 0 ∨ 1 / 2 ≤ rf ∧ rf ≠ 1)
        ∧ ((Rs.idx n.children 2).value ≠ "\"inf\"" → as_f64 (Rs.idx n.children 2) = .ok rf)) (p.build_ellipsoid n) from g _
  unfold WktParser.build_ellipsoid
  dsimp only
  r3_go
  all_goals (
    rename_i hsi hflat
    dsimp only at hsi hflat ⊢
    refine ⟨by with_reducible assumption, ?_, rfl, _, rfl, r3_flat _ hflat, ?_⟩
    · have := not_not.1 hsi
      rw [gt_iff_lt, show (0.0 : ℝ) = 0 by norm_num] at this
      exact this
    · intro ne
      first | with_reducible assumption | exact absurd (by with_reducible assumption) ne)

/-- The longitude of a prime meridian accepted is the number written, but for two known faults of old texts, both put back in the right
unit: Paris written in degrees with the unit grad, and a name of the table whose degrees, minutes and seconds are packed. -/
theorem r3_prime_meridian (p q : WktParser ℝ) (n : WktNode) (d : UnitOfMeasure ℝ) (m : PrimeMeridian ℝ)
    (h : p.build_prime_meridian n d = .ok (m, q)) :
    ∃ a, as_f64 (Rs.idx n.children 1) = .ok a ∧ (m.longitude.value = a
      ∨ (strip_quotes (α := ℝ) (Rs.idx n.children 0) = "Paris" ∧ |a - 2.33722917| < 1.0e-8 ∧ m.longitude.value = 2.5969213)
      ∨ ∃ t : ℤ × ℝ × ℝ, dms_prime_meridian (α := ℝ) (strip_quotes (α := ℝ) (Rs.idx n.children 0)) = some t
          ∧ m.longitude.unit = UnitOfMeasure.degree
          ∧ m.longitude.value = (if t.1 ≥ 0 then (1.0 : ℝ) else -1.0) * (|(t.1 : ℝ)| + t.2.1 / 60.0 + t.2.2 / 3600.0)) := by
  revert h
  suffices g : Yes (fun r : PrimeMeridian ℝ × WktParser ℝ => ∃ a, as_f64 (Rs.idx n.children 1) = .ok a ∧ (r.1.longitude.value = a
      ∨ (strip_quotes (α := ℝ) (Rs.idx n.children 0) = "Paris" ∧ |a - 2.33722917| < 1.0e-8 ∧ r.1.longitude.value = 2.5969213)
      ∨ ∃ t : ℤ × ℝ × ℝ, dms_prime_meridian (α := ℝ) (strip_quotes (α := ℝ) (Rs.idx n.children 0)) = some t
          ∧ r.1.longitude.unit = UnitOfMeasure.degree
          ∧ r.1.longitude.value = (if t.1 ≥ 0 then (1.0 : ℝ) else -1.0) * (|(t.1 : ℝ)| + t.2.1 / 60.0 + t.2.2 / 3600.0)))
      (p.build_prime_meridian n d) from g _
  unfold WktParser.build_prime_meridian
  dsimp only
  r3_go
  all_goals dsimp only
  all_goals (
    refine ⟨_, by with_reducible assumption, ?_⟩
    first
      | exact Or.inl rfl
      | exact Or.inr (Or.inr ⟨_, by with_reducible assumption, rfl, by dsimp only; rw [ite_eq_left (by assumption)]; rfl⟩)
      | exact Or.inr (Or.inr ⟨_, by with_reducible assumption, rfl, by dsimp only; rw [ite_eq_right (by assumption)]; rfl⟩)
      | (rename (_ ∧ _) ∧ _ => hp; exact Or.inr (Or.inl ⟨hp.1.1, hp.1.2, rfl⟩)))

private theorem r3_with_version (i : Identifier) (v : String) :
    (i.with_version (α := ℝ) v).code = i.code ∧ (i.with_version (α := ℝ) v).code_space = i.code_space := by
  unfold Identifier.with_version
  dsimp only
  by_cases h : v.isEmpty = true <;> simp [h, Id.run, pure]

/-- Without a database, an identifier accepted has the authority and the code written, without quotes. One code is replaced: that of a
conversion named `UTM zone <z>..S..` in the space EPSG, which becomes 16100 + z for z from 1 to 60. -/
theorem r3_id (p q : WktParser ℝ) (n u : WktNode) (i : Identifier) (hdb : p.db = none) (h : p.build_id n u = .ok (i, q)) :
    i.code_space = strip_quotes (α := ℝ) (Rs.idx n.children 0) ∧ (i.code = strip_quotes (α := ℝ) (Rs.idx n.children 1)
      ∨ (ci_eq (α := ℝ) u.value "CONVERSION" = true ∧ ∃ z : ℤ, 1 ≤ z ∧ z ≤ 60 ∧ i.code = toString (16100 + z))) := by
  revert h
  suffices g : Yes (fun r : Identifier × WktParser ℝ => r.1.code_space = strip_quotes (α := ℝ) (Rs.idx n.children 0)
      ∧ (r.1.code = strip_quotes (α := ℝ) (Rs.idx n.children 1)
      ∨ (ci_eq (α := ℝ) u.value "CONVERSION" = true ∧ ∃ z : ℤ, 1 ≤ z ∧ z ≤ 60 ∧ r.1.code = toString (16100 + z)))) (p.build_id n u) from g _
  unfold WktParser.build_id
  dsimp only
  rw [hdb]
  dsimp only [Option.bind_none]
  r3_go
  all_goals dsimp only
  all_goals (try rw [(r3_with_version _ _).1, (r3_with_version _ _).2])
  all_goals (
    refine ⟨rfl, ?_⟩
    first
      | exact Or.inl rfl
      | (rename 1 ≤ _ ∧ _ ≤ 60 => hz
         rename ci_eq _ _ = true ∧ _ => hc
         exact Or.inr ⟨hc.1, _, hz.1, hz.2, rfl⟩))

/-- A vertical datum is dynamic exactly when a DYNAMIC node is given, and its epoch is then the number of FRAMEEPOCH; its type in WKT 1 is the
second child of a VERT_DATUM, 2005 in any other node. -/
theorem r3_vertical_datum (p q : WktParser ℝ) (n : WktNode) (dy : Option WktNode) (f : VerticalReferenceFrame ℝ)
    (h : p.build_vertical_datum n dy = .ok (f, q)) :
    (dy = none → f.frame_epoch = none ∧ f.deformation_model = none)
      ∧ (∀ d, dy = some d → ∃ e v, d.child (α := ℝ) #["FRAMEEPOCH"] = some e ∧ as_f64 (Rs.idx e.children 0) = .ok v ∧ f.frame_epoch = some v)
      ∧ (f.wkt1_type = "2005" ∨ ci_eq (α := ℝ) n.value "VERT_DATUM" = true ∧ f.wkt1_type = (Rs.idx n.children 1).value) := by
  revert h
  suffices g : Yes (fun r : VerticalReferenceFrame ℝ × WktParser ℝ => (dy = none → r.1.frame_epoch = none ∧ r.1.deformation_model = none)
      ∧ (∀ d, dy = some d → ∃ e v, d.child (α := ℝ) #["FRAMEEPOCH"] = some e ∧ as_f64 (Rs.idx e.children 0) = .ok v ∧ r.1.frame_epoch = some v)
      ∧ (r.1.wkt1_type = "2005" ∨ ci_eq (α := ℝ) n.value "VERT_DATUM" = true ∧ r.1.wkt1_type = (Rs.idx n.children 1).value))
      (p.build_vertical_datum n dy) from g _
  have dyn : ∀ {p : WktParser ℝ} {d : WktNode} {r : (ℝ × Option String) × WktParser ℝ}, p.parse_dynamic d = .ok r →
      ∀ d', some d = some d' → ∃ e v, d'.child (α := ℝ) #["FRAMEEPOCH"] = some e ∧ as_f64 (Rs.idx e.children 0) = .ok v ∧ some r.1.1 = some v := by
    rintro p d ⟨⟨v, m⟩, q⟩ h d' hd
    cases hd
    obtain ⟨e, h1, -, h2⟩ := (r3_epochs p q d).1 v m h
    exact ⟨e, v, h1, h2, rfl⟩
  unfold WktParser.build_vertical_datum
  dsimp only
  cases dy with
  | none =>
    r3_go
    all_goals dsimp only
    all_goals (
      refine ⟨fun _ => ⟨rfl, rfl⟩, fun d hd => (by cases hd), ?_⟩
      first
        | exact Or.inl rfl
        | (rename ci_eq _ _ = true ∧ _ => hc; exact Or.inr ⟨hc.1, rfl⟩))
  | some d =>
    r3_go
    all_goals dsimp only
    all_goals (
      refine ⟨fun hd => (by cases hd), dyn (by with_reducible assumption), ?_⟩
      first
        | exact Or.inl rfl
        | (rename ci_eq _ _ = true ∧ _ => hc; exact Or.inr ⟨hc.1, rfl⟩))

end ProjModel.R3Wkt
