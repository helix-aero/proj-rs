import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # The numbers of a datum shift; the two sides of a topocentric CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Shift

open LotC Gen.crs

variable {α : Type} [Num α]

/-- The step written for a transformation of the base has the numbers of its row, each turned from the unit of its own column into metres, seconds of arc, parts per million, and the same per year:
three translations, three rotations, the scale and their seven rates, never one for another. It goes forward exactly when the row leaves from one of the datums we leave from, it follows the
convention of the method of the row, and it has an epoch only when it has rates. -/
theorem r5_helmert_numbers (c : Gen.outside.Connection α) (raw : HelmertRaw α) (ds : Array (String × String)) (f : UnitFactors α) (allowed : Array String) (k : HelmertCandidate α)
    (h : helmert_candidate (α := α) c raw ds f allowed = .ok (some k)) :
    ∃ (s : TimeShift α) (t r p dt dr dp : Option α), k.step = s.step (α := α) ∧ (s.forward = true ↔ raw.source ∈ ds) ∧ bridge_convention (α := α) raw.method = some s.convention ∧
      (conv_of (α := α) c raw.translation.1 raw.translation.2 = .ok t ∧ conv_of (α := α) c raw.rotation.1 raw.rotation.2 = .ok r ∧
        conv_of (α := α) c raw.scale_unit.1 raw.scale_unit.2 = .ok p ∧ conv_of (α := α) c raw.rate_translation.1 raw.rate_translation.2 = .ok dt ∧
        conv_of (α := α) c raw.rate_rotation.1 raw.rate_rotation.2 = .ok dr ∧ conv_of (α := α) c raw.rate_scale.1 raw.rate_scale.2 = .ok dp) ∧
      (scale_unit (α := α) raw.tx t f.metre = .ok s.x ∧ scale_unit (α := α) raw.ty t f.metre = .ok s.y ∧ scale_unit (α := α) raw.tz t f.metre = .ok s.z) ∧
      (scale_unit (α := α) raw.rx r f.arcsec = .ok s.rx ∧ scale_unit (α := α) raw.ry r f.arcsec = .ok s.ry ∧ scale_unit (α := α) raw.rz r f.arcsec = .ok s.rz) ∧
      scale_unit (α := α) raw.scale p f.ppm = .ok s.scale ∧
      (scale_unit (α := α) raw.dx dt f.metre_per_year = .ok s.dx ∧ scale_unit (α := α) raw.dy dt f.metre_per_year = .ok s.dy ∧ scale_unit (α := α) raw.dz dt f.metre_per_year = .ok s.dz) ∧
      (scale_unit (α := α) raw.drx dr f.arcsec_per_year = .ok s.drx ∧ scale_unit (α := α) raw.dry dr f.arcsec_per_year = .ok s.dry ∧
        scale_unit (α := α) raw.drz dr f.arcsec_per_year = .ok s.drz) ∧
      scale_unit (α := α) raw.ds dp f.ppm_per_year = .ok s.ds ∧ (s.rated = false → s.epoch = (0.0 : α)) := by
  unfold helmert_candidate at h
  split at h
  · split at h
    · rename_i w hw
      split at h
      · cases h
      · obtain ⟨t, a1, h⟩ := bind_eq_ok h
        obtain ⟨r, a2, h⟩ := bind_eq_ok h
        obtain ⟨p, a3, h⟩ := bind_eq_ok h
        obtain ⟨dt, a4, h⟩ := bind_eq_ok h
        obtain ⟨dr, a5, h⟩ := bind_eq_ok h
        obtain ⟨dp, a6, h⟩ := bind_eq_ok h
        obtain ⟨e, a7, h⟩ := bind_eq_ok h
        obtain ⟨dx, b1, h⟩ := bind_eq_ok h
        obtain ⟨dy, b2, h⟩ := bind_eq_ok h
        obtain ⟨dz, b3, h⟩ := bind_eq_ok h
        obtain ⟨drx, b4, h⟩ := bind_eq_ok h
        obtain ⟨dry, b5, h⟩ := bind_eq_ok h
        obtain ⟨drz, b6, h⟩ := bind_eq_ok h
        obtain ⟨dsc, b7, h⟩ := bind_eq_ok h
        dsimp only at h
        generalize hg : (((((((decide (¬ Num.eq dx (0.0 : α))) || (decide (¬ Num.eq dy (0.0 : α)))) || (decide (¬ Num.eq dz (0.0 : α)))) || (decide (¬ Num.eq drx (0.0 : α)))) ||
          (decide (¬ Num.eq dry (0.0 : α)))) || (decide (¬ Num.eq drz (0.0 : α)))) || (decide (¬ Num.eq dsc (0.0 : α)))) = rated at h
        have fw : (ds.any (fun (datum : String × String) => decide (datum = raw.source)) = true) ↔ raw.source ∈ ds := by
          rw [Array.any_eq_true']
          simp
        cases rated with
        | true =>
          simp only [ite_true] at h
          obtain ⟨ep, _, h⟩ := bind_eq_ok h
          obtain ⟨x, c1, h⟩ := bind_eq_ok h
          obtain ⟨y, c2, h⟩ := bind_eq_ok h
          obtain ⟨z, c3, h⟩ := bind_eq_ok h
          obtain ⟨rx, c4, h⟩ := bind_eq_ok h
          obtain ⟨ry, c5, h⟩ := bind_eq_ok h
          obtain ⟨rz, c6, h⟩ := bind_eq_ok h
          obtain ⟨sc, c7, h⟩ := bind_eq_ok h
          cases h
          exact ⟨_, t, r, p, dt, dr, dp, rfl, fw, hw, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩, c7, ⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, b7, fun q => by cases q⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨x, c1, h⟩ := bind_eq_ok h
          obtain ⟨y, c2, h⟩ := bind_eq_ok h
          obtain ⟨z, c3, h⟩ := bind_eq_ok h
          obtain ⟨rx, c4, h⟩ := bind_eq_ok h
          obtain ⟨ry, c5, h⟩ := bind_eq_ok h
          obtain ⟨rz, c6, h⟩ := bind_eq_ok h
          obtain ⟨sc, c7, h⟩ := bind_eq_ok h
          cases h
          exact ⟨_, t, r, p, dt, dr, dp, rfl, fw, hw, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩, c7, ⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, b7, fun _ => rfl⟩
    · cases h
  · cases h

/-- The words of a topocentric CRS that say what it is, `proj=...` and `type=crs`. -/
def r5_says_what (w : String) : Bool :=
  Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "proj=") || decide (Rs.trimStartMatches w (Rs.pChar '+') = "type=crs")

private theorem r5_two_sides (l : List String) (a b : Array String) :
    (forIn l (a, b) (fun token (s : Array String × Array String) =>
      if Rs.startsWith (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pStr "proj=") = true ∨ Rs.trimStartMatches token (Rs.pChar '+') = "type=crs" then
        (pure (ForInStep.yield (s.1, s.2)) : Except Gen.proj.ProjCreateError _)
      else if is_ellipsoid_key (α := α) (Rs.trimStartMatches token (Rs.pChar '+')) = true then pure (ForInStep.yield (s.1.push token, s.2))
      else pure (ForInStep.yield (s.1, s.2.push token)))) =
    .ok (a ++ ((l.filter fun w => !r5_says_what w).filter fun w => is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))).toArray,
      b ++ ((l.filter fun w => !r5_says_what w).filter fun w => !is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))).toArray) := by
  induction l generalizing a b with
  | nil => simp; rfl
  | cons w l ih =>
    rw [List.forIn_cons]
    by_cases s : Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "proj=") = true ∨ Rs.trimStartMatches w (Rs.pChar '+') = "type=crs"
    · have e : r5_says_what w = true := by
        unfold r5_says_what
        rcases s with s | s <;> simp [s]
      rw [ite_eq_left s]
      refine (ih a b).trans ?_
      simp [List.filter_cons, e]
    · have e : r5_says_what w = false := by
        unfold r5_says_what
        rw [not_or] at s
        simp [s.1, s.2]
      rw [ite_eq_right s]
      cases k : is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+')) with
      | true =>
        refine (ih (a.push w) b).trans ?_
        simp [List.filter_cons, e, k]
      | false =>
        refine (ih a (b.push w)).trans ?_
        simp [List.filter_cons, e, k]

/-- A topocentric CRS is accepted exactly when the pipeline it stands for can be built: `cart` then `topocentric`, the words that give the shape of the Earth being for the whole and the others,
in their order, for the origin; the words that say what it is are left out. -/
theorem r5_check_topocentric (definition : String) :
    let kept := (Rs.words definition).toList.filter fun w => !r5_says_what w
    let shape := kept.filter fun w => is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))
    let origin := kept.filter fun w => !is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))
    check_topocentric (α := α) definition = .ok () ↔ ∃ op, Gen.engine.Operation.create (α := α)
      ("+proj=pipeline " ++ Rs.join shape.toArray " " ++ " +step +proj=cart +step +proj=topocentric " ++ Rs.join origin.toArray " ") = .ok op := by
  intro kept shape origin
  unfold check_topocentric
  have k := r5_two_sides (α := α) (Rs.words definition).toList #[] #[]
  rw [Array.forIn_toList] at k
  dsimp only
  rw [k, except_bind_ok]
  dsimp only
  rw [Array.empty_append, Array.empty_append]
  cases Gen.engine.Operation.create (α := α)
      ("+proj=pipeline " ++ Rs.join shape.toArray " " ++ " +step +proj=cart +step +proj=topocentric " ++ Rs.join origin.toArray " ") with
  | error e => exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
  | ok op => exact ⟨fun _ => ⟨op, rfl⟩, fun _ => rfl⟩

end ProjModel.R5Shift
