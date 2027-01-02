import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # GeoTIFF horizontal grids: bands, unit and longitude sign of a one-image file -/

namespace ProjModel.Gen.projections.gridshift.ReadJ4

open ProjModel.LotC ProjModel.Gen.projections.gridshift

/-- The metadata item `key` of band `band`, empty when absent. -/
noncomputable def mt (ifd : geotiff.RawIfd ℝ) (band : Int) (key : String) : String := lookup (α := ℝ) ifd.meta' band key

/-- Radians per stored unit, by the `UNITTYPE` of the offset bands. `none`: the unit is refused. -/
noncomputable def unitFactor (unit : String) : Option ℝ :=
  if unit = "" ∨ unit = "arc-second" ∨ unit = "arc-seconds per year" then some (Real.pi / 180 / 3600)
  else if unit = "radian" then some 1
  else if unit = "degree" then some (Real.pi / 180)
  else none

/-- What a one-image horizontal GeoTIFF is read as. -/
structure TiffSpec (ifd : geotiff.RawIfd ℝ) (spec : HorizSpec ℝ) : Prop where
  lat : 0 ≤ spec.lat ∧ spec.lat < ifd.spp
  lon : 0 ≤ spec.lon ∧ spec.lon < ifd.spp
  bands : (spec.lat = 0 ∧ spec.lon = 1 ∧ spec.positive_east = true) ∨
    (mt ifd spec.lat "DESCRIPTION" = "latitude_offset" ∧ mt ifd spec.lon "DESCRIPTION" = "longitude_offset" ∧
      (mt ifd spec.lon "positive_value" = "" ∨ mt ifd spec.lon "positive_value" = "east" ∨
        mt ifd spec.lon "positive_value" = "west") ∧
      (spec.positive_east = false ↔ mt ifd spec.lon "positive_value" = "west"))
  unit : mt ifd spec.lat "UNITTYPE" = mt ifd spec.lon "UNITTYPE"
  factor : unitFactor (mt ifd spec.lat "UNITTYPE") = some spec.to_radian

private theorem insert_first (node : Node ℝ) (hi : node.inherit = none) :
    GridSet.insert (GridSet.fresh (α := ℝ)) node Attach.Extent
      = { nodes := #[node], roots := #[0], first_root := some 0, null := false } := by
  have e : ({ node with inherit := none } : Node ℝ) = node := by cases node; simp_all
  have fn : ∀ s : String,
      GridSet.find_name ({ nodes := #[node], roots := #[], first_root := none, null := false } : GridSet ℝ) s 0
        = none := by
    intro s
    unfold GridSet.find_name
    simp
  unfold GridSet.insert GridSet.fresh GridSet.note_root
  by_cases hp : node.parent_name.isEmpty = true <;> by_cases hn : node.grid_name.isEmpty = true <;>
    simp [hp, hn, e, fn, Id.run, pure, bind]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **A horizontal GeoTIFF of one image**: accepted only with a main or page image of two bands at least; the set is
that image, its latitude and longitude bands either 0 and 1 with longitude east positive or bands described as such (which
case applies is not stated), west positive only if the longitude band says so, the two bands in one unit converted to
radians (arc-seconds by default). -/
theorem from_tiff_horizontal_single (ifd : geotiff.RawIfd ℝ) (set : GridSet ℝ) (hspp : ifd.spp < 2 ^ 31)
    (h : GridSet.from_tiff_horizontal #[ifd] = .ok set) :
    2 ≤ ifd.spp ∧ (ifd.subfile = 0 ∨ ifd.subfile = 2) ∧ ∃ spec : HorizSpec ℝ,
      set = { nodes := #[node_from_ifd ifd (some spec) none], roots := #[0], first_root := some 0, null := false } ∧
      TiffSpec ifd spec := by
  unfold GridSet.from_tiff_horizontal at h
  have one : (#[ifd].mapIdx fun k x => ((k : Int), x)) = #[((0 : Int), ifd)] := by simp
  rw [one] at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, List.forIn_toArray,
    List.forIn_cons, List.forIn_nil] at h
  have page : skipped_page (α := ℝ) ifd.subfile 0 = .ok false ∧ (ifd.subfile = 0 ∨ ifd.subfile = 2) ∨
      skipped_page (α := ℝ) ifd.subfile 0 = .error Fail.Invalid := by
    unfold skipped_page
    have p2 : (PAGE (α := ℝ) : Int) = 2 := rfl
    rw [p2]
    by_cases c : ifd.subfile ≠ 0 ∧ ifd.subfile ≠ 2
    · right; simp [c, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · left
      refine ⟨by simp [c, pure, Except.pure], by omega⟩
  rcases page with ⟨pg, sub⟩ | pg
  swap
  · rw [pg] at h; cases h
  rw [pg] at h
  simp only [Bool.false_eq_true, if_false] at h
  by_cases hs : ifd.spp < 2
  · rw [if_pos hs] at h; simp at h
  rw [if_neg hs] at h
  refine ⟨by omega, sub, ?_⟩
  split at h
  · cases h
  rename_i st hst
  split at hst
  · cases hst
  rename_i step hstep
  split at hstep
  · cases hstep
  rename_i bands hbands
  have inv : (bands.2.2.2.1 = true → 0 ≤ bands.1 ∧ bands.1 < ifd.spp ∧ mt ifd bands.1 "DESCRIPTION" = "latitude_offset")
      ∧ (bands.2.2.2.1 = false → bands.1 = 0)
      ∧ (bands.2.2.2.2 = true → 0 ≤ bands.2.1 ∧ bands.2.1 < ifd.spp ∧
          mt ifd bands.2.1 "DESCRIPTION" = "longitude_offset")
      ∧ (bands.2.2.2.2 = false → bands.2.1 = 1) := by
    refine range_inv_e 0 ifd.spp (by omega) _ bands _
      (fun _ (b : Int × Int × Bool × Bool × Bool) =>
        (b.2.2.2.1 = true → 0 ≤ b.1 ∧ b.1 < ifd.spp ∧ mt ifd b.1 "DESCRIPTION" = "latitude_offset")
        ∧ (b.2.2.2.1 = false → b.1 = 0)
        ∧ (b.2.2.2.2 = true → 0 ≤ b.2.1 ∧ b.2.1 < ifd.spp ∧ mt ifd b.2.1 "DESCRIPTION" = "longitude_offset")
        ∧ (b.2.2.2.2 = false → b.2.1 = 1))
      _ (by simp) (fun _ x => x) ?_ hbands
    intro band b t hb0 hb1 ⟨i1, i2, i3, i4⟩ hf
    have key : (if -2 ^ 31 ≤ band ∧ band ≤ 2 ^ 31 - 1 then Except.ok (ε := Unit) band
        else Except.error ()).toOption.getD 0 = band := by
      rw [if_pos (by omega)]; rfl
    rw [key] at hf
    change _ = _ at hf
    split at hf <;> split at hf <;> (try split at hf) <;> injection hf with hf <;> subst hf <;>
      first
        | exact ⟨fun _ => ⟨hb0, hb1, ‹_›⟩, fun c => (by cases c), i3, i4⟩
        | exact ⟨i1, i2, fun _ => ⟨hb0, hb1, ‹_›⟩, fun c => (by cases c)⟩
        | exact ⟨i1, i2, i3, i4⟩
  clear hbands
  obtain ⟨i1, i2, i3, i4⟩ := inv
  obtain ⟨lat, lon, saw, sawLat, sawLon⟩ := bands
  simp only at i1 i2 i3 i4 hstep
  have r1 : 0 ≤ lat ∧ lat < ifd.spp := by
    cases e : sawLat with
    | true => exact ⟨(i1 e).1, (i1 e).2.1⟩
    | false => rw [i2 e]; omega
  have r2 : 0 ≤ lon ∧ lon < ifd.spp := by
    cases e : sawLon with
    | true => exact ⟨(i3 e).1, (i3 e).2.1⟩
    | false => rw [i4 e]; omega
  have key : ∀ x : Int, 0 ≤ x → x < ifd.spp → (if -2 ^ 31 ≤ x ∧ x ≤ 2 ^ 31 - 1 then Except.ok (ε := Unit) x
      else Except.error ()).toOption.getD 0 = x := by
    intro x a b
    rw [if_pos (by omega)]; rfl
  rw [key lat r1.1 r1.2, key lon r2.1 r2.2] at hstep
  have fin : ∀ (factor : ℝ) (pe : Bool),
      Except.ok (ε := Fail) (ForInStep.yield (GridSet.insert (GridSet.fresh (α := ℝ))
        (node_from_ifd ifd (some { lat := lat, lon := lon, to_radian := factor, positive_east := pe }) none)
        Attach.Extent, lat, lon, factor, pe)) = Except.ok step →
      mt ifd lat "UNITTYPE" = mt ifd lon "UNITTYPE" → unitFactor (mt ifd lat "UNITTYPE") = some factor →
      ((lat = 0 ∧ lon = 1 ∧ pe = true) ∨
        (mt ifd lat "DESCRIPTION" = "latitude_offset" ∧ mt ifd lon "DESCRIPTION" = "longitude_offset" ∧
          (mt ifd lon "positive_value" = "" ∨ mt ifd lon "positive_value" = "east" ∨
            mt ifd lon "positive_value" = "west") ∧ (pe = false ↔ mt ifd lon "positive_value" = "west"))) →
      ∃ spec : HorizSpec ℝ, set = ({ nodes := #[node_from_ifd ifd (some spec) none], roots := #[0], first_root := some 0, null := false } : GridSet ℝ) ∧ TiffSpec ifd spec := by
    intro factor pe e u f bnd
    injection e with e
    subst e
    simp only at hst
    injection hst with hst
    rw [insert_first _ rfl] at hst
    subst hst
    simp at h
    exact ⟨{ lat := lat, lon := lon, to_radian := factor, positive_east := pe }, h.symm, ⟨r1, r2, bnd, u, f⟩⟩
  have arc : (ARCSEC (α := ℝ) : ℝ) = Real.pi / 180 / 3600 := by
    unfold ARCSEC; norm_num [num_pi, num_div]
  have deg : ((Num.pi : ℝ) / (180.0 : ℝ)) = Real.pi / 180 := by norm_num [num_pi]
  have one' : (1.0 : ℝ) = 1 := by norm_num
  have both : ¬((saw = true ∧ ¬sawLat = true) ∧ ¬sawLon = true) → ¬((sawLat ≠ sawLon ∨ lat ≥ ifd.spp) ∨
      lon ≥ ifd.spp) → (sawLon = true → mt ifd lat "DESCRIPTION" = "latitude_offset" ∧
        mt ifd lon "DESCRIPTION" = "longitude_offset") ∧ (sawLon = false → lat = 0 ∧ lon = 1) := by
    intro _ c
    rw [not_or, not_or, not_not] at c
    obtain ⟨⟨c, -⟩, -⟩ := c
    exact ⟨fun e => ⟨(i1 (c ▸ e)).2.2, (i3 e).2.2⟩, fun e => ⟨i2 (c ▸ e), i4 e⟩⟩
  by_cases c1 : (saw = true ∧ ¬sawLat = true) ∧ ¬sawLon = true
  · rw [if_pos c1] at hstep; simp at hstep
  rw [if_neg c1] at hstep
  by_cases c2 : (sawLat ≠ sawLon ∨ lat ≥ ifd.spp) ∨ lon ≥ ifd.spp
  · rw [if_pos c2] at hstep; cases hstep
  rw [if_neg c2] at hstep
  obtain ⟨d1, d2⟩ := both c1 c2
  repeat' split at hstep
  all_goals try (cases hstep; done)
  all_goals
    clear i1 i2 i3 i4
    refine fin _ _ hstep ?_ ?_ ?_
    all_goals clear hstep hst h fin key both
    · exact Classical.byContradiction (by assumption)
    · have hu : lookup ifd.meta' lat "UNITTYPE" = lookup ifd.meta' lon "UNITTYPE" :=
        Classical.byContradiction (by assumption)
      unfold unitFactor mt
      first
        | (rw [show lookup ifd.meta' lat "UNITTYPE" = "radian" by assumption]
           simp [arc, deg, one'] <;> norm_num [num_pi, ARCSEC, num_div])
        | (rw [show lookup ifd.meta' lat "UNITTYPE" = "degree" by assumption]
           simp [arc, deg, one'] <;> norm_num [num_pi, ARCSEC, num_div])
        | (rw [show lookup ifd.meta' lat "UNITTYPE" = "arc-second" by assumption]
           simp [arc, deg, one'] <;> norm_num [num_pi, ARCSEC, num_div])
        | (rw [show lookup ifd.meta' lat "UNITTYPE" = "arc-seconds per year" by assumption]
           simp [arc, deg, one'] <;> norm_num [num_pi, ARCSEC, num_div])
        | (rw [String.isEmpty_iff.mp (Classical.byContradiction (by assumption) :
              (lookup ifd.meta' lat "UNITTYPE").isEmpty = true)]
           simp [arc] <;> norm_num [num_pi, ARCSEC, num_div])
    · unfold mt
      cases e : sawLon with
      | false =>
        obtain ⟨a, b⟩ := d2 e
        first
          | exact .inl ⟨a, b, rfl⟩
          | simp_all
      | true =>
        obtain ⟨a, b⟩ := d1 e
        refine .inr ⟨a, b, ?_, ?_⟩ <;> simp_all [mt, String.isEmpty_iff]

end ProjModel.Gen.projections.gridshift.ReadJ4
