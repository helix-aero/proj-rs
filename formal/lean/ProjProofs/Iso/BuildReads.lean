import ProjProofs.Iso.ModelConvmethod
import ProjProofs.Iso.AlternativesIndex

/-! # `Conversion::create_*` by EPSG method code: each argument lands under its EPSG code, in its unit -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjProofs.BuildCode
open ProjModel ProjModel.LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.parammap
open ProjModel.Gen.iso19111.buildop ProjModel.Gen.iso19111.convmethod

/-- An angle in degrees, a length in metres and a pure number, as the constructors store them. -/
noncomputable abbrev deg (v : ℝ) : Measure ℝ := Measure.angle v
noncomputable abbrev met (v : ℝ) : Measure ℝ := Measure.length v
noncomputable abbrev num (v : ℝ) : Measure ℝ := Measure.scale v

/-- The constructor succeeds with method code `mc`, and `measure_of_code` returns for each listed code the listed
measure. -/
def Gives (r : Except FactoryError (Conversion ℝ)) (mc : String) (l : List (ℤ × Measure ℝ)) : Prop :=
  ∃ c, r = .ok c ∧ c.method.code = mc ∧ ∀ p ∈ l, c.measure_of_code p.1 = some p.2

private theorem pick_zip (l : List (ℤ × Measure ℝ)) (nd : (l.map (·.1)).Nodup)
    (rd : ∀ p ∈ l, readCode (toString p.1) = some p.1) :
    ∀ p ∈ l, pick p.1 (l.map fun q => (toString q.1, ParameterValue.Measure q.2)) = some p.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro p hp
    rw [List.map_cons] at nd
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hp with rfl | hp
    · exact pick_hit (rd _ List.mem_cons_self)
    · have ne : a.1 ≠ p.1 := fun e => na (e ▸ List.mem_map_of_mem hp)
      rw [List.map_cons, pick_miss (rd a List.mem_cons_self) ne]
      exact ih nd (fun q hq => rd q (List.mem_cons_of_mem _ hq)) p hp

private theorem stored (ps : List ParamMap) (ms : List (Measure ℝ)) (len : ms.length = ps.length)
    (nz : ∀ p ∈ ps, p.epsg_code ≠ 0) :
    (ps.zip (ms.map ParameterValue.Measure)).map (fun x =>
        ((if x.1.epsg_code = 0 then "" else toString x.1.epsg_code), x.2)) =
      ((ps.map (·.epsg_code)).zip ms).map fun q => (toString q.1, ParameterValue.Measure q.2) := by
  induction ps generalizing ms with
  | nil => simp
  | cons a ps ih =>
    cases ms with
    | nil => simp
    | cons v vs =>
      simp only [List.map_cons, List.zip_cons_cons]
      rw [ih vs (by simpa using len) fun p hp => nz p (List.mem_cons_of_mem _ hp)]
      simp [nz a List.mem_cons_self]

/-- The general statement behind every theorem here: `from_code` on a method of the table with distinct non-zero
parameter codes stores one value per parameter, and each is read back under its own code. -/
theorem from_code_gives (props : OpProps) (code : ℤ) (codes : List ℤ) (ms : List (Measure ℝ))
    (h : ∃ m, method_by_code (α := ℝ) code = some m ∧ m.epsg_code = code ∧ m.params.toList.map (·.epsg_code) = codes)
    (c0 : code ≠ 0) (len : ms.length = codes.length) (nz : ∀ c ∈ codes, c ≠ 0) (nd : codes.Nodup)
    (rd : ∀ c ∈ codes, readCode (toString c) = some c) :
    Gives (Conversion.from_code props code (ms.map ParameterValue.Measure).toArray) (toString code) (codes.zip ms) := by
  obtain ⟨m, h1, h2, h3⟩ := h
  have n : m.params.size = ms.length := by
    rw [len, ← h3, List.length_map, Array.length_toList]
  unfold Gives Conversion.from_code
  rw [h1]
  simp only [Rs.okOr, bind, Except.bind, Conversion.from_mapped, mapped_method, List.size_toArray, List.length_map, n,
    ne_eq, not_true, if_false, pure, Except.pure]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [OperationMethod.named_code, h2, c0, OperationMethod.code']
  · intro p hp
    apply measure_of_code_pick
    have len' : ms.length = m.params.toList.length := by rw [Array.length_toList]; exact n.symm
    have nz' : ∀ q ∈ m.params.toList, q.epsg_code ≠ 0 := fun q hq => nz _ (h3 ▸ List.mem_map_of_mem hq)
    have s := stored m.params.toList ms len' nz'
    rw [h3] at s
    simp only [Array.toList_map, Array.toList_zip, List.map_map]
    have s' : List.map ((fun p : Parameter ℝ => (p.code, p.value)) ∘ fun x : ParamMap × ParameterValue ℝ =>
          ({ name := x.1.wkt2_name, code_space := if x.1.epsg_code = 0 then "" else "EPSG",
             code := if x.1.epsg_code = 0 then "" else toString x.1.epsg_code, value := x.2 } : Parameter ℝ))
          (m.params.toList.zip (ms.map ParameterValue.Measure)) =
        (codes.zip ms).map fun q => (toString q.1, ParameterValue.Measure q.2) := s
    refine Eq.trans (congrArg (pick p.1) s') ?_
    have fst : (codes.zip ms).map (·.1) = codes := List.map_fst_zip (le_of_eq len.symm)
    exact pick_zip _ (by rw [fst]; exact nd) (fun q hq => rd _ (List.of_mem_zip hq).1) p hp

syntax "codes_read" : tactic
macro_rules
  | `(tactic| codes_read) => `(tactic| (intro c hc; fin_cases hc <;> exact id (by rfl)))

syntax "gives " num : tactic
macro_rules
  | `(tactic| gives $n:num) => `(tactic| (refine from_code_gives _ $n [8801, 8802, 8805, 8806, 8807] [_, _, _, _, _] ?_ (by decide) rfl (by decide) (by decide) (by codes_read); exact ⟨_, rfl, rfl, rfl⟩))

/-- Latitude, longitude of origin, scale and false offsets: transverse Mercator (north and south orientated),
Mercator A, polar stereographic A and LCC 1SP put them under 8801, 8802, 8805, 8806, 8807 in degrees, unity, metres. -/
theorem create_with_scale (props : OpProps) (lat lon k fe fn : ℝ) :
    let l := [(8801, deg lat), (8802, deg lon), (8805, num k), (8806, met fe), (8807, met fn)]
    Gives (Conversion.create_transverse_mercator props lat lon k fe fn) "9807" l ∧
    Gives (Conversion.create_transverse_mercator_south_oriented props lat lon k fe fn) "9808" l ∧
    Gives (Conversion.create_mercator_variant_a props lat lon k fe fn) "9804" l ∧
    Gives (Conversion.create_polar_stereographic_variant_a props lat lon k fe fn) "9810" l ∧
    Gives (Conversion.create_lambert_conic_conformal_1sp props lat lon k fe fn) "9801" l := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · gives 9807
  · gives 9808
  · gives 9804
  · gives 9810
  · gives 9801

/-- Two angles and two offsets: Mercator B and polar stereographic B put the standard parallel under 8823 / 8832,
pseudo Mercator, spherical Mercator and the Tunisia grid the origin under the codes of their method. -/
theorem create_with_two_angles (props : OpProps) (lat lon fe fn : ℝ) :
    Gives (Conversion.create_mercator_variant_b props lat lon fe fn) "9805"
      [(8823, deg lat), (8802, deg lon), (8806, met fe), (8807, met fn)] ∧
    Gives (Conversion.create_polar_stereographic_variant_b props lat lon fe fn) "9829"
      [(8832, deg lat), (8833, deg lon), (8806, met fe), (8807, met fn)] ∧
    Gives (Conversion.create_popular_visualisation_pseudo_mercator props lat lon fe fn) "1024"
      [(8801, deg lat), (8802, deg lon), (8806, met fe), (8807, met fn)] ∧
    Gives (Conversion.create_mercator_spherical props lat lon fe fn) "1026"
      [(8801, deg lat), (8802, deg lon), (8806, met fe), (8807, met fn)] ∧
    Gives (Conversion.create_tunisia_mining_grid props lat lon fe fn) "9816"
      [(8821, deg lat), (8822, deg lon), (8826, met fe), (8827, met fn)] := by
  have go : ∀ code : ℤ, ∀ codes : List ℤ, ∀ a b c d : Measure ℝ,
      (∃ m, method_by_code (α := ℝ) code = some m ∧ m.epsg_code = code ∧ m.params.toList.map (·.epsg_code) = codes) →
      code ≠ 0 → codes.length = 4 → (∀ c ∈ codes, c ≠ 0) → codes.Nodup → (∀ c ∈ codes, readCode (toString c) = some c) →
      Gives (Conversion.from_code props code #[.Measure a, .Measure b, .Measure c, .Measure d]) (toString code)
        (codes.zip [a, b, c, d]) :=
    fun code codes a b c d h c0 len nz nd rd =>
      from_code_gives props code codes [a, b, c, d] h c0 len.symm nz nd rd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact go 9805 [8823, 8802, 8806, 8807] _ _ _ _ ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide) (by codes_read)
  · exact go 9829 [8832, 8833, 8806, 8807] _ _ _ _ ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide) (by codes_read)
  · exact go 1024 [8801, 8802, 8806, 8807] _ _ _ _ ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide) (by codes_read)
  · exact go 1026 [8801, 8802, 8806, 8807] _ _ _ _ ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide) (by codes_read)
  · exact go 9816 [8821, 8822, 8826, 8827] _ _ _ _ ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide) (by codes_read)

/-- Latitude and longitude of false origin, two standard parallels and the offsets: Albers, LCC 2SP (plain, Belgium,
Michigan with its ellipsoid scaling factor) put them under 8821, 8822, 8823, 8824, 8826, 8827 (and 1038). -/
theorem create_with_two_parallels (props : OpProps) (lat lon p1 p2 e n k : ℝ) :
    let l := [(8821, deg lat), (8822, deg lon), (8823, deg p1), (8824, deg p2), (8826, met e), (8827, met n)]
    Gives (Conversion.create_albers_equal_area props lat lon p1 p2 e n) "9822" l ∧
    Gives (Conversion.create_lambert_conic_conformal_2sp props lat lon p1 p2 e n) "9802" l ∧
    Gives (Conversion.create_lambert_conic_conformal_2sp_belgium props lat lon p1 p2 e n) "9803" l ∧
    Gives (Conversion.create_lambert_conic_conformal_2sp_michigan props lat lon p1 p2 e n k) "1051"
      (l ++ [(1038, num k)]) := by
  have go : ∀ code : ℤ,
      (∃ m, method_by_code (α := ℝ) code = some m ∧ m.epsg_code = code ∧
        m.params.toList.map (·.epsg_code) = [8821, 8822, 8823, 8824, 8826, 8827]) → code ≠ 0 →
      Gives (Conversion.from_code props code
          ([deg lat, deg lon, deg p1, deg p2, met e, met n].map ParameterValue.Measure).toArray) (toString code)
        ([8821, 8822, 8823, 8824, 8826, 8827].zip [deg lat, deg lon, deg p1, deg p2, met e, met n]) :=
    fun code h c0 => from_code_gives props code _ _ h c0 rfl (by decide) (by decide) (by codes_read)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact go 9822 ⟨_, rfl, rfl, rfl⟩ (by decide)
  · exact go 9802 ⟨_, rfl, rfl, rfl⟩ (by decide)
  · exact go 9803 ⟨_, rfl, rfl, rfl⟩ (by decide)
  · exact from_code_gives props 1051 [8821, 8822, 8823, 8824, 8826, 8827, 1038]
      [deg lat, deg lon, deg p1, deg p2, met e, met n, num k] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide)
      (by decide) (by codes_read)

/-- The oblique and conic-pseudo-parallel methods: Hotine variants A and B, Krovak and its north orientated form,
Laborde, LCC 1SP variant B, the change of vertical unit. -/
theorem create_oblique (props : OpProps) (a b c d k e n : ℝ) :
    Gives (Conversion.create_hotine_oblique_mercator_variant_a props a b c d k e n) "9812"
      [(8811, deg a), (8812, deg b), (8813, deg c), (8814, deg d), (8815, num k), (8806, met e), (8807, met n)] ∧
    Gives (Conversion.create_hotine_oblique_mercator_variant_b props a b c d k e n) "9815"
      [(8811, deg a), (8812, deg b), (8813, deg c), (8814, deg d), (8815, num k), (8816, met e), (8817, met n)] ∧
    Gives (Conversion.create_krovak props a b c d k e n) "9819"
      [(8811, deg a), (8833, deg b), (1036, deg c), (8818, deg d), (8819, num k), (8806, met e), (8807, met n)] ∧
    Gives (Conversion.create_krovak_north_oriented props a b c d k e n) "1041"
      [(8811, deg a), (8833, deg b), (1036, deg c), (8818, deg d), (8819, num k), (8806, met e), (8807, met n)] ∧
    Gives (Conversion.create_laborde_oblique_mercator props a b c k e n) "9813"
      [(8811, deg a), (8812, deg b), (8813, deg c), (8815, num k), (8806, met e), (8807, met n)] ∧
    Gives (Conversion.create_lambert_conic_conformal_1sp_variant_b props a k c d e n) "1102"
      [(8801, deg a), (8805, num k), (8821, deg c), (8822, deg d), (8826, met e), (8827, met n)] ∧
    Gives (Conversion.create_change_vertical_unit props k) "1069" [(1051, num k)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact from_code_gives props 9812 [8811, 8812, 8813, 8814, 8815, 8806, 8807]
      [deg a, deg b, deg c, deg d, num k, met e, met n] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide)
      (by codes_read)
  · exact from_code_gives props 9815 [8811, 8812, 8813, 8814, 8815, 8816, 8817]
      [deg a, deg b, deg c, deg d, num k, met e, met n] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide)
      (by codes_read)
  · exact from_code_gives props 9819 [8811, 8833, 1036, 8818, 8819, 8806, 8807]
      [deg a, deg b, deg c, deg d, num k, met e, met n] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide)
      (by codes_read)
  · exact from_code_gives props 1041 [8811, 8833, 1036, 8818, 8819, 8806, 8807]
      [deg a, deg b, deg c, deg d, num k, met e, met n] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide)
      (by codes_read)
  · exact from_code_gives props 9813 [8811, 8812, 8813, 8815, 8806, 8807]
      [deg a, deg b, deg c, num k, met e, met n] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide)
      (by codes_read)
  · exact from_code_gives props 1102 [8801, 8805, 8821, 8822, 8826, 8827]
      [deg a, num k, deg c, deg d, met e, met n] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide)
      (by codes_read)
  · exact from_code_gives props 1069 [1051] [num k] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide) (by decide)
      (by codes_read)

/-! ## UTM -/

/-- A zone outside 1..60 is refused, north and south, with that message. -/
theorem utm_refused (props : OpProps) (zone : ℤ) (h : ¬ (1 ≤ zone ∧ zone ≤ 60)) :
    Conversion.create_utm_north (α := ℝ) props zone = .error (.Invalid "Invalid zone number") ∧
    Conversion.create_utm_south (α := ℝ) props zone = .error (.Invalid "Invalid zone number") := by
  have b : ¬ ((decide ((1 : ℤ) ≤ zone) && decide (zone ≤ (60 : ℤ))) = true) := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  constructor
  all_goals
    simp only [Conversion.create_utm_north, Conversion.create_utm_south, Conversion.create_utm_hemisphere,
      if_pos b]
    rfl

/-- The five values of a UTM zone. -/
noncomputable def utmValues (zone : ℤ) (north : ℝ) : List (ℤ × Measure ℝ) :=
  [(8801, deg 0), (8802, deg (6 * zone - 183)), (8805, num 0.9996), (8806, met 500000), (8807, met north)]

private theorem utm_from (props : OpProps) (zone : ℤ) (north : ℝ) :
    Gives (Conversion.from_code props 9807
      #[ParameterValue.angle (0.0 : ℝ), ParameterValue.angle ((Num.ofInt zone : ℝ) * (6.0 : ℝ) - (183.0 : ℝ)),
        ParameterValue.scale (0.9996 : ℝ), ParameterValue.length (500000.0 : ℝ), ParameterValue.length north])
      "9807" (utmValues zone north) := by
  have a : (Num.ofInt zone : ℝ) * (6.0 : ℝ) - (183.0 : ℝ) = 6 * zone - 183 := by rw [num_ofInt]; norm_num; ring
  have z : (0.0 : ℝ) = 0 := by norm_num
  have f : (500000.0 : ℝ) = 500000 := by norm_num
  rw [a, z, f]
  exact from_code_gives props 9807 [8801, 8802, 8805, 8806, 8807]
    [deg 0, deg (6 * zone - 183), num 0.9996, met 500000, met north] ⟨_, rfl, rfl, rfl⟩ (by decide) rfl (by decide)
    (by decide) (by codes_read)

/-- UTM zone `n` in 1..60 is transverse Mercator with latitude of origin 0, central meridian `6n - 183` degrees,
scale 0.9996, false easting 500 000 m, false northing 0 (north) or 10 000 000 m (south), whatever the properties. -/
theorem utm_values (props : OpProps) (zone : ℤ) (h : 1 ≤ zone ∧ zone ≤ 60) :
    Gives (Conversion.create_utm_north props zone) "9807" (utmValues zone 0) ∧
    Gives (Conversion.create_utm_south props zone) "9807" (utmValues zone 10000000) := by
  have b : (decide ((1 : ℤ) ≤ zone) && decide (zone ≤ (60 : ℤ))) = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have z : (0.0 : ℝ) = 0 := by norm_num
  have t : (10000000.0 : ℝ) = 10000000 := by norm_num
  have nn : ¬¬ ((decide ((1 : ℤ) ≤ zone) && decide (zone ≤ (60 : ℤ))) = true) := not_not_intro b
  constructor
  · simp only [Conversion.create_utm_north, Conversion.create_utm_hemisphere, if_neg nn]
    rw [← z]
    split <;> exact utm_from _ zone _
  · simp only [Conversion.create_utm_south, Conversion.create_utm_hemisphere, if_neg nn]
    rw [← t]
    split <;> exact utm_from _ zone _

private theorem utm_zone_of (c : Conversion ℝ) (zone : ℤ) (north : ℝ) (hemi : UtmHemisphere)
    (h : 1 ≤ zone ∧ zone ≤ 60) (code : c.method.code = "9807")
    (r : ∀ p ∈ utmValues zone north, c.measure_of_code p.1 = some p.2)
    (hn : north = 0 ∧ hemi = .North ∨ north = 10000000 ∧ hemi = .South) :
    c.utm_zone = some (zone, hemi) := by
  have r1 := r (8801, deg 0) (by simp [utmValues])
  have r2 := r (8802, deg (6 * zone - 183)) (by simp [utmValues])
  have r3 := r (8805, num 0.9996) (by simp [utmValues])
  have r4 := r (8806, met 500000) (by simp [utmValues])
  have r5 := r (8807, met north) (by simp [utmValues])
  have zr : (((6 * (zone : ℝ) - 183) + (183.0 : ℝ)) / (6.0 : ℝ)) = (zone : ℝ) := by norm_num
  have zl : (0.9 : ℝ) ≤ (zone : ℝ) := by
    have : (1 : ℝ) ≤ zone := by exact_mod_cast h.1
    linarith [show (0.9 : ℝ) ≤ 1 by norm_num]
  have zu : (zone : ℝ) < (60.1 : ℝ) := by
    have : (zone : ℝ) ≤ 60 := by exact_mod_cast h.2
    linarith [show (60 : ℝ) < 60.1 by norm_num]
  have tiny : (0 : ℝ) < (1.0e-10 : ℝ) := by norm_num
  have fnd : (Rs.rangeI (1 : ℤ) ((60 : ℤ) + 1)).find?
      (fun candidate => decide ((Num.abs ((Num.ofInt candidate : ℝ) - (zone : ℝ))) < (1.0e-10 : ℝ))) = some zone := by
    have mem : zone ∈ Rs.rangeI (1 : ℤ) ((60 : ℤ) + 1) := by
      rw [← Array.mem_toList_iff, Gen.iso19111.alternatives_index.mem_rangeI]; omega
    cases e : (Rs.rangeI (1 : ℤ) ((60 : ℤ) + 1)).find?
        (fun candidate => decide ((Num.abs ((Num.ofInt candidate : ℝ) - (zone : ℝ))) < (1.0e-10 : ℝ))) with
    | none =>
      have := Array.find?_eq_none.mp e zone mem
      simp [tiny] at this
    | some w =>
      have q := Array.find?_some e
      simp only [decide_eq_true_eq, num_abs, num_ofInt] at q
      have q1 : |((w - zone : ℤ) : ℝ)| < 1 := by
        push_cast; exact lt_trans q (by norm_num)
      have : |w - zone| < 1 := by exact_mod_cast q1
      have : w = zone := by have := Int.abs_lt_one_iff.mp this; omega
      rw [this]
  have dg : is_degree (α := ℝ) (UnitOfMeasure.degree (α := ℝ)) = true := by
    simp [is_degree, UnitOfMeasure.kind', UnitOfMeasure.conversion_to_si, UnitOfMeasure.degree]
    norm_num
  have mt : is_metre (α := ℝ) (UnitOfMeasure.metre (α := ℝ)) = true := by
    simp [is_metre, UnitOfMeasure.kind', UnitOfMeasure.conversion_to_si, UnitOfMeasure.metre]
    norm_num
  have v1 : ¬ |(0 : ℝ)| ≥ (1.0e-10 : ℝ) := by rw [abs_zero]; exact not_le.mpr tiny
  have v2 : ¬ (¬ (decide ((0.9 : ℝ) ≤ (zone : ℝ)) && decide ((zone : ℝ) < (60.1 : ℝ))) = true ∨
      |(zone : ℝ) - Num.round (zone : ℝ)| ≥ (1.0e-10 : ℝ)) := by
    rw [num_round_int, sub_self, abs_zero]
    simp [zl, zu, not_le.mpr tiny]
  have v3 : ¬ (UnitKind.Scale ≠ UnitKind.Scale ∨ |(0.9996 : ℝ) - (0.9996 : ℝ)| ≥ (1.0e-10 : ℝ)) := by
    rw [sub_self, abs_zero]; simp [not_le.mpr tiny]
  have v4 : (500000 : ℝ) = (500000.0 : ℝ) := by norm_num
  have uk : (UnitOfMeasure.unity (α := ℝ)).kind = UnitKind.Scale := rfl
  unfold Conversion.utm_zone
  simp only [code, decide_true, Bool.true_or, not_true, if_false, r1, r2, r3, r4, r5, Option.or_some, bind,
    Option.bind, Measure.value', Measure.unit', deg, met, num, Measure.angle, Measure.length, Measure.scale,
    UnitOfMeasure.kind', uk, num_abs, num_eq, num_ofInt, v1, dg, mt, zr, v3, if_neg v2, v4]
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have n0 : |(0 : ℝ) - (0.0 : ℝ)| < (1.0e-10 : ℝ) := by
      rw [show (0.0 : ℝ) = 0 by norm_num, sub_self, abs_zero]; exact tiny
    simp only [num_abs, num_ofInt] at fnd
    simp only [Option.or, dg, zr, if_neg v2, not_true, if_false, if_pos n0, fnd]
    exact if_neg (by simp)
  · have n1 : ¬ |(10000000 : ℝ) - (0.0 : ℝ)| < (1.0e-10 : ℝ) := by
      rw [show (0.0 : ℝ) = 0 by norm_num, sub_zero]; norm_num
    have n2 : |(10000000 : ℝ) - (10000000.0 : ℝ)| < (1.0e-10 : ℝ) := by
      rw [show (10000000.0 : ℝ) = 10000000 by norm_num, sub_self, abs_zero]; exact tiny
    simp only [num_abs, num_ofInt] at fnd
    simp only [Option.or, dg, zr, if_neg v2, not_true, if_false, if_neg n1, if_pos n2, fnd]
    exact if_neg (by simp)

/-- Reading back: `utm_zone` (what `is_utm` reports) recognises the conversion built for zone `n` as zone `n` of the
same hemisphere. -/
theorem utm_recognised (props : OpProps) (zone : ℤ) (h : 1 ≤ zone ∧ zone ≤ 60) :
    (∃ c : Conversion ℝ, Conversion.create_utm_north props zone = .ok c ∧ c.utm_zone = some (zone, .North)) ∧
    (∃ c : Conversion ℝ, Conversion.create_utm_south props zone = .ok c ∧ c.utm_zone = some (zone, .South)) := by
  obtain ⟨⟨c, e, m, r⟩, ⟨d, e', m', r'⟩⟩ := utm_values props zone h
  exact ⟨⟨c, e, utm_zone_of c zone 0 _ h m r (.inl ⟨rfl, rfl⟩)⟩,
    ⟨d, e', utm_zone_of d zone 10000000 _ h m' r' (.inr ⟨rfl, rfl⟩)⟩⟩

end ProjProofs.BuildCode
