import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.buildop.transformations.s04
import ProjProofs.LemmasC

/-! # A built 15 parameter Helmert transformation gives its values back to the PROJ exporter -/

set_option maxRecDepth 100000

namespace ProjProofs.PipeChainRates
open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.parammap ProjModel.Gen.iso19111.transform_export
open ProjModel.Gen.iso19111.buildop ProjModel.Gen.iso19111.buildop.transformations

theorem parsed (k : ℤ) (h : k = 8605 ∨ k = 8606 ∨ k = 8607 ∨ k = 8608 ∨ k = 8609 ∨ k = 8610 ∨ k = 8611 ∨ k = 1040 ∨ k = 1041 ∨ k = 1042 ∨ k = 1043 ∨ k = 1044 ∨ k = 1045 ∨ k = 1046 ∨ k = 1047) :
    Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (toString k) = .ok k := by
  have aux (k : ℤ) (d : List Char) (hd : (toString k).toList = d) :
      Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (toString k) =
        Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (String.ofList d) := by
    rw [← hd, String.ofList_toList]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [aux 8605 ['8','6','0','5'] (by decide)]; rfl
  · rw [aux 8606 ['8','6','0','6'] (by decide)]; rfl
  · rw [aux 8607 ['8','6','0','7'] (by decide)]; rfl
  · rw [aux 8608 ['8','6','0','8'] (by decide)]; rfl
  · rw [aux 8609 ['8','6','0','9'] (by decide)]; rfl
  · rw [aux 8610 ['8','6','1','0'] (by decide)]; rfl
  · rw [aux 8611 ['8','6','1','1'] (by decide)]; rfl
  · rw [aux 1040 ['1','0','4','0'] (by decide)]; rfl
  · rw [aux 1041 ['1','0','4','1'] (by decide)]; rfl
  · rw [aux 1042 ['1','0','4','2'] (by decide)]; rfl
  · rw [aux 1043 ['1','0','4','3'] (by decide)]; rfl
  · rw [aux 1044 ['1','0','4','4'] (by decide)]; rfl
  · rw [aux 1045 ['1','0','4','5'] (by decide)]; rfl
  · rw [aux 1046 ['1','0','4','6'] (by decide)]; rfl
  · rw [aux 1047 ['1','0','4','7'] (by decide)]; rfl

theorem code_of (n : String) (k : ℤ) (v : ParameterValue ℝ)
    (hp : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (toString k) = .ok k) :
    Parameter.epsg_code (α := ℝ) ⟨n, "EPSG", toString k, v⟩ = k := by
  have e : Rs.eqIgnoreCase "EPSG" "EPSG" = true := by simp [Rs.eqIgnoreCase]
  unfold Parameter.epsg_code
  simp only [Id.run, Parameter.code_space', Parameter.code', e, ↓reduceIte, hp]
  rfl

theorem method_of (code : ℤ) (h : code = 1054 ∨ code = 1057 ∨ code = 1053 ∨ code = 1056 ∨ code = 1055 ∨ code = 1058) : ∃ m, method_by_code (α := ℝ) code = some m ∧
    m.params.toList.map (fun p => p.epsg_code) = [8605, 8606, 8607, 8608, 8609, 8610, 8611, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047] := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, rfl⟩

local notation "asec" => Real.pi / 180 / 3600

/-- What the exporter reads of a 15 parameter operation: metres, arc-seconds, ppm, the same per year, and the epoch. -/
def ReadsBack (op : Transformation ℝ) (h r : Fin 7 → ℝ) (t : ℝ) : Prop :=
  si_value (α := ℝ) op 8605 = h 0 ∧ si_value (α := ℝ) op 8606 = h 1 ∧ si_value (α := ℝ) op 8607 = h 2 ∧
    numeric (α := ℝ) op 8608 asec = h 3 ∧ numeric (α := ℝ) op 8609 asec = h 4 ∧ numeric (α := ℝ) op 8610 asec = h 5 ∧
    numeric (α := ℝ) op 8611 (1 / 1000000) = h 6 ∧
    numeric (α := ℝ) op 1040 (1 / 31556925.445) = r 0 ∧ numeric (α := ℝ) op 1041 (1 / 31556925.445) = r 1 ∧
    numeric (α := ℝ) op 1042 (1 / 31556925.445) = r 2 ∧ numeric (α := ℝ) op 1043 (asec / 31556925.445) = r 3 ∧
    numeric (α := ℝ) op 1044 (asec / 31556925.445) = r 4 ∧ numeric (α := ℝ) op 1045 (asec / 31556925.445) = r 5 ∧
    numeric (α := ℝ) op 1046 (1 / 1000000 / 31556925.445) = r 6 ∧ numeric (α := ℝ) op 1047 31556925.445 = t

/-- **Build then read, 15 parameters** (EPSG 1054 and 1057, 1053 and 1056 between geocentric CRS, 1055 and 1058 between 3D ones): the values given come back, and the epoch in years. -/
theorem time_dependent_read_back (props : Gen.iso19111.buildop.OpProps) (source target : Crs ℝ) (code : ℤ)
    (hc : code = 1054 ∨ code = 1057 ∨ code = 1053 ∨ code = 1056 ∨ code = 1055 ∨ code = 1058) (x y z rx ry rz s a b c d e f g t : ℝ) (acc : Option ℝ)
    (op : Transformation ℝ)
    (h : build (α := ℝ) props source target code
      (time_dependent_values (α := ℝ) #[x, y, z, rx, ry, rz, s] #[a, b, c, d, e, f, g] t) acc = .ok op) :
    ReadsBack op ![x, y, z, rx, ry, rz, s] ![a, b, c, d, e, f, g] t := by
  obtain ⟨m, hm, hp⟩ := method_of code hc
  obtain ⟨l, hl⟩ : ∃ l, m.params = l.toArray := ⟨m.params.toList, by simp⟩
  rw [hl] at hp
  simp only at hp
  have len : l.length = 15 := by simpa using congrArg List.length hp
  match l, len with
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14], _ =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hp
    have e1 : (648000.0 : ℝ) = 648000 := by norm_num
    have e2 : (1.0e-6 : ℝ) = 1 / 1000000 := by norm_num
    have e3 : (1.0 : ℝ) = 1 := by norm_num
    have hpi : (Num.pi : ℝ) = Real.pi := rfl
    have hy : Gen.iso19111.buildop.transformations.YEAR (α := ℝ) = 31556925.445 := rfl
    have hl7 : (#[a, b, c, d, e, f, g].mapIdx fun k x => ((k : Int), x)) =
        #[(0, a), (1, b), (2, c), (3, d), (4, e), (5, f), (6, g)] := by
      rfl
    have i1 : Rs.idx #[x, y, z, rx, ry, rz, s] 4 = ry := rfl
    have i2 : Rs.idx #[x, y, z, rx, ry, rz, s] 5 = rz := rfl
    have i3 : Rs.idx #[x, y, z, rx, ry, rz, s] 6 = s := rfl
    unfold build Transformation.create_from_code at h
    rw [hm] at h
    simp [Rs.okOr, mapped_method, time_dependent_values, rate_values, helmert_values, Id.run, hl, hl7,
      ← Array.forIn_toList, List.forIn_cons, LotC.id_bind, bind, Except.bind, pure, Except.pure, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14,
      i1, i2, i3] at h
    have q (k : ℤ) (hk : k = 8605 ∨ k = 8606 ∨ k = 8607 ∨ k = 8608 ∨ k = 8609 ∨ k = 8610 ∨ k = 8611 ∨ k = 1040 ∨ k = 1041 ∨ k = 1042 ∨ k = 1043 ∨ k = 1044 ∨ k = 1045 ∨ k = 1046 ∨ k = 1047)
        (n : String) (v : ParameterValue ℝ) :
        Parameter.epsg_code (α := ℝ) ⟨n, "EPSG", Int.repr k, v⟩ = k := code_of n k v (parsed k hk)
    have q0 := q 8605 (by simp)
    have q1 := q 8606 (by simp)
    have q2 := q 8607 (by simp)
    have q3 := q 8608 (by simp)
    have q4 := q 8609 (by simp)
    have q5 := q 8610 (by simp)
    have q6 := q 8611 (by simp)
    have q7 := q 1040 (by simp)
    have q8 := q 1041 (by simp)
    have q9 := q 1042 (by simp)
    have q10 := q 1043 (by simp)
    have q11 := q 1044 (by simp)
    have q12 := q 1045 (by simp)
    have q13 := q 1046 (by simp)
    have q14 := q 1047 (by simp)
    have ha : Real.pi / 648000 = asec := by ring
    have ne : asec ≠ 0 := by positivity
    have ny : (31556925.445 : ℝ) ≠ 0 := by norm_num
    have ney : asec / 31556925.445 ≠ 0 := div_ne_zero ne ny
    have nu : (1 : ℝ) / 31556925.445 ≠ 0 := by norm_num
    have nm : (1 : ℝ) / 1000000 / 31556925.445 ≠ 0 := by norm_num
    have nm' : (1 : ℝ) / 1000000 ≠ 0 := by norm_num
    split at h
    all_goals
      injection h with h
      subst h
      unfold ReadsBack numeric si_value measure_by_code measure_of_method measure_in
      simp [Transformation.parameters', Transformation.method', Parameter.value', ParameterValue.length, Measure.length,
        UnitOfMeasure.metre, arc_second, parts_per_million, UnitOfMeasure.new, Measure.si_value, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14,
        e1, e2, e3, hpi, hy, ha, mul_div_cancel_right₀ _ ne]
      exact ⟨inv_mul_cancel_right₀ ny _, inv_mul_cancel_right₀ ny _, inv_mul_cancel_right₀ ny _,
        mul_div_cancel_right₀ _ ney, mul_div_cancel_right₀ _ ney, mul_div_cancel_right₀ _ ney,
        mul_div_cancel_right₀ _ (show (1000000 : ℝ)⁻¹ / 31556925.445 ≠ 0 by norm_num), mul_div_cancel_right₀ _ ny⟩

/-- Both dated constructors, whatever the source, give back what they were built from. -/
theorem dated_constructors_read_back (props : Gen.iso19111.buildop.OpProps) (source target : Crs ℝ)
    (x y z rx ry rz s a b c d e f g t : ℝ) (acc : Option ℝ) (op : Transformation ℝ)
    (h : Transformation.create_time_dependent_position_vector (α := ℝ) props source target #[x, y, z, rx, ry, rz, s]
        #[a, b, c, d, e, f, g] t acc = .ok op ∨
      Transformation.create_time_dependent_coordinate_frame_rotation (α := ℝ) props source target #[x, y, z, rx, ry, rz, s]
        #[a, b, c, d, e, f, g] t acc = .ok op) :
    ReadsBack op ![x, y, z, rx, ry, rz, s] ![a, b, c, d, e, f, g] t := by
  rcases h with h | h
  · unfold Transformation.create_time_dependent_position_vector at h
    cases k : HelmertDomain.of source target with
    | error e => rw [k] at h; cases h
    | ok dom =>
      rw [k] at h
      cases dom <;> simp only [HelmertDomain.pick, bind, Except.bind] at h <;> exact time_dependent_read_back props source target _ (by decide) x y z rx ry rz s a b c d e f g t acc op h
  · unfold Transformation.create_time_dependent_coordinate_frame_rotation at h
    cases k : HelmertDomain.of source target with
    | error e => rw [k] at h; cases h
    | ok dom =>
      rw [k] at h
      cases dom <;> simp only [HelmertDomain.pick, bind, Except.bind] at h <;> exact time_dependent_read_back props source target _ (by decide) x y z rx ry rz s a b c d e f g t acc op h

end ProjProofs.PipeChainRates
