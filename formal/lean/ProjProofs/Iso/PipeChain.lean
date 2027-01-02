import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.buildop.transformations.s04
import ProjProofs.LemmasC

/-! # A built Helmert transformation gives its values back to the PROJ exporter -/

set_option maxRecDepth 100000

namespace ProjProofs.PipeChain
open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.parammap ProjModel.Gen.iso19111.transform_export
open ProjModel.Gen.iso19111.buildop ProjModel.Gen.iso19111.buildop.transformations

theorem parsed (k : ℤ) (h : k = 8605 ∨ k = 8606 ∨ k = 8607 ∨ k = 8608 ∨ k = 8609 ∨ k = 8610 ∨ k = 8611) :
    Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (toString k) = .ok k := by
  have go (k : ℤ) (d : List Char) (hd : (toString k).toList = d)
      (e : (match (generalizing := false) (some ()) with | _ => True)) : True := trivial
  have aux (k : ℤ) (d : List Char) (hd : (toString k).toList = d) :
      Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (toString k) =
        Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (String.ofList d) := by
    rw [← hd, String.ofList_toList]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [aux 8605 ['8','6','0','5'] (by decide)]; rfl
  · rw [aux 8606 ['8','6','0','6'] (by decide)]; rfl
  · rw [aux 8607 ['8','6','0','7'] (by decide)]; rfl
  · rw [aux 8608 ['8','6','0','8'] (by decide)]; rfl
  · rw [aux 8609 ['8','6','0','9'] (by decide)]; rfl
  · rw [aux 8610 ['8','6','1','0'] (by decide)]; rfl
  · rw [aux 8611 ['8','6','1','1'] (by decide)]; rfl

theorem code_of (n : String) (k : ℤ) (v : ParameterValue ℝ)
    (hp : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (toString k) = .ok k) :
    Parameter.epsg_code (α := ℝ) ⟨n, "EPSG", toString k, v⟩ = k := by
  have e : Rs.eqIgnoreCase "EPSG" "EPSG" = true := by simp [Rs.eqIgnoreCase]
  unfold Parameter.epsg_code
  simp only [Id.run, Parameter.code_space', Parameter.code', e, ↓reduceIte, hp]
  rfl

theorem method_of (code : ℤ) (h : code = 9606 ∨ code = 1033 ∨ code = 9607 ∨ code = 1032 ∨ code = 1037 ∨ code = 1038) : ∃ m, method_by_code (α := ℝ) code = some m ∧
    m.params.toList.map (fun p => p.epsg_code) = [8605, 8606, 8607, 8608, 8609, 8610, 8611] := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, rfl⟩

/-- The same for any of these seven-parameter method codes. -/
theorem seven_read_back (props : Gen.iso19111.buildop.OpProps) (source target : Crs ℝ) (code : ℤ)
    (hc : code = 9606 ∨ code = 1033 ∨ code = 9607 ∨ code = 1032 ∨ code = 1037 ∨ code = 1038) (x y z rx ry rz s : ℝ) (acc : Option ℝ)
    (op : Transformation ℝ)
    (h : build (α := ℝ) props source target code
      (helmert_values (α := ℝ) #[x, y, z] #[rx, ry, rz] s) acc = .ok op) :
    si_value (α := ℝ) op 8605 = x ∧ si_value (α := ℝ) op 8606 = y ∧ si_value (α := ℝ) op 8607 = z ∧
      numeric (α := ℝ) op 8608 (ARC_SECOND (α := ℝ)) = rx ∧ numeric (α := ℝ) op 8609 (ARC_SECOND (α := ℝ)) = ry ∧
      numeric (α := ℝ) op 8610 (ARC_SECOND (α := ℝ)) = rz ∧
      numeric (α := ℝ) op 8611 (PARTS_PER_MILLION (α := ℝ)) = s := by
  obtain ⟨m, hm, hp⟩ := method_of code hc
  obtain ⟨l, hl⟩ : ∃ l, m.params = l.toArray := ⟨m.params.toList, by simp⟩
  rw [hl] at hp
  simp only at hp
  have len : l.length = 7 := by simpa using congrArg List.length hp
  match l, len with
  | [p0, p1, p2, p3, p4, p5, p6], _ =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := hp
    have e1 : (648000.0 : ℝ) = 648000 := by norm_num
    have e2 : (1.0e-6 : ℝ) = 1 / 1000000 := by norm_num
    have e3 : (1.0 : ℝ) = 1 := by norm_num
    have hpi : (Num.pi : ℝ) = Real.pi := rfl
    unfold build Transformation.create_from_code at h
    rw [hm] at h
    simp [Rs.okOr, mapped_method, helmert_values, Id.run, hl, bind, Except.bind, pure, Except.pure,
      c0, c1, c2, c3, c4, c5, c6] at h
    have q (k : ℤ) (hk : k = 8605 ∨ k = 8606 ∨ k = 8607 ∨ k = 8608 ∨ k = 8609 ∨ k = 8610 ∨ k = 8611)
        (n : String) (v : ParameterValue ℝ) :
        Parameter.epsg_code (α := ℝ) ⟨n, "EPSG", Int.repr k, v⟩ = k := code_of n k v (parsed k hk)
    have i4 : Rs.idx #[x, y, z, rx, ry, rz, s] 4 = ry := rfl
    have i5 : Rs.idx #[x, y, z, rx, ry, rz, s] 5 = rz := rfl
    have i6 : Rs.idx #[x, y, z, rx, ry, rz, s] 6 = s := rfl
    have q0 := q 8605 (by simp)
    have q1 := q 8606 (by simp)
    have q2 := q 8607 (by simp)
    have q3 := q 8608 (by simp)
    have q4 := q 8609 (by simp)
    have q5 := q 8610 (by simp)
    have q6 := q 8611 (by simp)
    have ha : Real.pi / 648000 = Real.pi / 180 / 3600 := by ring
    have e4 : (180.0 : ℝ) = 180 := by norm_num
    have e5 : (3600.0 : ℝ) = 3600 := by norm_num
    have ne : Real.pi / 180 / 3600 ≠ 0 := by positivity
    split at h
    all_goals
      injection h with h
      subst h
      unfold numeric si_value measure_by_code measure_of_method measure_in
      simp [Transformation.parameters', Transformation.method', Parameter.value', ParameterValue.length, Measure.length,
        UnitOfMeasure.metre, arc_second, parts_per_million, UnitOfMeasure.new, Measure.si_value, ARC_SECOND,
        PARTS_PER_MILLION, q0, q1, q2, q3, q4, q5, q6, e1, e2, e3, e4, e5, hpi, ha, i4, i5, i6, mul_div_cancel_right₀ _ ne]

/-- **Build then read**: a position vector transformation built from seven values gives back, for each EPSG parameter
code the PROJ exporter asks for, the translation in metres and the rotation and scale in the unit they were given in
(arc-seconds and parts per million). -/
theorem position_vector_read_back (props : Gen.iso19111.buildop.OpProps) (source target : Crs ℝ)
    (x y z rx ry rz s : ℝ) (acc : Option ℝ) (op : Transformation ℝ)
    (h : Transformation.create_position_vector (α := ℝ) props source target #[x, y, z, rx, ry, rz, s] acc = .ok op) :
    si_value (α := ℝ) op 8605 = x ∧ si_value (α := ℝ) op 8606 = y ∧ si_value (α := ℝ) op 8607 = z ∧
      numeric (α := ℝ) op 8608 (ARC_SECOND (α := ℝ)) = rx ∧ numeric (α := ℝ) op 8609 (ARC_SECOND (α := ℝ)) = ry ∧
      numeric (α := ℝ) op 8610 (ARC_SECOND (α := ℝ)) = rz ∧
      numeric (α := ℝ) op 8611 (PARTS_PER_MILLION (α := ℝ)) = s := by
  unfold Transformation.create_position_vector at h
  cases g : HelmertDomain.of source target with
  | error e => rw [g] at h; cases h
  | ok d =>
    rw [g] at h
    cases d <;> exact seven_read_back props source target _ (by decide) x y z rx ry rz s acc op h

/-- **Coordinate frame rotation** (EPSG 9607, 1032 between geocentric CRS, 1038 between 3D ones): the values given come back too,
rotations with the sign given. -/
theorem coordinate_frame_read_back (props : Gen.iso19111.buildop.OpProps) (source target : Crs ℝ)
    (x y z rx ry rz s : ℝ) (acc : Option ℝ) (op : Transformation ℝ)
    (h : Transformation.create_coordinate_frame_rotation (α := ℝ) props source target #[x, y, z, rx, ry, rz, s] acc =
      .ok op) :
    si_value (α := ℝ) op 8605 = x ∧ si_value (α := ℝ) op 8606 = y ∧ si_value (α := ℝ) op 8607 = z ∧
      numeric (α := ℝ) op 8608 (ARC_SECOND (α := ℝ)) = rx ∧ numeric (α := ℝ) op 8609 (ARC_SECOND (α := ℝ)) = ry ∧
      numeric (α := ℝ) op 8610 (ARC_SECOND (α := ℝ)) = rz ∧
      numeric (α := ℝ) op 8611 (PARTS_PER_MILLION (α := ℝ)) = s := by
  unfold Transformation.create_coordinate_frame_rotation at h
  cases g : HelmertDomain.of source target with
  | error e => rw [g] at h; cases h
  | ok d =>
    rw [g] at h
    cases d <;> exact seven_read_back props source target _ (by decide) x y z rx ry rz s acc op h

/-- Between geocentric CRS the coordinate frame rotation is the geocentric method, EPSG 1032; two CRS that do not go together are
refused. -/
theorem coordinate_frame_geocentric (props : Gen.iso19111.buildop.OpProps) (source target : Crs ℝ)
    (helmert : Array ℝ) (acc : Option ℝ) :
    (HelmertDomain.of (α := ℝ) source target = .ok .Geocentric →
      Transformation.create_coordinate_frame_rotation (α := ℝ) props source target helmert acc =
        build (α := ℝ) props source target 1032 (helmert_values (α := ℝ) #[Rs.idx helmert 0, Rs.idx helmert 1, Rs.idx helmert 2]
          #[Rs.idx helmert 3, Rs.idx helmert 4, Rs.idx helmert 5] (Rs.idx helmert 6)) acc) ∧
    (∀ e, HelmertDomain.of (α := ℝ) source target = .error e →
      Transformation.create_coordinate_frame_rotation (α := ℝ) props source target helmert acc = .error e) := by
  unfold Transformation.create_coordinate_frame_rotation
  exact ⟨fun h => by rw [h]; rfl, fun e h => by rw [h]; rfl⟩

/-- **`+towgs84` with seven values**: the transformation built gives the seven values back, under the codes and in the
units the `helmert` step is written from. -/
theorem towgs84_seven_read_back (source : Crs ℝ) (x y z rx ry rz s : ℝ) (op : Transformation ℝ)
    (h : Transformation.create_towgs84 (α := ℝ) source #[x, y, z, rx, ry, rz, s] = .ok op) :
    si_value (α := ℝ) op 8605 = x ∧ si_value (α := ℝ) op 8606 = y ∧ si_value (α := ℝ) op 8607 = z ∧
      numeric (α := ℝ) op 8608 (ARC_SECOND (α := ℝ)) = rx ∧ numeric (α := ℝ) op 8609 (ARC_SECOND (α := ℝ)) = ry ∧
      numeric (α := ℝ) op 8610 (ARC_SECOND (α := ℝ)) = rz ∧
      numeric (α := ℝ) op 8611 (PARTS_PER_MILLION (α := ℝ)) = s := by
  unfold Transformation.create_towgs84 at h
  have n7 : Int.ofNat (#[x, y, z, rx, ry, rz, s] : Array ℝ).size = 7 := rfl
  simp only [n7] at h
  cases hg : towgs84_geodetic (α := ℝ) source with
  | none => rw [hg] at h; exact absurd h (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])
  | some g =>
    rw [hg] at h
    exact position_vector_read_back _ _ _ x y z rx ry rz s none op h

end ProjProofs.PipeChain
