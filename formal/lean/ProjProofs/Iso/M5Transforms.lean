import ProjProofs.Iso.BuildReads
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.buildop.transformations.s01
import ProjModel.Gen.iso19111.buildop.transformations.s04

/-! # `Transformation::create_*`: the EPSG method, and each argument under the code of its parameter -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjProofs.M5Transforms
open ProjModel ProjModel.LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.parammap
open ProjModel.Gen.iso19111.buildop ProjModel.Gen.iso19111.buildop.transformations

/-- The constructor succeeds: the method has this EPSG code, the accuracy is the one given, the parameters have these codes and
these values, in this order, and the transformation has the name given, if any. -/
def Made (props : OpProps) (acc : Option ℝ) (r : Except FactoryError (Transformation ℝ)) (code : ℤ)
    (l : List (String × ParameterValue ℝ)) : Prop :=
  ∃ t, r = .ok t ∧ t.method.code = toString code ∧ t.method.code_space = "EPSG" ∧ t.accuracy = acc ∧
    t.parameters.toList.map (fun p => (p.code, p.value)) = l ∧ ∀ n, props.name = some n → t.identified.name = n

private theorem build_made (props : OpProps) (S T : Crs ℝ) (acc : Option ℝ) (code : ℤ) (codes : List ℤ)
    (vals : List (ParameterValue ℝ))
    (h : ∃ m, method_by_code (α := ℝ) code = some m ∧ m.epsg_code = code ∧ m.params.toList.map (·.epsg_code) = codes)
    (c0 : code ≠ 0) (e0 : (toString code).isEmpty = false) (nz : ∀ c ∈ codes, c ≠ 0) (len : vals.length = codes.length) :
    Made props acc (build props S T code vals.toArray acc) code ((codes.map toString).zip vals) := by
  obtain ⟨m, h1, h2, h3⟩ := h
  have n : m.params.size = vals.length := by rw [len, ← h3, List.length_map, Array.length_toList]
  have ps : List.map (fun p : Parameter ℝ => (p.code, p.value)) (Array.map (fun x : ParamMap × ParameterValue ℝ =>
        ({ name := x.1.wkt2_name, code_space := if x.1.epsg_code = 0 then "" else "EPSG",
           code := if x.1.epsg_code = 0 then "" else toString x.1.epsg_code, value := x.2 } : Parameter ℝ))
        (m.params.zip vals.toArray)).toList = (codes.map toString).zip vals := by
    simp only [Array.toList_map, Array.toList_zip, List.map_map]
    rw [← h3] at nz ⊢
    clear h1 h2 h3 n len
    generalize m.params.toList = qs at nz ⊢
    induction qs generalizing vals with
    | nil => simp
    | cons p qs ih => cases vals with
      | nil => simp
      | cons v vs =>
        have np : p.epsg_code ≠ 0 := nz _ (by simp)
        have := ih vs (fun c hc => nz c (by simp only [List.map_cons, List.mem_cons]; exact .inr hc))
        simpa [np] using this
  have idn : ∀ k, props.name = some k → (identified_from (α := ℝ) props m.wkt2_name).name = k := by
    intro k hk
    rcases props with ⟨a, s, c, r⟩
    dsimp only at hk; subst hk
    unfold identified_from Identified.with_id
    cases s <;> cases c <;> simp [Id.run, pure, bind, Identified.named]
    split <;> rfl
  have e1 : ¬ code.repr = "" := by simpa using e0
  unfold build Transformation.create_from_code
  rw [h1]
  simp only [Rs.okOr, bind, Except.bind, mapped_method, List.size_toArray, n, ne_eq, not_true, ite_false, pure, Except.pure]
  cases hn : props.name with
  | none =>
    refine ⟨_, rfl, ?_, ?_, rfl, ps, fun k hk => by rw [hn] at hk; cases hk⟩
    · simp [OperationMethod.named_code, h2, c0]
    · simp [OperationMethod.named_code, h2, c0, e1]
  | some k =>
    refine ⟨_, rfl, ?_, ?_, rfl, ps, fun k' hk => ?_⟩
    · simp [OperationMethod.named_code, h2, c0]
    · simp [OperationMethod.named_code, h2, c0, e1]
    · exact idn k' hk

/-- Offsets of latitude, longitude and height: 9619, 9618 and 9660, whose heights are two different parameters; and the vertical
offset 9616 and the longitude rotation 9601, which has no accuracy. -/
theorem m5_offsets (props : OpProps) (S T : Crs ℝ) (a b h : ℝ) (acc : Option ℝ) :
    Made props acc (Transformation.create_geographic_2d_offsets props S T a b acc) 9619 [("8601", .angle a), ("8602", .angle b)] ∧
    Made props acc (Transformation.create_geographic_2d_with_height_offsets props S T a b h acc) 9618
      [("8601", .angle a), ("8602", .angle b), ("8604", .length h)] ∧
    Made props acc (Transformation.create_geographic_3d_offsets props S T a b h acc) 9660
      [("8601", .angle a), ("8602", .angle b), ("8603", .length h)] ∧
    Made props acc (Transformation.create_vertical_offset props S T h acc) 9616 [("8603", .length h)] ∧
    Made props none (Transformation.create_longitude_rotation props S T b) 9601 [("8602", .angle b)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact build_made props S T acc 9619 [8601, 8602] [.angle a, .angle b] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl
  · exact build_made props S T acc 9618 [8601, 8602, 8604] [.angle a, .angle b, .length h] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl
  · exact build_made props S T acc 9660 [8601, 8602, 8603] [.angle a, .angle b, .length h] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl
  · exact build_made props S T acc 9616 [8603] [.length h] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl
  · exact build_made props S T none 9601 [8602] [.angle b] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl

/-- The two methods that read a file: NTv2 (9615) and VERTCON (9658). -/
theorem m5_files (props : OpProps) (S T : Crs ℝ) (f : String) (acc : Option ℝ) :
    Made props acc (Transformation.create_ntv2 props S T f acc) 9615 [("8656", .filename f)] ∧
    Made props acc (Transformation.create_vertcon props S T f acc) 9658 [("8732", .filename f)] :=
  ⟨build_made props S T acc 9615 [8656] [.filename f] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl,
   build_made props S T acc 9658 [8732] [.filename f] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl⟩

/-- Molodensky and its abridged form take three translations, the difference of the axes and that of the flattenings. -/
theorem m5_molodensky (props : OpProps) (S T : Crs ℝ) (x y z da df : ℝ) (acc : Option ℝ) :
    let l := [("8605", .length x), ("8606", .length y), ("8607", .length z), ("8654", .length da), ("8655", .scale df)]
    Made props acc (Transformation.create_molodensky props S T #[x, y, z, da, df] acc) 9604 l ∧
    Made props acc (Transformation.create_abridged_molodensky props S T #[x, y, z, da, df] acc) 9605 l :=
  ⟨build_made props S T acc 9604 [8605, 8606, 8607, 8654, 8655] [.length x, .length y, .length z, .length da, .scale df]
     ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl,
   build_made props S T acc 9605 [8605, 8606, 8607, 8654, 8655] [.length x, .length y, .length z, .length da, .scale df]
     ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl⟩

/-- Three translations are the method 1031 between geocentric CRS, 9603 between 2D geographic ones and 1035 between geographic
ones of which one is 3D; two CRS that do not go together are refused. -/
theorem m5_translations (props : OpProps) (S T : Crs ℝ) (x y z : ℝ) (acc : Option ℝ) :
    (∀ d, transformations.HelmertDomain.of S T = .ok d →
      Made props acc (Transformation.create_geocentric_translations props S T x y z acc)
        (match d with | .Geocentric => 1031 | .Geographic2D => 9603 | .Geographic3D => 1035)
        [("8605", .length x), ("8606", .length y), ("8607", .length z)]) ∧
    (∀ e, transformations.HelmertDomain.of S T = .error e →
      Transformation.create_geocentric_translations props S T x y z acc = .error e) := by
  unfold Transformation.create_geocentric_translations
  refine ⟨fun d h => ?_, fun e h => by rw [h]; rfl⟩
  rw [h]
  cases d
  · exact build_made props S T acc 1031 [8605, 8606, 8607] [.length x, .length y, .length z] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl
  · exact build_made props S T acc 9603 [8605, 8606, 8607] [.length x, .length y, .length z] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl
  · exact build_made props S T acc 1035 [8605, 8606, 8607] [.length x, .length y, .length z] ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) rfl

/-- A code that EPSG does not have here, or 0, is refused by name. -/
theorem m5_unknown_code (props : OpProps) (S T : Crs ℝ) (code : ℤ) (vals : Array (ParameterValue ℝ)) (d : ObjectDomain ℝ)
    (h : method_by_code (α := ℝ) code = none) :
    Transformation.create_from_code props S T code vals d = .error (.Invalid ("unknown operation method EPSG:" ++ toString code)) := by
  unfold Transformation.create_from_code
  rw [h]; rfl

end ProjProofs.M5Transforms
