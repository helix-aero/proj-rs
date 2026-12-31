import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.proj_crs.s05
import ProjModel.Gen.iso19111.model.s03

/-! # An ellipsoid written in a PROJ string is the ellipsoid read back -/

namespace ProjModel.X5Proj

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

private theorem x5_z0 : (0.0 : ℝ) = 0 := by norm_num
private theorem x5_o1 : (1.0 : ℝ) = 1 := by norm_num

/-- The semi-major axis in metres. -/
noncomputable def X5Major (e : Ellipsoid ℝ) : ℝ := e.semi_major_axis.si_value
/-- The semi-minor axis in metres, computed when it is not declared. -/
noncomputable def X5Minor (e : Ellipsoid ℝ) : ℝ := e.computed_semi_minor_axis.si_value

/-- The text of `x` reads back as a number within `ε`, relative. -/
def X5Reads (ε x : ℝ) : Prop :=
  ∃ y, (Rs.parseF (Gen.iso19111.pipeline.proj_number (α := ℝ) x) : Except Unit ℝ) = .ok y ∧ |y - x| ≤ ε * |x|

/-- The keys that `datum_from_proj` reads for the shape. -/
def X5ShapeKeys : List String := ["R", "datum", "ellps", "a", "b", "rf", "f", "e", "es"]

/-- `frame` keeps a meridian that is given, and is on longitude 0 without one. -/
def X5Meridian (frame : GeodeticReferenceFrame ℝ) (m : Option (PrimeMeridian ℝ)) : Prop :=
  (∀ pm, m = some pm → frame.prime_meridian = pm) ∧ (m = none → frame.prime_meridian.longitude.si_value = 0)

private def X5Built (frame : GeodeticReferenceFrame ℝ) (a b : ℝ) (m : Option (PrimeMeridian ℝ)) : Prop :=
  X5Major frame.ellipsoid = a ∧ X5Minor frame.ellipsoid = b ∧ X5Meridian frame m

private theorem x5_frame_meridian (e : Ellipsoid ℝ) (m : Option (PrimeMeridian ℝ)) :
    X5Meridian (frame_from_ellipsoid e m) m := by
  constructor
  · rintro pm rfl
    simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, meridian_for]
  · rintro rfl
    by_cases h : e.celestial_body = "Earth" <;>
    simp [h, frame_from_ellipsoid, GeodeticReferenceFrame.create, meridian_for, prime_meridian_named,
      PrimeMeridian.greenwich, Measure.si_value, x5_z0]

private theorem x5_two_axis_built (a b : ℝ) (m : Option (PrimeMeridian ℝ)) :
    X5Built (frame_from_ellipsoid (identified_ellipsoid a (Shape.TwoAxis b)) m) a b m := by
  refine ⟨?_, ?_, ?_⟩
  · simp [X5Major, frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_two_axis, Ellipsoid.create, Ellipsoid.semi_major_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, x5_o1]
  · simp [X5Minor, frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_two_axis, Ellipsoid.create, Ellipsoid.computed_semi_minor_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, x5_o1]
  · exact x5_frame_meridian _ m

private theorem x5_flat_built (a rf : ℝ) (m : Option (PrimeMeridian ℝ)) (h : rf ≠ 0) :
    X5Built (frame_from_ellipsoid (identified_ellipsoid a (Shape.Flattened rf)) m) a (a * (1 - 1 / rf)) m := by
  refine ⟨?_, ?_, ?_⟩
  · simp [X5Major, frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.semi_major_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, x5_o1]
  · simp [X5Minor, h, frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.computed_semi_minor_axis,
      Ellipsoid.inverse_flattening', Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_eq, num_ofScientific, x5_z0, x5_o1]
  · exact x5_frame_meridian _ m

private theorem x5_sphere_built (a : ℝ) (m : Option (PrimeMeridian ℝ)) :
    X5Built (frame_from_ellipsoid (sphere "unknown" a) m) a a m := by
  refine ⟨?_, ?_, ?_⟩
  · simp [X5Major, frame_from_ellipsoid, GeodeticReferenceFrame.create, sphere, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.semi_major_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, x5_o1]
  · simp [X5Minor, frame_from_ellipsoid, GeodeticReferenceFrame.create, sphere, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.computed_semi_minor_axis,
      Ellipsoid.inverse_flattening', Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_eq, num_ofScientific, x5_z0, x5_o1]
  · exact x5_frame_meridian _ m

private theorem x5_empty (y : ℝ) (s : String) (h : (Rs.parseF s : Except Unit ℝ) = .ok y) : s ≠ "" := by
  rintro rfl
  have : (Rs.parseF "" : Except Unit ℝ) = .error () := by rfl
  rw [this] at h
  cases h

private theorem x5_number (y : ℝ) (s msg : String) (h : (Rs.parseF s : Except Unit ℝ) = .ok y) :
    parse_proj_number s msg = .ok y := by
  unfold parse_proj_number
  rw [h]
  rfl

private theorem x5_read_R (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (s : String) (y : ℝ)
    (hm : prime_meridian_from_proj t = .ok m) (hR : token (α := ℝ) t "R" = s)
    (h : (Rs.parseF s : Except Unit ℝ) = .ok y) :
    datum_from_proj t = .ok (frame_from_ellipsoid (sphere "unknown" y) m) := by
  have e := x5_empty y s h
  unfold datum_from_proj
  simp [hm, hR, e, x5_number y s _ h, bind, Except.bind, pure, Except.pure, String.isEmpty_iff]

private theorem x5_read_ab (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (s u : String) (a b : ℝ)
    (hm : prime_meridian_from_proj t = .ok m) (hR : token (α := ℝ) t "R" = "")
    (hd : token (α := ℝ) t "datum" = "") (hl : token (α := ℝ) t "ellps" = "")
    (ha : token (α := ℝ) t "a" = s) (hb : token (α := ℝ) t "b" = u)
    (h : (Rs.parseF s : Except Unit ℝ) = .ok a) (h' : (Rs.parseF u : Except Unit ℝ) = .ok b) (p : 0 < a) :
    datum_from_proj t = .ok (frame_from_ellipsoid (identified_ellipsoid a (Shape.TwoAxis b)) m) := by
  have e := x5_empty a s h
  have e' := x5_empty b u h'
  unfold datum_from_proj
  norm_num [hm, hR, hd, hl, ha, hb, e, e', x5_number a s _ h, x5_number b u _ h', p, bind, Except.bind, pure,
    Except.pure, String.isEmpty_iff]

private theorem x5_read_arf (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (s u : String) (a rf : ℝ)
    (hm : prime_meridian_from_proj t = .ok m) (hR : token (α := ℝ) t "R" = "")
    (hd : token (α := ℝ) t "datum" = "") (hl : token (α := ℝ) t "ellps" = "")
    (ha : token (α := ℝ) t "a" = s) (hb : token (α := ℝ) t "b" = "") (hr : token (α := ℝ) t "rf" = u)
    (h : (Rs.parseF s : Except Unit ℝ) = .ok a) (h' : (Rs.parseF u : Except Unit ℝ) = .ok rf) (p : 0 < a) :
    datum_from_proj t = .ok (frame_from_ellipsoid (identified_ellipsoid a (Shape.Flattened rf)) m) := by
  have e := x5_empty a s h
  have e' := x5_empty rf u h'
  unfold datum_from_proj
  norm_num [hm, hR, hd, hl, ha, hb, hr, e, e', x5_number a s _ h, x5_number rf u _ h', p, bind, Except.bind, pure,
    Except.pure, String.isEmpty_iff, num_ofScientific, x5_z0, x5_o1]

private theorem x5_read_ellps (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (id : String)
    (hm : prime_meridian_from_proj t = .ok m) (hR : token (α := ℝ) t "R" = "")
    (hd : token (α := ℝ) t "datum" = "") (hl : token (α := ℝ) t "ellps" = id) (hid : id ≠ "")
    (ha : token (α := ℝ) t "a" = "") (hb : token (α := ℝ) t "b" = "") (hr : token (α := ℝ) t "rf" = "")
    (hf : token (α := ℝ) t "f" = "") (he : token (α := ℝ) t "e" = "") (hs : token (α := ℝ) t "es" = "") :
    datum_from_proj t = named_ellipsoid_datum id m := by
  unfold datum_from_proj
  rcases hn : named_ellipsoid_datum (α := ℝ) id m with x | f <;>
  simp [hm, hR, hd, hl, ha, hb, hr, hf, he, hs, hid, hn, bind, Except.bind, pure, Except.pure, String.isEmpty_iff]

private theorem x5_ids : ((Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList.map (·.1)).Nodup := by
  simp only [Gen.ellipsoid.PJ_ELLPS, List.map_cons, List.map_nil]
  decide

private theorem x5_rows : ∀ r ∈ (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList,
    r.1 ≠ "" ∧ 0 < r.2.2.1 ∧ 100 ≤ r.2.2.2.1 := by
  simp only [Gen.ellipsoid.PJ_ELLPS, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  norm_num

private theorem x5_find {β : Type} (l : List (String × β)) (n : (l.map (·.1)).Nodup) (r : String × β) (h : r ∈ l) :
    l.find? (fun x => decide (x.1 = r.1)) = some r := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : x.1 ≠ r.1 := fun e => n.1 (e ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih n.2 h

private theorem x5_named (m : Option (PrimeMeridian ℝ)) (id name : String) (a second : ℝ) (flag : Bool)
    (h : (id, name, a, second, flag) ∈ (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList) :
    ∃ frame, named_ellipsoid_datum id m = .ok frame ∧
      X5Built frame a (if flag then a * (1 - 1 / second) else second) m := by
  have s0 : second ≠ 0 := by have := (x5_rows _ h).2.2; simp only at this; linarith
  have key := x5_find _ x5_ids _ h
  by_cases w : id = "WGS84"
  · subst w
    have : (("WGS84", "WGS 84", 6378137.0, 298.257223563, true) : String × String × ℝ × ℝ × Bool) ∈
        (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList := by simp [Gen.ellipsoid.PJ_ELLPS]
    have k2 := x5_find _ x5_ids _ this
    simp only at key k2
    rw [k2] at key
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at key
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · norm_num [X5Major, GeodeticReferenceFrame.create, Ellipsoid.wgs84, Ellipsoid.flattened, Ellipsoid.semi_major_axis,
        Measure.si_value, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific]
    · norm_num [X5Minor, GeodeticReferenceFrame.create, Ellipsoid.wgs84, Ellipsoid.flattened,
        Ellipsoid.computed_semi_minor_axis, Ellipsoid.inverse_flattening', Id.run, pure,
        Measure.si_value, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, num_eq]
    · exact ⟨by rintro pm rfl; rfl, by rintro rfl; simp [GeodeticReferenceFrame.create, meridian_or_greenwich, PrimeMeridian.greenwich, Measure.si_value, x5_z0]⟩
  by_cases w' : id = "GRS80"
  · subst w'
    have : (("GRS80", "GRS 1980(IUGG, 1980)", 6378137.0, 298.257222101, true) : String × String × ℝ × ℝ × Bool) ∈
        (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList := by simp [Gen.ellipsoid.PJ_ELLPS]
    have k2 := x5_find _ x5_ids _ this
    simp only at key k2
    rw [k2] at key
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at key
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · norm_num [X5Major, GeodeticReferenceFrame.create, Ellipsoid.grs80, Ellipsoid.flattened, Ellipsoid.semi_major_axis,
        Measure.si_value, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific]
    · norm_num [X5Minor, GeodeticReferenceFrame.create, Ellipsoid.grs80, Ellipsoid.flattened,
        Ellipsoid.computed_semi_minor_axis, Ellipsoid.inverse_flattening', Id.run, pure,
        Measure.si_value, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, num_eq]
    · exact ⟨by rintro pm rfl; rfl, by rintro rfl; simp [GeodeticReferenceFrame.create, meridian_or_greenwich, PrimeMeridian.greenwich, Measure.si_value, x5_z0]⟩
  have hf : (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).find? (fun x => decide (x.1 = id)) = some (id, name, a, second, flag) := by
    rw [← Array.find?_toList]; exact key
  have : named_ellipsoid_datum id m = .ok (GeodeticReferenceFrame.create ("Unknown based on " ++ name ++ " ellipsoid")
      (if flag = true then Ellipsoid.create_flattened_sphere name a second else Ellipsoid.create_two_axis name a second)
      (meridian_or_greenwich m)) := by
    unfold named_ellipsoid_datum
    simp only [w, w']
    have hf' : (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).find? (fun ((id', _, _, _, _) : (String × String × ℝ × ℝ × Bool)) => decide (id' = id)) = some (id, name, a, second, flag) := hf
    rw [hf']
    rfl
  refine ⟨_, this, ?_, ?_, ?_⟩
  · cases flag <;> simp [X5Major, GeodeticReferenceFrame.create,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create_two_axis, Ellipsoid.create, Ellipsoid.semi_major_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, x5_o1]
  · cases flag <;> simp [X5Minor, s0, GeodeticReferenceFrame.create, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create_two_axis, Ellipsoid.create, Ellipsoid.computed_semi_minor_axis,
      Ellipsoid.inverse_flattening', Measure.si_value, num_eq,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, x5_o1, x5_z0]
  · exact ⟨by rintro pm rfl; rfl, by rintro rfl; simp [GeodeticReferenceFrame.create, meridian_or_greenwich, PrimeMeridian.greenwich, Measure.si_value, x5_z0]⟩
private def X5Near (x y : ℝ) : Prop := |x - y| < 1e-10 * |y|

private def X5RowMatches (id : String) (major : ℝ) (inverse minor : Option ℝ) : Prop :=
  ∃ name a second isInverse, (id, name, a, second, isInverse) ∈ (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList ∧
    ¬ (1e-10 * |a| ≤ |major - a|) ∧
    ((isInverse = true ∧ ∃ rf, (inverse = some rf ∨ ∃ b, minor = some b ∧ b ≠ major ∧ rf = major / (major - b)) ∧
        X5Near rf second) ∨
      (isInverse = false ∧ ∃ b, (minor = some b ∨ ∃ rf, inverse = some rf ∧ b = major * (1 - 1 / rf)) ∧
        X5Near b second))

private theorem x5_well_known (major : ℝ) (inverse minor : Option ℝ) (id : String)
    (h : well_known_ellps major inverse minor = some id) : X5RowMatches id major inverse minor := by
  unfold well_known_ellps at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨i, name, a, second, flag⟩, hf, rfl⟩ := h
  unfold well_known_ellps_entry at hf
  dsimp only [] at hf
  have hm := Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf)
  have hp := Array.find?_some hf
  dsimp only [Id.run] at hp
  refine ⟨name, a, second, flag, hm, ?_⟩
  split at hp
  · cases hp
  rename_i hmaj
  refine ⟨by norm_num [num_ofScientific] at hmaj ⊢; exact hmaj, ?_⟩
  have inv : ∀ v, inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ))) = some v → inverse = some v := by
    intro v hv
    exact (Option.filter_eq_some_iff.1 hv).1
  cases flag
  · right
    refine ⟨rfl, ?_⟩
    change Option.getD _ false = true at hp
    rcases hmin : minor.or (Option.map (fun value => major * ((1.0 : ℝ) - ((1.0 : ℝ) / value)))
        (inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ))))) with _ | b
    · rw [hmin] at hp
      cases hp
    · simp only [hmin, Option.map_some, Option.getD_some, decide_eq_true_eq] at hp
      refine ⟨b, ?_, by unfold X5Near; norm_num [num_ofScientific] at hp ⊢; exact hp⟩
      rcases hm' : minor with _ | b'
      · right
        rw [hm', Option.none_or, Option.map_eq_some_iff] at hmin
        obtain ⟨rf, hrf, rfl⟩ := hmin
        exact ⟨rf, inv rf hrf, by norm_num [num_ofScientific]⟩
      · left
        rw [hm', Option.some_or] at hmin
        exact hmin
  · left
    refine ⟨rfl, ?_⟩
    change Option.getD _ false = true at hp
    rcases hinv : (inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ)))).or
        (Option.map (fun b => major / (major - b))
          ((minor.or (Option.map (fun value => major * ((1.0 : ℝ) - ((1.0 : ℝ) / value)))
            (inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ)))))).filter
              (fun b => decide (¬ Num.eq b major)))) with _ | rf
    · rw [hinv] at hp
      cases hp
    · simp only [hinv, Option.map_some, Option.getD_some, decide_eq_true_eq] at hp
      refine ⟨rf, ?_, by unfold X5Near; norm_num [num_ofScientific] at hp ⊢; exact hp⟩
      rcases hf' : inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ))) with _ | v
      · right
        rw [hf', Option.none_or, Option.map_eq_some_iff] at hinv
        obtain ⟨b, hb, rfl⟩ := hinv
        rw [Option.filter_eq_some_iff] at hb
        obtain ⟨hb1, hb2⟩ := hb
        simp only [hf', Option.map_none, Option.or_none] at hb1
        exact ⟨b, hb1, by simpa using hb2, rfl⟩
      · left
        simp only [hf', Option.some_or, Option.some.injEq] at hinv
        rw [← hinv]
        exact inv v hf'

private theorem x5_written (e : Ellipsoid ℝ) :
    let a := e.semi_major_axis.si_value
    let flattening := if e.inverse_flattening' = 0 then none else some e.inverse_flattening'
    let minor := e.semi_minor_axis.map (Measure.si_value (α := ℝ))
    let n := Gen.iso19111.pipeline.proj_number (α := ℝ)
    (∃ id, ellipsoid_params e = #[("ellps", id)] ∧ X5RowMatches id a flattening minor) ∨
    (ellipsoid_params e = #[("R", n a)] ∧ (e.is_sphere = true ∨ minor = none ∧
      (e.inverse_flattening' = 0 ∨ e.declared_inverse_flattening = none))) ∨
    (e.inverse_flattening' ≠ 0 ∧ e.is_sphere = false ∧
      ellipsoid_params e = #[("a", n a), ("rf", n e.inverse_flattening')]) ∨
    (∃ b, minor = some b ∧ e.is_sphere = false ∧ ellipsoid_params e = #[("a", n a), ("b", n b)]) := by
  intro a flattening minor n
  have hfl : (if (decide (¬ Num.eq e.inverse_flattening' (0.0 : ℝ))) = true then some e.inverse_flattening' else none)
      = flattening := by
    simp only [flattening]
    by_cases h : e.inverse_flattening' = 0
    · rw [ite_eq_left h, ite_eq_right]
      norm_num [h, num_ofScientific]
    · rw [ite_eq_right h, ite_eq_left]
      norm_num [h, num_ofScientific]
  unfold ellipsoid_params
  simp only [hfl]
  change (∃ id, (Id.run _) = #[("ellps", id)] ∧ _) ∨ _
  rcases hw : well_known_ellps a flattening minor with _ | id
  swap
  · left
    refine ⟨id, ?_, x5_well_known _ _ _ _ hw⟩
    simp only [a, minor] at hw
    simp only [hw, Id.run]
    rfl
  right
  simp only [a, minor] at hw
  simp only [hw, Id.run, pure_bind]
  rcases hs : e.is_sphere
  swap
  · left
    exact ⟨rfl, Or.inl rfl⟩
  simp only [Bool.false_eq_true, ite_false]
  rcases hf : flattening with _ | inv
  · rcases hm : minor with _ | b
    · left
      have hz : e.inverse_flattening' = 0 := by
        by_contra hc
        simp only [flattening, ite_eq_right hc] at hf
        cases hf
      simp only [minor] at hm
      simp only [hm]
      exact ⟨rfl, Or.inr ⟨trivial, Or.inl hz⟩⟩
    · right; right
      refine ⟨b, rfl, trivial, ?_⟩
      simp only [minor] at hm
      simp only [hm]
      rfl
  · have hinv : e.inverse_flattening' ≠ 0 ∧ inv = e.inverse_flattening' := by
      simp only [flattening] at hf
      split at hf
      · cases hf
      · rename_i h
        exact ⟨h, (Option.some.inj hf).symm⟩
    rcases hd : e.declared_inverse_flattening with _ | d
    · rcases hm : minor with _ | b
      · left
        simp only [minor] at hm
        simp only [hm]
        exact ⟨rfl, Or.inr ⟨trivial, Or.inr trivial⟩⟩
      · right; right
        refine ⟨b, rfl, trivial, ?_⟩
        simp only [minor] at hm
        simp only [hm]
        rfl
    · right; left
      refine ⟨hinv.1, trivial, ?_⟩
      rw [hinv.2]
      rfl


private theorem x5_minor_nonneg (e : Ellipsoid ℝ) (hone : e.inverse_flattening = none ∨ e.semi_minor = none) :
    (∀ b, e.semi_minor_axis.map (Measure.si_value (α := ℝ)) = some b → X5Minor e = b) ∧
    (e.inverse_flattening' ≠ 0 → X5Major e ≠ 0 → X5Minor e = X5Major e * (1 - 1 / e.inverse_flattening')) ∧
    (e.semi_minor = none → e.inverse_flattening' = 0 → X5Minor e = X5Major e) := by
  unfold X5Minor X5Major Ellipsoid.computed_semi_minor_axis Ellipsoid.semi_minor_axis Ellipsoid.semi_major_axis
  rcases hs : e.semi_minor with _ | b
  · refine ⟨by simp, fun h _ => ?_, fun _ h => ?_⟩
    · simp [Id.run, pure, h, num_eq, num_ofScientific, x5_z0, x5_o1, Measure.si_value]
      ring
    · simp [Id.run, pure, h, num_eq, num_ofScientific, x5_z0, x5_o1, Measure.si_value]
  · have hi : e.inverse_flattening = none := by
      rcases hone with h | h
      · exact h
      · rw [hs] at h; cases h
    refine ⟨by simp [Id.run, pure], fun h ha => ?_, by simp⟩
    have hv : e.inverse_flattening' = if e.semi_major.si_value = b.si_value then 0 else
        e.semi_major.si_value / (e.semi_major.si_value - b.si_value) := by
      unfold Ellipsoid.inverse_flattening'
      simp [hi, hs, Id.run, pure, num_eq, num_ofScientific, x5_z0]
    rw [hv] at h ⊢
    by_cases hc : e.semi_major.si_value = b.si_value
    · simp [hc] at h
    · have : e.semi_major.si_value - b.si_value ≠ 0 := sub_ne_zero.2 hc
      simp only [Id.run, pure, ite_eq_right hc]
      field_simp
      ring

private theorem x5_sphere_minor (e : Ellipsoid ℝ) (hone : e.inverse_flattening = none ∨ e.semi_minor = none)
    (pa : 0 < X5Major e)
    (h : e.is_sphere = true ∨ e.semi_minor_axis.map (Measure.si_value (α := ℝ)) = none ∧
      (e.inverse_flattening' = 0 ∨ e.declared_inverse_flattening = none)) :
    |X5Minor e - X5Major e| ≤ 1e-10 * X5Major e := by
  obtain ⟨m1, m2, m3⟩ := x5_minor_nonneg e hone
  have same : e.semi_minor = none → e.inverse_flattening' = 0 → |X5Minor e - X5Major e| ≤ 1e-10 * X5Major e := by
    intro a b
    rw [m3 a b, sub_self, abs_zero]
    positivity
  rcases hs : e.semi_minor with _ | b
  · refine same hs ?_
    rcases h with h | ⟨-, h | h⟩
    · unfold Ellipsoid.is_sphere at h
      unfold Ellipsoid.inverse_flattening'
      rcases hi : e.inverse_flattening with _ | rf
      · simp [hs, Id.run, pure, num_ofScientific, x5_z0]
      · simp [hs, hi, Id.run, pure, num_ofScientific, num_eq, x5_z0] at h ⊢
        exact h
    · exact h
    · unfold Ellipsoid.declared_inverse_flattening at h
      unfold Ellipsoid.inverse_flattening'
      simp [hs, h, Id.run, pure, num_ofScientific, x5_z0]
  · have mb : e.semi_minor_axis.map (Measure.si_value (α := ℝ)) = some b.si_value := by
      simp [Ellipsoid.semi_minor_axis, hs]
    rw [m1 _ mb]
    rcases h with h | ⟨h, -⟩
    · unfold Ellipsoid.is_sphere at h
      simp only [hs, Id.run, pure, decide_eq_true_eq] at h
      change |b.si_value - X5Major e| ≤ _ * |X5Major e| at h
      rw [abs_of_pos pa] at h
      norm_num at h ⊢
      exact h
    · rw [mb] at h; cases h

private theorem x5_token_one (k v key : String) : token (α := ℝ) #[(k, v)] key = if k = key then v else "" := by
  unfold token
  by_cases h : k = key <;> simp [h]

private theorem x5_token_two (k v k' v' key : String) :
    token (α := ℝ) #[(k, v), (k', v')] key = if k = key then v else if k' = key then v' else "" := by
  unfold token
  by_cases h : k = key
  · simp [h]
  · by_cases h' : k' = key <;> simp [h, h', List.find?]

/-- What `+ellps`, `+R` or `+a` with `+rf` or `+b` say of an ellipsoid is read back as this ellipsoid. -/
theorem x5_ellipsoid_reads_back (e : Ellipsoid ℝ) (m : Option (PrimeMeridian ℝ)) (t : Array (String × String)) (ε : ℝ)
    (hone : e.inverse_flattening = none ∨ e.semi_minor = none) (hb : 0 < X5Minor e) (hab : X5Minor e ≤ X5Major e)
    (ht : ∀ k ∈ X5ShapeKeys, token (α := ℝ) t k = token (α := ℝ) (ellipsoid_params e) k)
    (hm : prime_meridian_from_proj t = .ok m) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000)
    (hn : (∀ id, ellipsoid_params e ≠ #[("ellps", id)]) →
      X5Reads ε (X5Major e) ∧ X5Reads ε (X5Minor e) ∧ X5Reads ε e.inverse_flattening') :
    ∃ frame, datum_from_proj t = .ok frame ∧ X5Meridian frame m ∧
      |X5Major frame.ellipsoid - X5Major e| ≤ (ε + 2e-10) * X5Major e ∧
      |X5Minor frame.ellipsoid - X5Minor e| ≤ (3 * ε + 3e-10) * X5Major e := by
  have pa : 0 < X5Major e := lt_of_lt_of_le hb hab
  obtain ⟨m1, m2, m3⟩ := x5_minor_nonneg e hone
  have keys : ∀ k ∈ X5ShapeKeys, token (α := ℝ) t k = token (α := ℝ) (ellipsoid_params e) k := ht
  simp only [X5ShapeKeys, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at keys
  obtain ⟨kR, kd, kl, ka, kb, kr, kf, ke, ks⟩ := keys
  have rfgt : e.inverse_flattening' ≠ 0 → 1 < e.inverse_flattening' := by
    intro h
    have q := m2 h pa.ne'
    rw [q] at hb hab
    have q1 : 0 < 1 - 1 / e.inverse_flattening' := (mul_pos_iff_of_pos_left pa).1 hb
    have q2 : 1 - 1 / e.inverse_flattening' ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have q3 : 0 ≤ 1 / e.inverse_flattening' := by linarith
    have q4 : 0 < e.inverse_flattening' := lt_of_le_of_ne (one_div_nonneg.1 q3) (Ne.symm h)
    rw [sub_pos, div_lt_one q4] at q1
    exact q1
  have W := x5_written e
  simp only at W
  rcases W with ⟨id, w, hrow⟩ | ⟨w, sph⟩ | ⟨hr, -, w⟩ | ⟨b, hb', hs, w⟩
  · obtain ⟨name, a, second, flag, hmem, near, shape⟩ := hrow
    obtain ⟨hid, ap, sp⟩ := x5_rows _ hmem
    simp only at hid ap sp
    push Not at near
    rw [abs_of_pos ap] at near
    simp only [w, x5_token_one] at kR kd kl ka kb kr kf ke ks
    norm_num at kR kd kl ka kb kr kf ke ks
    obtain ⟨frame, hf, b1, b2, b3⟩ := x5_named m id name a second flag hmem
    refine ⟨frame, by rw [x5_read_ellps t m id hm kR kd kl hid ka kb kr kf ke ks]; exact hf, b3, ?_, ?_⟩
    · rw [b1]
      change |X5Major e - a| < _ at near
      rw [abs_lt] at near
      rw [abs_le]
      constructor <;> nlinarith
    · rw [b2]
      change |X5Major e - a| < _ at near
      have near' := abs_lt.1 near
      rcases shape with ⟨rfl, rf, hrf, n⟩ | ⟨rfl, b, hb', n⟩
      · have eb : X5Minor e = X5Major e * (1 - 1 / rf) := by
          rcases hrf with h | ⟨b, h, hne, rfl⟩
          · split at h
            · cases h
            · rename_i hz
              cases h
              exact m2 hz pa.ne'
          · change b ≠ X5Major e at hne
            change _ = _ * (1 - 1 / (X5Major e / (X5Major e - b)))
            rw [m1 b h]
            have : X5Major e - b ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
            field_simp
            ring
        unfold X5Near at n
        rw [abs_of_pos (by linarith : (0 : ℝ) < second)] at n
        have n' := abs_lt.1 n
        have rp : 99 < rf := by nlinarith
        have key : |1 / second - 1 / rf| ≤ 1e-10 := by
          have : 1 / second - 1 / rf = (rf - second) / (second * rf) := by
            field_simp
          rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < second * rf), div_le_iff₀ (by positivity)]
          have : second ≤ second * rf := by nlinarith
          nlinarith
        have key' := abs_le.1 key
        rw [eb]
        simp only [ite_true]
        have s1 : 0 < 1 / second := by positivity
        have s2 : 1 / second ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have split : a * (1 - 1 / second) - X5Major e * (1 - 1 / rf) =
            (a - X5Major e) * (1 - 1 / second) - X5Major e * (1 / second - 1 / rf) := by ring
        rw [split]
        have t1 : |(a - X5Major e) * (1 - 1 / second)| ≤ 1e-10 * a := by
          rw [abs_mul]
          have : |a - X5Major e| ≤ 1e-10 * a := by rw [abs_sub_comm]; exact near.le
          have q : |1 - 1 / second| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          calc _ ≤ |a - X5Major e| * 1 := mul_le_mul_of_nonneg_left q (abs_nonneg _)
            _ ≤ _ := by linarith
        have t2 : |X5Major e * (1 / second - 1 / rf)| ≤ X5Major e * 1e-10 := by
          rw [abs_mul, abs_of_pos pa]
          exact mul_le_mul_of_nonneg_left key pa.le
        refine (abs_sub _ _).trans ?_
        nlinarith [mul_nonneg h0 pa.le]
      · have eb : X5Minor e = b := by
          rcases hb' with h | ⟨rf, h, rfl⟩
          · exact m1 b h
          · split at h
            · cases h
            · rename_i hz
              cases h
              exact m2 hz pa.ne'
        unfold X5Near at n
        rw [abs_of_pos (by linarith : (0 : ℝ) < second)] at n
        have n' := abs_lt.1 n
        rw [eb] at hab ⊢
        simp only [Bool.false_eq_true, ite_false]
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg h0 pa.le]
  · obtain ⟨⟨y, hy, ey⟩, -, -⟩ := hn (by rw [w]; simp)
    rw [abs_of_pos pa] at ey
    simp only [w, x5_token_one] at kR
    norm_num at kR
    obtain ⟨b1, b2, b3⟩ := x5_sphere_built y m
    refine ⟨_, x5_read_R t m _ y hm kR hy, b3, ?_, ?_⟩
    · rw [b1]; nlinarith
    · rw [b2]
      have round := x5_sphere_minor e hone pa sph
      have ey' := abs_le.1 ey
      have r' := abs_le.1 round
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg h0 pa.le]
  · obtain ⟨⟨y, hy, ey⟩, -, ⟨z, hz, ez⟩⟩ := hn (by rw [w]; simp)
    have g := rfgt hr
    rw [abs_of_pos pa] at ey
    rw [abs_of_pos (show (0 : ℝ) < e.inverse_flattening' by linarith)] at ez
    have ey' := abs_le.1 ey
    have ez' := abs_le.1 ez
    simp only [w, x5_token_two] at kR kd kl ka kb kr
    norm_num at kR kd kl ka kb kr
    have yp : 0 < y := by nlinarith
    have zp : 998 / 1000 < z := by nlinarith
    obtain ⟨b1, b2, b3⟩ := x5_flat_built y z m (by linarith)
    refine ⟨_, x5_read_arf t m _ _ y z hm kR kd kl ka kb kr hy hz yp, b3, ?_, ?_⟩
    · rw [b1]; nlinarith
    · rw [b2, m2 hr pa.ne']
      set r := e.inverse_flattening' with hrdef
      have key : |1 / z - 1 / r| ≤ 1.01 * ε := by
        have : 1 / z - 1 / r = (r - z) / (z * r) := by
          have : z ≠ 0 := by linarith
          field_simp
        rw [this, abs_div, abs_of_pos (by nlinarith : (0 : ℝ) < z * r), div_le_iff₀ (by nlinarith), abs_sub_comm]
        have : ε * r ≤ 1.01 * ε * (z * r) := by
          have : 1 ≤ 1.01 * z := by linarith
          have := mul_le_mul_of_nonneg_left this (mul_nonneg h0 (by linarith : (0 : ℝ) ≤ r))
          linarith
        linarith
      have s1 : 0 < 1 / z := by positivity
      have s2 : 1 / z ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have sp : y * (1 - 1 / z) - X5Major e * (1 - 1 / r) =
          (y - X5Major e) * (1 - 1 / z) - X5Major e * (1 / z - 1 / r) := by ring
      rw [sp]
      have t1 : |(y - X5Major e) * (1 - 1 / z)| ≤ ε * X5Major e := by
        rw [abs_mul]
        have q : |1 - 1 / z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        calc _ ≤ |y - X5Major e| * 1 := mul_le_mul_of_nonneg_left q (abs_nonneg _)
          _ ≤ _ := by linarith
      have t2 : |X5Major e * (1 / z - 1 / r)| ≤ X5Major e * (1.01 * ε) := by
        rw [abs_mul, abs_of_pos pa]
        exact mul_le_mul_of_nonneg_left key pa.le
      refine (abs_sub _ _).trans ?_
      nlinarith [mul_nonneg h0 pa.le]
  · obtain ⟨⟨y, hy, ey⟩, ⟨z, hz, ez⟩, -⟩ := hn (by rw [w]; simp)
    rw [abs_of_pos pa] at ey
    rw [abs_of_pos hb] at ez
    have ey' := abs_le.1 ey
    simp only [w, x5_token_two] at kR kd kl ka kb
    norm_num at kR kd kl ka kb
    have yp : 0 < y := by nlinarith
    obtain ⟨b1, b2, b3⟩ := x5_two_axis_built y z m
    rw [← m1 b hb'] at kb
    refine ⟨_, x5_read_ab t m _ _ y z hm kR kd kl ka kb hy hz yp, b3, ?_, ?_⟩
    · rw [b1]; nlinarith
    · rw [b2]; nlinarith

/-! ## The prime meridian -/

/-- The text of `x`, a number of degrees, reads back as an angle within `ε`, relative. -/
def X5Angle (ε x : ℝ) : Prop :=
  ∃ y, angular_value (Gen.iso19111.pipeline.proj_number (α := ℝ) x) = some y ∧ |y - x| ≤ ε * |x|

private theorem x5_no_angle (name : String) (h : ¬ (Gen.dms.dmstor_with_end (α := ℝ) (Rs.bytes name)).2 = Rs.slen name) :
    angular_value (α := ℝ) name = none := by
  unfold angular_value
  rcases hd : Gen.dms.dmstor_with_end (α := ℝ) (Rs.bytes name) with ⟨r, n⟩
  rw [hd] at h
  simp only at h
  simp [h]

/-- No name of a prime meridian that PROJ knows is taken for an angle. -/
theorem x5_meridian_names_are_no_angles : ∀ r ∈ (PRIME_MERIDIANS (α := ℝ)).toList,
    r.1 ≠ "" ∧ angular_value (α := ℝ) r.1 = none := by
  simp only [PRIME_MERIDIANS, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, x5_no_angle _ (by decide +kernel)⟩

private theorem x5_pm_ids : ((PRIME_MERIDIANS (α := ℝ)).toList.map (·.1)).Nodup := by
  simp only [PRIME_MERIDIANS, List.map_cons, List.map_nil]
  decide

private theorem x5_degree (x : ℝ) : (UnitOfMeasure.degree (α := ℝ)).factor = Real.pi / 180 ∧
    x / (UnitOfMeasure.conversion_to_si (α := ℝ) (UnitOfMeasure.degree (α := ℝ))) = x * (180 / Real.pi) := by
  constructor
  · show Real.pi / (180.0 : ℝ) = _
    norm_num
  · show x / (Real.pi / (180.0 : ℝ)) = _
    norm_num
    ring

private theorem x5_empty_angle : angular_value (α := ℝ) "" = some 0 := by
  have b : Rs.bytes "" = #[] := by decide +kernel
  have l : Rs.slen "" = 0 := by decide +kernel
  have v : Gen.dms.dmstor_with_end (α := ℝ) #[] = (0, 0) := by
    unfold Gen.dms.dmstor_with_end
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Rs.loopFuel]
    rw [show (1000000 - 0 + 1 - 1) / 1 = 999999 + 1 from rfl, List.range'_succ]
    simp [Rs.getO]
    norm_num [num_ofScientific]
  unfold angular_value
  rw [b, l, v]
  simp [Rs.toDegrees, num_isFinite]

/-- A prime meridian written as `+pm=` is read back within `2e-10` radian and the error of the text. -/
theorem x5_meridian_reads_back (pm : PrimeMeridian ℝ) (t : Array (String × String)) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000)
    (ht : token (α := ℝ) t "pm" = ((prime_meridian_params pm).map (·.2)).getD "")
    (hn : well_known_pm_name (α := ℝ) pm.longitude.si_value = none →
      X5Angle ε (pm.longitude.si_value * (180 / Real.pi))) :
    ∃ m, prime_meridian_from_proj t = .ok m ∧
      (∀ q, m = some q → |q.longitude.si_value - pm.longitude.si_value| ≤ ε * |pm.longitude.si_value| + 2e-10) ∧
      (m = none → pm.longitude.si_value = 0) := by
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  set r := pm.longitude.si_value with hr
  have hp : prime_meridian_params pm = prime_meridian_radians_params r := rfl
  rw [hp] at ht
  by_cases hz : r = 0
  · have : prime_meridian_radians_params r = none := by
      unfold prime_meridian_radians_params
      rw [ite_eq_left (show Num.eq r (0.0 : ℝ) by norm_num [hz, num_ofScientific])]
      rfl
    rw [this] at ht
    refine ⟨none, ?_, by simp, fun _ => hz⟩
    unfold prime_meridian_from_proj
    simp [ht, pure, Except.pure]
  have hz' : ¬ Num.eq r (0.0 : ℝ) := by norm_num [hz, num_ofScientific]
  rcases hw : well_known_pm_name (α := ℝ) r with _ | name
  · have e : prime_meridian_radians_params r = some ("pm", Gen.iso19111.pipeline.proj_number (r * (180 / Real.pi))) := by
      unfold prime_meridian_radians_params
      rw [ite_eq_right hz']
      simp only [hw, Id.run, pure_bind, (x5_degree r).2]
      rfl
    obtain ⟨y, hy, ey⟩ := hn hw
    rw [e] at ht
    simp only [Option.map_some, Option.getD_some] at ht
    have ne : Gen.iso19111.pipeline.proj_number (r * (180 / Real.pi)) ≠ "" := by
      intro h
      rw [h] at hy
      rw [x5_empty_angle] at hy
      cases hy
      have pos : 0 < |r * (180 / Real.pi)| := abs_pos.2 (mul_ne_zero hz (by positivity))
      rw [zero_sub, abs_neg] at ey
      nlinarith
    refine ⟨some (prime_meridian_named "unknown" y), ?_, ?_, by simp⟩
    · unfold prime_meridian_from_proj
      simp [ht, ne, hy, pure, Except.pure, String.isEmpty_iff]
    · rintro q hq
      cases hq
      have : (prime_meridian_named "unknown" y).longitude.si_value = y * (Real.pi / 180) := by
        show y * (UnitOfMeasure.degree (α := ℝ)).factor = _
        rw [(x5_degree 0).1]
      rw [this]
      have k : y * (Real.pi / 180) - r = (y - r * (180 / Real.pi)) * (Real.pi / 180) := by
        field_simp
      have k2 : |r * (180 / Real.pi)| * (Real.pi / 180) = |r| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 180 / Real.pi)]
        field_simp
      rw [k, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 180)]
      have := mul_le_mul_of_nonneg_right ey (by positivity : (0 : ℝ) ≤ Real.pi / 180)
      rw [mul_assoc, k2] at this
      linarith
  · unfold well_known_pm_name at hw
    rw [Option.map_eq_some_iff] at hw
    obtain ⟨⟨n, d⟩, hf, rfl⟩ := hw
    have hm := Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf)
    have near : |r - d * (Real.pi / 180)| < 1e-10 := by
      have := Array.find?_some hf
      norm_num [Rs.toRadians, num_ofScientific] at this ⊢
      exact this
    obtain ⟨ne, na⟩ := x5_meridian_names_are_no_angles _ hm
    simp only at ne na
    have e : prime_meridian_radians_params r = some ("pm", n) := by
      unfold prime_meridian_radians_params
      rw [ite_eq_right hz']
      have : well_known_pm_name (α := ℝ) r = some n := by
        unfold well_known_pm_name
        rw [hf]; rfl
      simp only [this]
      rfl
    rw [e] at ht
    simp only [Option.map_some, Option.getD_some] at ht
    by_cases hp : n = "paris"
    · subst hp
      refine ⟨some PrimeMeridian.paris, ?_, ?_, by simp⟩
      · unfold prime_meridian_from_proj
        simp [ht, na, pure, Except.pure, bind, Except.bind]
      · rintro q hq
        cases hq
        have hd : d = 2 + 20 / 60 + 14.025 / 3600 := by
          have : (("paris", ((2.0 : ℝ) + ((20.0 : ℝ) / (60.0 : ℝ))) + ((14.025 : ℝ) / (3600.0 : ℝ))) : String × ℝ)
              ∈ (PRIME_MERIDIANS (α := ℝ)).toList := by simp [PRIME_MERIDIANS]
          have a := x5_find _ x5_pm_ids _ hm
          have b := x5_find _ x5_pm_ids _ this
          simp only at a b
          rw [a] at b
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at b
          rw [b]; norm_num
        have v : (PrimeMeridian.paris (α := ℝ)).longitude.si_value = 2.5969213 * (Real.pi / 200) := by
          show (2.5969213 : ℝ) * (Real.pi / (200.0 : ℝ)) = _
          norm_num
        rw [v]
        subst hd
        rw [abs_lt] at near
        have : 0 ≤ ε * |r| := by positivity
        rw [abs_le]
        norm_num at near ⊢
        constructor <;> linarith
    · have hf' : (PRIME_MERIDIANS (α := ℝ)).find? (fun ((id', _) : (String × ℝ)) => decide (id' = n)) = some (n, d) := by
        rw [← Array.find?_toList]
        exact x5_find _ x5_pm_ids _ hm
      have : ∃ name', prime_meridian_from_proj t = .ok (some (prime_meridian_named name' d)) := by
        unfold prime_meridian_from_proj
        have ne' : n.isEmpty = false := by simpa [String.isEmpty_iff] using ne
        simp only [ht, ne', na, hp, hf', Bool.false_eq_true, ite_false, Rs.okOr, pure_bind, bind, Except.bind, pure,
          Except.pure]
        split <;> exact ⟨_, rfl⟩
      obtain ⟨name', this⟩ := this
      refine ⟨_, this, ?_, by simp⟩
      rintro q hq
      cases hq
      have : (prime_meridian_named name' d).longitude.si_value = d * (Real.pi / 180) := by
        show d * (UnitOfMeasure.degree (α := ℝ)).factor = _
        rw [(x5_degree 0).1]
      rw [this, abs_sub_comm]
      have : 0 ≤ ε * |r| := by positivity
      linarith

/-! ## A geographic CRS -/

/-- A key and its value as a word of a PROJ string. -/
def X5Word (p : String × String) : String := if p.2 = "" then "+" ++ p.1 else "+" ++ p.1 ++ "=" ++ p.2

private theorem x5_reads_nonempty (ε x : ℝ) (h : X5Reads ε x) :
    Gen.iso19111.pipeline.proj_number (α := ℝ) x ≠ "" := by
  obtain ⟨y, hy, -⟩ := h
  exact x5_empty y _ hy

private theorem x5_params_form (e : Ellipsoid ℝ) (ε : ℝ)
    (hone : e.inverse_flattening = none ∨ e.semi_minor = none)
    (hn : (∀ id, ellipsoid_params e ≠ #[("ellps", id)]) →
      X5Reads ε (X5Major e) ∧ X5Reads ε (X5Minor e) ∧ X5Reads ε e.inverse_flattening') :
    (∃ v, v ≠ "" ∧ ellipsoid_params e = #[("ellps", v)]) ∨ (∃ v, v ≠ "" ∧ ellipsoid_params e = #[("R", v)]) ∨
    (∃ u v, u ≠ "" ∧ v ≠ "" ∧ ellipsoid_params e = #[("a", u), ("rf", v)]) ∨
    (∃ u v, u ≠ "" ∧ v ≠ "" ∧ ellipsoid_params e = #[("a", u), ("b", v)]) := by
  have W := x5_written e
  simp only at W
  rcases W with ⟨id, w, name, a, second, flag, hmem, -⟩ | ⟨w, -⟩ | ⟨-, -, w⟩ | ⟨b, hb, -, w⟩
  · exact Or.inl ⟨id, (x5_rows _ hmem).1, w⟩
  · obtain ⟨n1, -, -⟩ := hn (by rw [w]; simp)
    exact Or.inr (Or.inl ⟨_, x5_reads_nonempty _ _ n1, w⟩)
  · obtain ⟨n1, -, n3⟩ := hn (by rw [w]; simp)
    exact Or.inr (Or.inr (Or.inl ⟨_, _, x5_reads_nonempty _ _ n1, x5_reads_nonempty _ _ n3, w⟩))
  · obtain ⟨n1, n2, -⟩ := hn (by rw [w]; simp)
    rw [(x5_minor_nonneg e hone).1 b hb] at n2
    exact Or.inr (Or.inr (Or.inr ⟨_, _, x5_reads_nonempty _ _ n1, x5_reads_nonempty _ _ n2, w⟩))

private theorem x5_pm_form (pm : PrimeMeridian ℝ) (ε : ℝ) (h1 : ε ≤ 1 / 1000)
    (hn : well_known_pm_name (α := ℝ) pm.longitude.si_value = none →
      X5Angle ε (pm.longitude.si_value * (180 / Real.pi))) :
    prime_meridian_params pm = none ∨ ∃ v, v ≠ "" ∧ prime_meridian_params pm = some ("pm", v) := by
  have pi3 := Real.pi_pos
  set r := pm.longitude.si_value with hr
  have hp : prime_meridian_params pm = prime_meridian_radians_params r := rfl
  rw [hp]
  by_cases hz : r = 0
  · left
    unfold prime_meridian_radians_params
    rw [ite_eq_left (show Num.eq r (0.0 : ℝ) by norm_num [hz, num_ofScientific])]
    rfl
  right
  have hz' : ¬ Num.eq r (0.0 : ℝ) := by norm_num [hz, num_ofScientific]
  rcases hw : well_known_pm_name (α := ℝ) r with _ | name
  · obtain ⟨y, hy, ey⟩ := hn hw
    refine ⟨Gen.iso19111.pipeline.proj_number (r * (180 / Real.pi)), ?_, ?_⟩
    · intro h
      rw [h, x5_empty_angle] at hy
      cases hy
      have pos : 0 < |r * (180 / Real.pi)| := abs_pos.2 (mul_ne_zero hz (by positivity))
      rw [zero_sub, abs_neg] at ey
      nlinarith
    · unfold prime_meridian_radians_params
      rw [ite_eq_right hz']
      simp only [hw, Id.run, pure_bind, (x5_degree r).2]
      rfl
  · refine ⟨name, ?_, ?_⟩
    · unfold well_known_pm_name at hw
      rw [Option.map_eq_some_iff] at hw
      obtain ⟨⟨n, d⟩, hf, rfl⟩ := hw
      exact (x5_meridian_names_are_no_angles _ (Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf))).1
    · unfold prime_meridian_radians_params
      rw [ite_eq_right hz']
      simp only [hw]
      rfl

private def x5_words (e : Array (String × String)) (pm : Option (String × String)) (ov : Bool) :
    Array (String × String) :=
  #[("proj", "longlat")] ++ e ++ pm.toArray ++ (if ov then #[("over", "")] else #[]) ++
    #[("no_defs", ""), ("type", "crs")]

private theorem x5_glue (s : String) :
    "+" ++ ("ellps" ++ ("=" ++ s)) = "+ellps=" ++ s ∧ "+" ++ ("R" ++ ("=" ++ s)) = "+R=" ++ s ∧
    "+" ++ ("a" ++ ("=" ++ s)) = "+a=" ++ s ∧ "+" ++ ("b" ++ ("=" ++ s)) = "+b=" ++ s ∧
    "+" ++ ("rf" ++ ("=" ++ s)) = "+rf=" ++ s ∧ "+" ++ ("pm" ++ ("=" ++ s)) = "+pm=" ++ s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← String.append_assoc] <;> rfl

/-- The PROJ string of a geographic CRS, read back, is a CRS on the same ellipsoid and the same prime meridian,
with longitude then latitude in degrees. -/
theorem x5_geographic_string_reads_back (crs : GeographicCRS ℝ) (f : GeodeticReferenceFrame ℝ) (x : ProjExtras ℝ) (ε : ℝ)
    (hd : crs.datum = some f) (hx : extension_proj crs.identified = none) (hk : datum_token crs = none)
    (hs : x.has_shift = false)
    (hone : f.ellipsoid.inverse_flattening = none ∨ f.ellipsoid.semi_minor = none)
    (hb : 0 < X5Minor f.ellipsoid) (hab : X5Minor f.ellipsoid ≤ X5Major f.ellipsoid) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000)
    (hn : (∀ id, ellipsoid_params f.ellipsoid ≠ #[("ellps", id)]) →
      X5Reads ε (X5Major f.ellipsoid) ∧ X5Reads ε (X5Minor f.ellipsoid) ∧ X5Reads ε f.ellipsoid.inverse_flattening')
    (hm : well_known_pm_name (α := ℝ) f.prime_meridian.longitude.si_value = none →
      X5Angle ε (f.prime_meridian.longitude.si_value * (180 / Real.pi))) :
    ∃ words out g, geographic_proj crs x = Rs.join (words.map X5Word) " " ∧
      geographic_from_proj_string words = .ok (.Geographic out) ∧ out.datum = some g ∧
      out.coordinate_system.axes.map (fun a => (a.direction, a.unit.factor)) =
        #[("east", Real.pi / 180), ("north", Real.pi / 180)] ∧
      |X5Major g.ellipsoid - X5Major f.ellipsoid| ≤ (ε + 2e-10) * X5Major f.ellipsoid ∧
      |X5Minor g.ellipsoid - X5Minor f.ellipsoid| ≤ (3 * ε + 3e-10) * X5Major f.ellipsoid ∧
      |g.prime_meridian.longitude.si_value - f.prime_meridian.longitude.si_value| ≤
        ε * |f.prime_meridian.longitude.si_value| + 2e-10 := by
  have F := x5_params_form f.ellipsoid ε hone hn
  have P := x5_pm_form f.prime_meridian ε h1 hm
  obtain ⟨words, hw⟩ : ∃ words, words = x5_words (ellipsoid_params f.ellipsoid) (prime_meridian_params f.prime_meridian)
    crs.identified.over := ⟨_, rfl⟩
  have free : ∀ k, k ≠ "proj" → k ≠ "pm" → k ≠ "over" → k ≠ "no_defs" → k ≠ "type" →
      token (α := ℝ) words k = token (α := ℝ) (ellipsoid_params f.ellipsoid) k := by
    intro k k1 k2 k3 k4 k5
    rw [hw]
    generalize ellipsoid_params f.ellipsoid = E
    rcases P with p | ⟨q, -, p⟩ <;> cases crs.identified.over <;>
    simp [p, x5_words, token, Array.find?_append, k1.symm, k2.symm, k3.symm, k4.symm, k5.symm]
  have shape : ∀ k ∈ X5ShapeKeys, token (α := ℝ) words k = token (α := ℝ) (ellipsoid_params f.ellipsoid) k := by
    intro k hk
    apply free <;> (rintro rfl; revert hk; decide)
  have others : ∀ k ∈ ["title", "nadgrids", "towgs84", "axis", "geoidgrids", "vunits", "vto_meter", "datum"],
      token (α := ℝ) words k = "" := by
    intro k hk
    rw [free k (by rintro rfl; revert hk; decide) (by rintro rfl; revert hk; decide) (by rintro rfl; revert hk; decide)
      (by rintro rfl; revert hk; decide) (by rintro rfl; revert hk; decide)]
    revert k
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rcases F with ⟨v, -, e⟩ | ⟨v, -, e⟩ | ⟨u, v, -, -, e⟩ | ⟨u, v, -, -, e⟩ <;>
    simp [e, token]
  have pmk : token (α := ℝ) words "pm" = ((prime_meridian_params f.prime_meridian).map (·.2)).getD "" := by
    rw [hw]
    rcases F with ⟨v, -, e⟩ | ⟨v, -, e⟩ | ⟨u, v, -, -, e⟩ | ⟨u, v, -, -, e⟩ <;>
    rcases P with p | ⟨q, -, p⟩ <;> cases crs.identified.over <;>
    simp [e, p, x5_words, token]
  have geoc : (words.any (fun ((key, _) : (String × String)) => decide (key = "geoc"))) = false := by
    rw [hw]
    rcases F with ⟨v, -, e⟩ | ⟨v, -, e⟩ | ⟨u, v, -, -, e⟩ | ⟨u, v, -, -, e⟩ <;>
    rcases P with p | ⟨q, -, p⟩ <;> cases crs.identified.over <;>
    simp [e, p, x5_words]
  obtain ⟨m, rm, m1, m2⟩ := x5_meridian_reads_back f.prime_meridian words ε h0 h1 pmk hm
  obtain ⟨g, rg, g1, g2, g3⟩ := x5_ellipsoid_reads_back f.ellipsoid m words ε hone hb hab shape rm h0 h1 hn
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at others
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := others
  have named : Gen.iso19111.proj_crs.titled_datum g words = g := by
    unfold Gen.iso19111.proj_crs.titled_datum Gen.iso19111.proj_crs.named_datum Gen.iso19111.proj_crs.title
    simp [o1, o2, o3]
  have reading : ∃ out, geographic_from_proj_string words = .ok (.Geographic out) ∧ out.datum = some g ∧
      out.coordinate_system.axes.map (fun a => (a.direction, a.unit.factor)) =
        #[("east", Real.pi / 180), ("north", Real.pi / 180)] := by
    have d : (UnitOfMeasure.degree (α := ℝ)).factor = Real.pi / 180 := (x5_degree 0).1
    refine ⟨GeographicCRS.mk (Identified.named (Gen.iso19111.proj_crs.title_or_unknown (α := ℝ) words)) (some g) none
      (EllipsoidalCS.mk Identified.default' #[Axis.new "Longitude" "lon" "east" UnitOfMeasure.degree,
        Axis.new "Latitude" "lat" "north" UnitOfMeasure.degree]) true, ?_, rfl, ?_⟩
    · unfold geographic_from_proj_string
      simp only [geoc, Bool.false_eq_true, ite_false, rg, bind, Except.bind, named, o4]
      unfold Gen.iso19111.bound_import.ellipsoidal_height_axis Gen.iso19111.bound_import.has_vertical_unit
      simp [o5, o6, o7, geographic_axis, pure, Except.pure]
    · simp [Axis.new, d]
  obtain ⟨out, r1, r2, r3⟩ := reading
  refine ⟨words, out, g, ?_, r1, r2, r3, g2, g3, ?_⟩
  · unfold ProjExtras.has_shift at hs
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
    have e1 : ellipsoid_of crs = some f.ellipsoid := by
      unfold ellipsoid_of GeographicCRS.datum'
      rw [hd]; rfl
    have e2 : meridian_of crs = some f.prime_meridian := by
      unfold meridian_of GeographicCRS.datum'
      rw [hd]; rfl
    have P' : ∃ q, q ≠ "" ∧ (prime_meridian_params f.prime_meridian = none ∨
        prime_meridian_params f.prime_meridian = some ("pm", q)) := by
      rcases P with p | ⟨q, nq, p⟩
      · exact ⟨"q", by decide, Or.inl p⟩
      · exact ⟨q, nq, Or.inr p⟩
    obtain ⟨q, nq, P'⟩ := P'
    have F' : ∃ u v, u ≠ "" ∧ v ≠ "" ∧ (ellipsoid_params f.ellipsoid = #[("ellps", v)] ∨
        ellipsoid_params f.ellipsoid = #[("R", v)] ∨ ellipsoid_params f.ellipsoid = #[("a", u), ("rf", v)] ∨
        ellipsoid_params f.ellipsoid = #[("a", u), ("b", v)]) := by
      rcases F with ⟨v, nv, e⟩ | ⟨v, nv, e⟩ | ⟨u, v, nu, nv, e⟩ | ⟨u, v, nu, nv, e⟩
      · exact ⟨v, v, nv, nv, Or.inl e⟩
      · exact ⟨v, v, nv, nv, Or.inr (Or.inl e)⟩
      · exact ⟨u, v, nu, nv, Or.inr (Or.inr (Or.inl e))⟩
      · exact ⟨u, v, nu, nv, Or.inr (Or.inr (Or.inr e))⟩
    obtain ⟨u, v, nu, nv, F'⟩ := F'
    unfold geographic_proj
    rw [hw]
    rcases F' with e | e | e | e <;>
    rcases P' with p | p <;> cases ho : crs.identified.over <;>
    simp [hx, hk, hs.1, hs.2, e1, e2, e, p, ho, x5_words, X5Word, ellipsoid_proj, prime_meridian_proj, nu, nv, nq, Id.run,
      ProjExtras.has_shift, ProjExtras.datum_token_of, Rs.join, String.intercalate_cons_cons, String.intercalate_singleton,
      String.append_assoc] <;>
    simp [pure, x5_glue]
  · obtain ⟨g4, g5⟩ := g1
    rcases m with _ | q
    · rw [g5 rfl, m2 rfl]
      norm_num
    · rw [g4 q rfl]
      exact m1 q rfl

/-! ## A datum that PROJ knows by name -/

private theorem x5_known (tok : String) (h : tok = "WGS84" ∨ tok = "NAD27" ∨ tok = "NAD83") (ov : Bool) :
    ∃ g c out, proj_datum_name (α := ℝ) c = some tok ∧ epsg_code (α := ℝ) g.identified.identifiers = some c ∧
      geographic_from_proj_string (α := ℝ) (#[("proj", "longlat"), ("datum", tok)] ++ (if ov then #[("over", "")] else #[]) ++
        #[("no_defs", ""), ("type", "crs")]) = .ok (.Geographic out) ∧ out.datum = some g ∧
      out.coordinate_system.axes.map (fun a => (a.direction, a.unit.factor)) =
        #[("east", Real.pi / 180), ("north", Real.pi / 180)] ∧
      g.prime_meridian.longitude.si_value = 0 ∧ g.name = (if tok = "WGS84" then "World Geodetic System 1984" else
        if tok = "NAD27" then "North American Datum 1927" else "North American Datum 1983") ∧
      ∀ t : Array (String × String), (∀ k ∈ X5ShapeKeys, token (α := ℝ) t k = token (α := ℝ) #[("ellps",
          if tok = "WGS84" then "WGS84" else if tok = "NAD27" then "clrk66" else "GRS80")] k) →
        prime_meridian_from_proj (α := ℝ) t = .ok none →
        ∃ frame, datum_from_proj (α := ℝ) t = .ok frame ∧ X5Major frame.ellipsoid = X5Major g.ellipsoid ∧
          X5Minor frame.ellipsoid = X5Minor g.ellipsoid := by
  have rows : ∀ (id name : String) (a second : ℝ) (flag : Bool) (g : GeodeticReferenceFrame ℝ), id ≠ "" →
      (id, name, a, second, flag) ∈ (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList →
      X5Major g.ellipsoid = a → X5Minor g.ellipsoid = (if flag then a * (1 - 1 / second) else second) →
      ∀ t : Array (String × String), (∀ k ∈ X5ShapeKeys, token (α := ℝ) t k = token (α := ℝ) #[("ellps", id)] k) →
        prime_meridian_from_proj (α := ℝ) t = .ok none →
        ∃ frame, datum_from_proj (α := ℝ) t = .ok frame ∧ X5Major frame.ellipsoid = X5Major g.ellipsoid ∧
          X5Minor frame.ellipsoid = X5Minor g.ellipsoid := by
    intro id name a second flag g hid hm g1 g2 t ht hp
    simp only [X5ShapeKeys, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, x5_token_one] at ht
    norm_num at ht
    obtain ⟨kR, kd, kl, ka, kb, kr, kf, ke, ks⟩ := ht
    obtain ⟨frame, hf, b1, b2, -⟩ := x5_named none id name a second flag hm
    exact ⟨frame, by rw [x5_read_ellps t none id hp kR kd kl hid ka kb kr kf ke ks]; exact hf, by rw [b1, g1], by rw [b2, g2]⟩
  have deg : (UnitOfMeasure.degree (α := ℝ)).factor = Real.pi / 180 := (x5_degree 0).1
  have made : ∀ (tok : String) (g : GeodeticReferenceFrame ℝ), tok ≠ "" → named_datum (α := ℝ) tok none = .ok g →
      ∃ out, geographic_from_proj_string (α := ℝ) (#[("proj", "longlat"), ("datum", tok)] ++ (if ov then #[("over", "")] else #[]) ++
        #[("no_defs", ""), ("type", "crs")]) = .ok (.Geographic out) ∧ out.datum = some g ∧
      out.coordinate_system.axes.map (fun a => (a.direction, a.unit.factor)) =
        #[("east", Real.pi / 180), ("north", Real.pi / 180)] := by
    intro tok g ht hg
    refine ⟨GeographicCRS.mk (Identified.named "unknown") (some g) none
      (EllipsoidalCS.mk Identified.default' #[Axis.new "Longitude" "lon" "east" UnitOfMeasure.degree,
        Axis.new "Latitude" "lat" "north" UnitOfMeasure.degree]) true, ?_, rfl, by simp [Axis.new, deg]⟩
    unfold geographic_from_proj_string datum_from_proj prime_meridian_from_proj Gen.iso19111.proj_crs.titled_datum
      Gen.iso19111.proj_crs.named_datum Gen.iso19111.proj_crs.title_or_unknown Gen.iso19111.proj_crs.title
      Gen.iso19111.bound_import.ellipsoidal_height_axis Gen.iso19111.bound_import.has_vertical_unit
    cases ov <;> simp [token, ht, hg, geographic_axis, bind, Except.bind, pure, Except.pure, String.isEmpty_iff, Id.run]
  rcases h with rfl | rfl | rfl
  · obtain ⟨out, o1, o2, o3⟩ := made "WGS84" GeodeticReferenceFrame.epsg_6326 (by decide) rfl
    refine ⟨_, "6326", out, rfl, rfl, o1, o2, o3, ?_, rfl, ?_⟩
    · simp [GeodeticReferenceFrame.epsg_6326, GeodeticReferenceFrame.epsg_6267, GeodeticReferenceFrame.epsg_6269,
        GeodeticReferenceFrame.epsg, PrimeMeridian.greenwich, Measure.si_value, x5_z0]
    · exact rows "WGS84" "WGS 84" 6378137.0 298.257223563 true _ (by decide) (by simp [Gen.ellipsoid.PJ_ELLPS]) 
        (by norm_num [X5Major, GeodeticReferenceFrame.epsg_6326, GeodeticReferenceFrame.epsg, Ellipsoid.wgs84, Ellipsoid.flattened,
          Ellipsoid.semi_major_axis, Measure.si_value, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific])
        (by norm_num [X5Minor, GeodeticReferenceFrame.epsg_6326, GeodeticReferenceFrame.epsg, Ellipsoid.wgs84, Ellipsoid.flattened,
          Ellipsoid.computed_semi_minor_axis, Ellipsoid.inverse_flattening', Id.run, pure, Measure.si_value, UnitOfMeasure.metre,
          UnitOfMeasure.new, num_ofScientific, num_eq])
  · obtain ⟨out, o1, o2, o3⟩ := made "NAD27" GeodeticReferenceFrame.epsg_6267 (by decide) rfl
    refine ⟨_, "6267", out, rfl, rfl, o1, o2, o3, ?_, rfl, ?_⟩
    · simp [GeodeticReferenceFrame.epsg_6326, GeodeticReferenceFrame.epsg_6267, GeodeticReferenceFrame.epsg_6269,
        GeodeticReferenceFrame.epsg, PrimeMeridian.greenwich, Measure.si_value, x5_z0]
    · exact rows "clrk66" "Clarke 1866" 6378206.4 6356583.8 false _ (by decide) (by simp [Gen.ellipsoid.PJ_ELLPS]) 
        (by norm_num [X5Major, GeodeticReferenceFrame.epsg_6267, GeodeticReferenceFrame.epsg, Ellipsoid.clarke_1866, Ellipsoid.two_axis,
          Ellipsoid.semi_major_axis, Measure.si_value, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific])
        (by norm_num [X5Minor, GeodeticReferenceFrame.epsg_6267, GeodeticReferenceFrame.epsg, Ellipsoid.clarke_1866, Ellipsoid.two_axis,
          Ellipsoid.computed_semi_minor_axis, Ellipsoid.inverse_flattening', Id.run, pure, Measure.si_value, UnitOfMeasure.metre,
          UnitOfMeasure.new, num_ofScientific, num_eq])
  · obtain ⟨out, o1, o2, o3⟩ := made "NAD83" GeodeticReferenceFrame.epsg_6269 (by decide) rfl
    refine ⟨_, "6269", out, rfl, rfl, o1, o2, o3, ?_, rfl, ?_⟩
    · simp [GeodeticReferenceFrame.epsg_6326, GeodeticReferenceFrame.epsg_6267, GeodeticReferenceFrame.epsg_6269,
        GeodeticReferenceFrame.epsg, PrimeMeridian.greenwich, Measure.si_value, x5_z0]
    · exact rows "GRS80" "GRS 1980(IUGG, 1980)" 6378137.0 298.257222101 true _ (by decide) (by simp [Gen.ellipsoid.PJ_ELLPS]) 
        (by norm_num [X5Major, GeodeticReferenceFrame.epsg_6269, GeodeticReferenceFrame.epsg, Ellipsoid.grs80, Ellipsoid.flattened,
          Ellipsoid.semi_major_axis, Measure.si_value, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific])
        (by norm_num [X5Minor, GeodeticReferenceFrame.epsg_6269, GeodeticReferenceFrame.epsg, Ellipsoid.grs80, Ellipsoid.flattened,
          Ellipsoid.computed_semi_minor_axis, Ellipsoid.inverse_flattening', Id.run, pure, Measure.si_value, UnitOfMeasure.metre,
          UnitOfMeasure.new, num_ofScientific, num_eq])


/-- The PROJ string of a geographic CRS whose datum PROJ knows by name reads back as a CRS on this very datum. -/
theorem x5_known_datum_reads_back (crs : GeographicCRS ℝ) (x : ProjExtras ℝ) (tok : String)
    (hx : extension_proj crs.identified = none) (hk : datum_token crs = some tok) (hs : x.has_shift = false)
    (hl : x.legacy_crs_to_crs = false) :
    ∃ words out g, geographic_proj crs x = Rs.join (words.map X5Word) " " ∧
      geographic_from_proj_string words = .ok (.Geographic out) ∧ out.datum = some g ∧
      out.coordinate_system.axes.map (fun a => (a.direction, a.unit.factor)) =
        #[("east", Real.pi / 180), ("north", Real.pi / 180)] ∧
      ((∃ c, epsg_code (α := ℝ) g.identified.identifiers = some c ∧
          ((∃ f, crs.datum = some f ∧ epsg_code (α := ℝ) f.identified.identifiers = some c) ∨
            ∃ s, crs.datum_ensemble = some s ∧ (epsg_code (α := ℝ) s.identifiers = some c ∨
              ∃ f, s.as_datum = some (.Geodetic f) ∧ epsg_code (α := ℝ) f.identified.identifiers = some c))) ∨
        ∃ f, (crs.datum = some f ∨ ∃ s, crs.datum_ensemble = some s ∧ s.as_datum = some (.Geodetic f)) ∧
          Gen.iso19111.equiv.equivalent_name_bigger_differences (α := ℝ) f.name g.name = true ∧
          |f.prime_meridian.longitude.si_value - g.prime_meridian.longitude.si_value| < 1e-12 ∧
          ((f.ellipsoid.inverse_flattening = none ∨ f.ellipsoid.semi_minor = none) → 0 < X5Minor f.ellipsoid →
            X5Minor f.ellipsoid ≤ X5Major f.ellipsoid →
            |X5Major g.ellipsoid - X5Major f.ellipsoid| ≤ 2e-10 * X5Major f.ellipsoid ∧
            |X5Minor g.ellipsoid - X5Minor f.ellipsoid| ≤ 3e-10 * X5Major f.ellipsoid)) := by
  have inj : ∀ c c' tok, proj_datum_name (α := ℝ) c = some tok → proj_datum_name (α := ℝ) c' = some tok → c = c' := by
    intro c c' tok h h'
    unfold proj_datum_name at h h'
    split at h <;> split at h' <;>
      first | rfl | exact absurd (h.trans h'.symm) (by decide) | exact absurd h (by simp)
  have toks : ∀ c tok, proj_datum_name (α := ℝ) c = some tok → tok = "WGS84" ∨ tok = "NAD27" ∨ tok = "NAD83" := by
    intro c tok h
    unfold proj_datum_name at h
    split at h <;> simp_all
  have route : ∀ f : GeodeticReferenceFrame ℝ, datum_code_token f = some tok →
      (∃ c, epsg_code (α := ℝ) f.identified.identifiers = some c ∧ proj_datum_name (α := ℝ) c = some tok) ∨
      (∃ name shape, (name, shape, tok) ∈ ([("World Geodetic System 1984", "WGS84", "WGS84"), ("North American Datum 1927", "clrk66", "NAD27"),
          ("North American Datum 1983", "GRS80", "NAD83")] : List (String × String × String)) ∧
        ellipsoid_params f.ellipsoid = #[("ellps", shape)] ∧ |f.prime_meridian.longitude.si_value| < 1e-12 ∧
        Gen.iso19111.equiv.equivalent_name_bigger_differences (α := ℝ) f.name name = true) := by
    intro f h
    unfold datum_code_token at h
    rcases hc : ((epsg_code (α := ℝ)) (GeodeticReferenceFrame.identifiers (α := ℝ) f)).bind (proj_datum_name (α := ℝ)) with _ | t
    swap
    · simp only [hc] at h
      obtain ⟨c, c1, c2⟩ := Option.bind_eq_some_iff.1 hc
      cases h
      exact Or.inl ⟨c, c1, c2⟩
    · right
      simp only [hc] at h
      obtain ⟨shape, hw, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · cases h
      rename_i near
      obtain ⟨⟨name, shape', tok'⟩, hf, ht⟩ := Option.map_eq_some_iff.1 h
      cases ht
      have hm := Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf)
      have hp := Array.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, hp⟩ := hp
      refine ⟨name, shape', hm, ?_, ?_, hp⟩
      · unfold ellipsoid_params
        simp only [GeodeticReferenceFrame.ellipsoid'] at hw
        simp only [Id.run]
        split
        · rename_i q hq
          have : some q = some shape' := hq.symm.trans hw
          cases this
          rfl
        · rename_i hq
          exact absurd hw (hq _)
      · have : ¬ (1.0e-12 : ℝ) ≤ |f.prime_meridian.longitude.si_value| := near
        norm_num at this ⊢
        exact this
  have cases : (∃ f, crs.datum = some f ∧ datum_code_token f = some tok) ∨
      ∃ s, crs.datum_ensemble = some s ∧ (ensemble_code_token s = some tok ∨
        ∃ f, s.as_datum = some (.Geodetic f) ∧ datum_code_token f = some tok) := by
    unfold datum_token at hk
    rcases Option.or_eq_some_iff.1 hk with h | ⟨-, h⟩
    · rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
      · exact Or.inl (Option.bind_eq_some_iff.1 h)
      · obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        exact Or.inr ⟨s, h1, Or.inl h2⟩
    · obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      refine Or.inr ⟨s, h1, Or.inr ?_⟩
      unfold ensemble_as_datum_token at h2
      obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      cases d with
      | Geodetic f => exact ⟨f, h3, h4⟩
      | _ => cases h4
  have named : tok = "WGS84" ∨ tok = "NAD27" ∨ tok = "NAD83" := by
    have r : ∀ f : GeodeticReferenceFrame ℝ, datum_code_token f = some tok → tok = "WGS84" ∨ tok = "NAD27" ∨ tok = "NAD83" := by
      intro f h
      rcases route f h with ⟨c, -, h⟩ | ⟨name, shape, h, -⟩
      · exact toks c tok h
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        tauto
    rcases cases with ⟨f, -, h⟩ | ⟨s, -, h | ⟨f, -, h⟩⟩
    · exact r f h
    · obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact toks c tok h
    · exact r f h
  obtain ⟨g, c, out, g1, g2, g3, g4, g5, g6, g7, g8⟩ := x5_known tok named crs.identified.over
  refine ⟨_, out, g, ?_, g3, g4, g5, ?_⟩
  · unfold ProjExtras.has_shift at hs
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
    have nt : tok ≠ "" := by rcases named with rfl | rfl | rfl <;> decide
    unfold geographic_proj
    cases ho : crs.identified.over <;>
    simp [hx, hk, hs.1, hs.2, hl, ho, X5Word, nt, Id.run, ProjExtras.has_shift, ProjExtras.datum_token_of, Rs.join,
      String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc] <;>
    simp only [pure, ← String.append_assoc] <;> rfl
  · have last : ∀ f : GeodeticReferenceFrame ℝ, datum_code_token f = some tok →
        epsg_code (α := ℝ) f.identified.identifiers = some c ∨
        (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := ℝ) f.name g.name = true ∧
          |f.prime_meridian.longitude.si_value - g.prime_meridian.longitude.si_value| < 1e-12 ∧
          ((f.ellipsoid.inverse_flattening = none ∨ f.ellipsoid.semi_minor = none) → 0 < X5Minor f.ellipsoid →
            X5Minor f.ellipsoid ≤ X5Major f.ellipsoid →
            |X5Major g.ellipsoid - X5Major f.ellipsoid| ≤ 2e-10 * X5Major f.ellipsoid ∧
            |X5Minor g.ellipsoid - X5Minor f.ellipsoid| ≤ 3e-10 * X5Major f.ellipsoid)) := by
      intro f h
      rcases route f h with ⟨c', h1, h2⟩ | ⟨name, shape, hm, hp, hl, he⟩
      · left; rw [inj c c' tok g1 h2]; exact h1
      · right
        have hs' : name = g.name ∧ shape = (if tok = "WGS84" then "WGS84" else if tok = "NAD27" then "clrk66" else "GRS80") := by
          rw [g7]
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩
        refine ⟨by rw [← hs'.1]; exact he, by rw [g6, sub_zero]; exact hl, fun q1 q2 q3 => ?_⟩
        have none_pm : prime_meridian_from_proj (α := ℝ) #[("ellps", shape)] = .ok none := by
          unfold prime_meridian_from_proj
          simp [token, pure, Except.pure]
        obtain ⟨frame, r1, -, r2, r3⟩ := x5_ellipsoid_reads_back f.ellipsoid none #[("ellps", shape)] 0 q1 q2 q3
          (by intro k _; rw [hp]) none_pm le_rfl (by norm_num) (fun n => absurd hp (n shape))
        obtain ⟨frame', t1, t2, t3⟩ := g8 #[("ellps", shape)] (by intro k _; rw [hs'.2]) none_pm
        rw [r1] at t1
        cases t1
        rw [t2] at r2
        rw [t3] at r3
        exact ⟨by linarith, by linarith⟩
    rcases cases with ⟨f, h1, h⟩ | ⟨s, h1, h | ⟨f, h2, h⟩⟩
    · rcases last f h with l | l
      · exact Or.inl ⟨c, g2, Or.inl ⟨f, h1, l⟩⟩
      · exact Or.inr ⟨f, Or.inl h1, l⟩
    · obtain ⟨c', h2, h3⟩ := Option.bind_eq_some_iff.1 h
      rw [← inj c c' tok g1 h3] at h2
      exact Or.inl ⟨c, g2, Or.inr ⟨s, h1, Or.inl h2⟩⟩
    · rcases last f h with l | l
      · exact Or.inl ⟨c, g2, Or.inr ⟨s, h1, Or.inr ⟨f, h2, l⟩⟩⟩
      · exact Or.inr ⟨f, Or.inr ⟨s, h1, h2⟩, l⟩

/-! ## A geocentric CRS -/

private def x5_geocent (e : Array (String × String)) (pm : Option (String × String)) : Array (String × String) :=
  #[("proj", "geocent")] ++ e ++ pm.toArray ++ #[("units", "m"), ("no_defs", ""), ("type", "crs")]

/-- The PROJ string of a geocentric CRS, read back, is a geocentric CRS in metres on the same ellipsoid and the same prime
meridian. -/
theorem x5_geocentric_string_reads_back (crs : GeocentricCRS ℝ) (f : GeodeticReferenceFrame ℝ) (axis : Axis ℝ) (ε : ℝ)
    (hd : crs.datum = some f) (he : crs.ensemble = none) (hx : extension_proj crs.identified = none)
    (hk : datum_code_token f = none) (ha : crs.coordinate_system.axes[0]? = some axis) (hu : axis.unit.name = "metre")
    (hone : f.ellipsoid.inverse_flattening = none ∨ f.ellipsoid.semi_minor = none)
    (hb : 0 < X5Minor f.ellipsoid) (hab : X5Minor f.ellipsoid ≤ X5Major f.ellipsoid) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000)
    (hn : (∀ id, ellipsoid_params f.ellipsoid ≠ #[("ellps", id)]) →
      X5Reads ε (X5Major f.ellipsoid) ∧ X5Reads ε (X5Minor f.ellipsoid) ∧ X5Reads ε f.ellipsoid.inverse_flattening')
    (hm : well_known_pm_name (α := ℝ) f.prime_meridian.longitude.si_value = none →
      X5Angle ε (f.prime_meridian.longitude.si_value * (180 / Real.pi))) :
    ∃ words out g, crs.export_to_proj_string = .ok (Rs.join (words.map X5Word) " ") ∧
      Gen.iso19111.proj_crs.geocentric_from_proj_string words = .ok (.Geodetic (.Geocentric out)) ∧ out.datum = some g ∧
      out.coordinate_system.axes.map (fun a => (a.direction, a.unit.factor)) =
        #[("geocentricX", 1), ("geocentricY", 1), ("geocentricZ", 1)] ∧
      |X5Major g.ellipsoid - X5Major f.ellipsoid| ≤ (ε + 2e-10) * X5Major f.ellipsoid ∧
      |X5Minor g.ellipsoid - X5Minor f.ellipsoid| ≤ (3 * ε + 3e-10) * X5Major f.ellipsoid ∧
      |g.prime_meridian.longitude.si_value - f.prime_meridian.longitude.si_value| ≤
        ε * |f.prime_meridian.longitude.si_value| + 2e-10 := by
  obtain ⟨u, v, q, nu, nv, nq, F, P⟩ : ∃ u v q, u ≠ "" ∧ v ≠ "" ∧ q ≠ "" ∧ (ellipsoid_params f.ellipsoid = #[("ellps", v)] ∨
      ellipsoid_params f.ellipsoid = #[("R", v)] ∨ ellipsoid_params f.ellipsoid = #[("a", u), ("rf", v)] ∨
      ellipsoid_params f.ellipsoid = #[("a", u), ("b", v)]) ∧ (prime_meridian_params f.prime_meridian = none ∨
        prime_meridian_params f.prime_meridian = some ("pm", q)) := by
    have P : ∃ q, q ≠ "" ∧ (prime_meridian_params f.prime_meridian = none ∨
        prime_meridian_params f.prime_meridian = some ("pm", q)) := by
      rcases x5_pm_form f.prime_meridian ε h1 hm with p | ⟨q, nq, p⟩
      · exact ⟨"q", by decide, Or.inl p⟩
      · exact ⟨q, nq, Or.inr p⟩
    obtain ⟨q, nq, P⟩ := P
    rcases x5_params_form f.ellipsoid ε hone hn with ⟨v, nv, e⟩ | ⟨v, nv, e⟩ | ⟨u, v, nu, nv, e⟩ | ⟨u, v, nu, nv, e⟩
    · exact ⟨v, v, q, nv, nv, nq, Or.inl e, P⟩
    · exact ⟨v, v, q, nv, nv, nq, Or.inr (Or.inl e), P⟩
    · exact ⟨u, v, q, nu, nv, nq, Or.inr (Or.inr (Or.inl e)), P⟩
    · exact ⟨u, v, q, nu, nv, nq, Or.inr (Or.inr (Or.inr e)), P⟩
  obtain ⟨words, hw⟩ : ∃ words, words = x5_geocent (ellipsoid_params f.ellipsoid) (prime_meridian_params f.prime_meridian) := ⟨_, rfl⟩
  have free : ∀ k, k ≠ "proj" → k ≠ "pm" → k ≠ "units" → k ≠ "no_defs" → k ≠ "type" →
      token (α := ℝ) words k = token (α := ℝ) (ellipsoid_params f.ellipsoid) k := by
    intro k k1 k2 k3 k4 k5
    rw [hw]
    generalize ellipsoid_params f.ellipsoid = E
    rcases P with p | p <;>
    simp [p, x5_geocent, token, Array.find?_append, k1.symm, k2.symm, k3.symm, k4.symm, k5.symm]
  have shape : ∀ k ∈ X5ShapeKeys, token (α := ℝ) words k = token (α := ℝ) (ellipsoid_params f.ellipsoid) k := by
    intro k hk
    apply free <;> (rintro rfl; revert hk; decide)
  have keys : (∀ k ∈ ["title", "nadgrids", "towgs84", "to_meter"], token (α := ℝ) words k = "") ∧ token (α := ℝ) words "units" = "m" ∧
      token (α := ℝ) words "pm" = ((prime_meridian_params f.prime_meridian).map (·.2)).getD "" := by
    rw [hw]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rcases F with e | e | e | e <;> rcases P with p | p <;> simp [e, p, x5_geocent, token]
  obtain ⟨others, units, pmk⟩ := keys
  obtain ⟨m, rm, m1, m2⟩ := x5_meridian_reads_back f.prime_meridian words ε h0 h1 pmk hm
  obtain ⟨g, rg, g1, g2, g3⟩ := x5_ellipsoid_reads_back f.ellipsoid m words ε hone hb hab shape rm h0 h1 hn
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at others
  obtain ⟨o1, o2, o3, o4⟩ := others
  have named : Gen.iso19111.proj_crs.titled_datum g words = g := by
    unfold Gen.iso19111.proj_crs.titled_datum Gen.iso19111.proj_crs.named_datum Gen.iso19111.proj_crs.title
    simp [o1, o2, o3]
  have unit : ∃ w : UnitOfMeasure ℝ, Gen.iso19111.bound_import.build_unit words "units" "to_meter" = .ok w ∧ w.factor = 1 := by
    have row : (Gen.iso19111.bound_import.LINEAR_UNITS (α := ℝ)).find? (fun (row : (String × ℝ × String × Int)) => decide (row.1 = "m")) =
        some ("m", 1.0, "metre", 9001) := by simp [Gen.iso19111.bound_import.LINEAR_UNITS]
    refine ⟨Gen.iso19111.bound_import.linear_unit ("m", 1.0, "metre", 9001), ?_, ?_⟩
    · unfold Gen.iso19111.bound_import.build_unit
      simp only [units, o4, row]
      rfl
    · show (1.0 : ℝ) = 1
      exact x5_o1
  obtain ⟨w, w1, w2⟩ := unit
  refine ⟨words, GeocentricCRS.mk (Identified.named (Gen.iso19111.proj_crs.title_or_unknown (α := ℝ) words)) (some g) none
    (CartesianCS.create_geocentric w), g, ?_, ?_, rfl, ?_, g2, g3, ?_⟩
  · have a0 : Rs.getO (CartesianCS.axes' (α := ℝ) crs.coordinate_system) 0 = some axis := by
      simpa [Rs.getO, CartesianCS.axes'] using ha
    unfold GeocentricCRS.export_to_proj_string GeocentricCRS.ellipsoid_and_meridian_clauses GeocentricCRS.frame GeocentricCRS.datum'
    rw [hw]
    rcases F with e | e | e | e <;> rcases P with p | p <;>
    simp [hx, hd, he, hk, a0, hu, e, p, x5_geocent, X5Word, ellipsoid_proj, prime_meridian_proj, nu, nv, nq, Id.run, Rs.okOr,
      Axis.unit', UnitOfMeasure.name', GeodeticReferenceFrame.ellipsoid', GeodeticReferenceFrame.prime_meridian',
      Rs.join, String.intercalate_cons_cons, String.intercalate_singleton, bind, Except.bind, pure, Except.pure,
      String.append_assoc] <;>
    simp [pure, x5_glue]
  · unfold Gen.iso19111.proj_crs.geocentric_from_proj_string
    simp only [rg, bind, Except.bind, named, w1]
    rfl
  · simp [CartesianCS.create_geocentric, Axis.new, w2]
  · obtain ⟨g4, g5⟩ := g1
    rcases m with _ | q
    · rw [g5 rfl, m2 rfl]
      norm_num
    · rw [g4 q rfl]
      exact m1 q rfl

end ProjModel.X5Proj
