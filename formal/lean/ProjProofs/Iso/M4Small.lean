import ProjProofs.Reals
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.wkt_import.s02
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.esri_parammap.s01
import ProjModel.Gen.iso19111.wkt_import.s03

/-! # Small parts of the reader of WKT: names of axes, codes of parameters, units, poles -/

namespace ProjModel.M4Small

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

variable {α : Type} [Num α]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Texts -/

/-- The two searches of a text in another do not see the case, of either text, and give the same answer. -/
theorem m4_contains_case (a b n m : String) (h : Rs.lower a = Rs.lower b) (k : Rs.lower n = Rs.lower m) :
    ci_contains (α := α) a n = ci_contains (α := α) b m ∧
      ci_contains (α := α) a n = esri_parammap.contains_ci (α := α) b m := by
  simp only [ci_contains, esri_parammap.contains_ci, h, k, and_self]

/-- The name of an axis gets a capital letter first; the rest stays. -/
theorem m4_normalize_axis (c : Char) (l : List Char) :
    normalize_axis (α := α) (String.ofList (c :: l)) = String.ofList (Rs.upperC c :: l) ∧
      normalize_axis (α := α) "" = "" := by
  refine ⟨?_, rfl⟩
  have h : Rs.getO (Rs.chars (String.ofList (c :: l))) 0 = some c := by simp [Rs.getO, Rs.chars]
  have k : Rs.slice (Rs.chars (String.ofList (c :: l))) 1 (Int.ofNat (Rs.chars (String.ofList (c :: l))).size)
      = l.toArray := by simp [Rs.slice, Rs.chars]
  simp only [normalize_axis, Id.run, pure, h, k]
  apply String.toList_injective
  simp

/-- An axis named by its abbreviation alone gets the name of it. -/
theorem m4_split_axis_short :
    split_axis (α := ℝ) "(E)" = ("Easting", "E") ∧ split_axis (α := ℝ) "(N)" = ("Northing", "N") ∧
      split_axis (α := ℝ) "(lat)" = ("Latitude", "lat") ∧ split_axis (α := ℝ) "(lon)" = ("Longitude", "lon") := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- An axis with its name and its abbreviation is read as both; an axis without an abbreviation gets the usual one. -/
theorem m4_split_axis_long :
    split_axis (α := ℝ) "easting (E)" = ("Easting", "E") ∧ split_axis (α := ℝ) "geodetic latitude (Lat)" = ("Geodetic latitude", "Lat") ∧
      split_axis (α := ℝ) "latitude" = ("Latitude", "lat") ∧ split_axis (α := ℝ) "ellipsoidal height" = ("Ellipsoidal height", "h") := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Spaces are skipped forward only. -/
theorem m4_skip_space (t : String) (i : Int) : i ≤ skip_space (α := α) t i := by
  unfold skip_space
  simp only [Id.run, pure, bind]
  have : ∀ (l : List Nat) (f : Nat → Int → Id (ForInStep Int)), (∀ k s, f k s = .done s ∨ f k s = .yield (s + 1)) →
      ∀ i, i ≤ (forIn (m := Id) l i f : Int) := by
    intro l f h
    induction l with
    | nil => intro i; exact le_refl i
    | cons a l ih =>
      intro i
      simp only [List.forIn_cons, bind]
      rcases h a i with e | e <;> rw [e]
      · exact le_refl i
      · exact le_trans (by omega) (ih (i + 1))
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply this
  intro k s
  split
  · exact .inl rfl
  · exact .inr rfl

/-! ## Parameters -/

/-- The two tests of the parameter that names the interpolation CRS agree: the one of the name and the identifier read, and
the one of the parameter made of them. -/
theorem m4_interpolation_parameter (q : Props α) (r : Parameter α) (n : r.name = q.name)
    (h : Rs.getO q.identifiers 0 = some (Identifier.new (α := α) "EPSG" r.code)) :
    is_interpolation_code_parameter (α := α) q = is_interpolation_parameter (α := α) r := by
  simp only [is_interpolation_code_parameter, is_interpolation_parameter, h, Option.map_some, Option.getD_some,
    Identifier.new, Parameter.name', Parameter.code', n, decide_true, Bool.true_and]
  have e : ∀ c : String, (match c with | "1048" | "1037" => true | _ => false) = (decide (c = "1048") || decide (c = "1037")) := by
    intro c
    split
    · rfl
    · rfl
    · next a b =>
      have a' : c ≠ "1048" := a
      have b' : c ≠ "1037" := b
      simp only [a', b', decide_false, Bool.or_false]
  refine Eq.trans (congrArg (_ || ·) (e r.code)) ?_
  have key : ∀ a b c d : Bool, (a || b || (c || d)) = (a || c || b || d) := by decide
  exact key _ _ _ _

/-- The codes found by the names: as many parameters as before, and one that has a code keeps everything it had. -/
theorem m4_assign_codes (c : String) (l : Array (Parameter α)) :
    (assign_parameter_codes (α := α) c l).size = l.size ∧
    ∀ i : Int, 0 ≤ i → i < l.size → (Rs.idx l i).code.isEmpty = false →
      Rs.idx (assign_parameter_codes (α := α) c l) i = Rs.idx l i := by
  unfold assign_parameter_codes
  simp only [Id.run, pure, bind]
  split
  · split
    · refine LotC.range_inv 0 (Int.ofNat l.size) (by simp) l _
        (fun k (m : Array (Parameter α)) => m.size = l.size ∧
          (∀ i : Int, 0 ≤ i → i < l.size → (Rs.idx l i).code.isEmpty = false → Rs.idx m i = Rs.idx l i))
        (fun m => m.size = l.size ∧
          (∀ i : Int, 0 ≤ i → i < l.size → (Rs.idx l i).code.isEmpty = false → Rs.idx m i = Rs.idx l i))
        ⟨rfl, fun _ _ _ _ => rfl⟩ (fun _ h => h) ?_
      intro k m h0 h1 ⟨hs, hm⟩
      have hk : k.toNat < m.size := by rw [hs]; simp at h1; omega
      refine .inr ?_
      split
      · exact ⟨_, rfl, hs, hm⟩
      · rename_i he
        have ne : ∀ i : Int, 0 ≤ i → i < l.size → (Rs.idx l i).code.isEmpty = false → k ≠ i := by
          intro i i0 i1 hi e
          subst e
          rw [hm k i0 i1 hi] at he
          simp [hi] at he
        split
        · split
          · refine ⟨_, rfl, by simp only [LotC.setIdx_size, hs], ?_⟩
            intro i i0 i1 hi
            rw [LotC.idx_setIdx _ _ _ _ h0 i0 (by rw [LotC.setIdx_size]; exact hk), ite_eq_right (fun e => absurd e (ne i i0 i1 hi)),
              LotC.idx_setIdx _ _ _ _ h0 i0 hk, ite_eq_right (fun e => absurd e (ne i i0 i1 hi))]
            exact hm i i0 i1 hi
          · refine ⟨_, rfl, by simp only [LotC.setIdx_size, hs], ?_⟩
            intro i i0 i1 hi
            rw [LotC.idx_setIdx _ _ _ _ h0 i0 hk, ite_eq_right (fun e => absurd e (ne i i0 i1 hi))]
            exact hm i i0 i1 hi
        · exact ⟨_, rfl, hs, hm⟩
    · exact ⟨rfl, fun _ _ _ _ => rfl⟩
  · exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- Reading an inverted method: as many identifiers as before, and the name without "Inverse of ". -/
theorem m4_remove_inverse (q : Props α) :
    (remove_inverse_of (α := α) q).identifiers.size = q.identifiers.size ∧
    (remove_inverse_of (α := α) q).name = (Rs.stripPrefix q.name (Rs.pStr "Inverse of ")).getD q.name := by
  unfold remove_inverse_of
  simp only [Id.run, pure, bind]
  split <;> rename_i hn
  all_goals
    refine LotC.range_inv 0 _ (by simp) _ _
      (fun _ (r : Props α) => r.identifiers.size = q.identifiers.size ∧ r.name = (Rs.stripPrefix q.name (Rs.pStr "Inverse of ")).getD q.name)
      (fun r => r.identifiers.size = q.identifiers.size ∧ r.name = (Rs.stripPrefix q.name (Rs.pStr "Inverse of ")).getD q.name)
      ⟨rfl, by first | (rw [hn]; rfl) | (rw [Option.eq_none_iff_forall_ne_some.mpr hn]; rfl)⟩ (fun _ h => h) ?_
    intro k r _ _ ⟨a, b⟩
    refine .inr ?_
    split
    · exact ⟨_, rfl, by simp only [LotC.setIdx_size, a], b⟩
    · exact ⟨_, rfl, a, b⟩

/-- A number that is not whole is no code of a CRS. -/
theorem m4_interpolation_code (x : ℝ) (h : x ≠ (Num.trunc x : ℝ)) : interpolation_code (α := ℝ) x = none := by
  have : ¬ Num.eq (x - Num.trunc x) (0.0 : ℝ) := by
    intro e
    have e' : x - Num.trunc x = (0.0 : ℝ) := e
    apply h; linarith [show (0.0 : ℝ) = 0 by norm_num]
  simp only [interpolation_code, Id.run, pure, this, not_false_eq_true, or_true, ite_true]

/-! ## Coordinate systems -/

/-- The two orders of a geographic CRS: the same two axes, swapped. -/
theorem m4_axis_orders (u : UnitOfMeasure α) :
    (longitude_latitude (α := α) u).axes = (latitude_longitude (α := α) u).axes.reverse ∧
      (∀ a ∈ (latitude_longitude (α := α) u).axes, a.unit = u) ∧ ∀ a ∈ (easting_northing (α := α) u).axes, a.unit = u := by
  refine ⟨by simp [longitude_latitude, latitude_longitude], ?_, ?_⟩ <;> intro a h <;> simp [latitude_longitude, easting_northing, Axis.new] at h <;> rcases h with rfl | rfl <;> rfl

/-- The axes of a polar projection: only for the methods 9810, 9820 and 9829; the two axes of the north pole or those of the south one, with their
meridians, in the unit of the first axis. -/
theorem m4_polar_axes (c : Conversion ℝ) (s t : CartesianCS ℝ) (h : polar_pole_cs (α := ℝ) c s = some t) :
    (c.method.epsg_text = "9810" ∨ c.method.epsg_text = "9820" ∨ c.method.epsg_text = "9829") ∧
    ∃ a, Rs.getO s.axes 0 = some a ∧ (t = CartesianCS.create_north_pole_easting_south_northing_south (α := ℝ) a.unit ∨
      t = CartesianCS.create_south_pole_easting_north_northing_north (α := ℝ) a.unit) := by
  unfold polar_pole_cs at h
  cases hx : Rs.getO s.axes 0 <;> cases h1 : c.parameters.find? (fun r => decide (r.code = "8801")) <;>
    cases h2 : c.parameters.find? (fun r => decide (r.code = "8832"))
  all_goals simp only [pure, bind, Option.bind, hx, h1, h2] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (refine ⟨by simp_all, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       first
         | exact ⟨_, rfl, .inl rfl⟩
         | exact ⟨_, rfl, .inr rfl⟩)

/-- The axes of the two poles: both go south from the north one, along the meridians 90 and 180, and north from the south one, along 90 and 0. -/
theorem m4_pole_directions (u : UnitOfMeasure ℝ) :
    (CartesianCS.create_north_pole_easting_south_northing_south (α := ℝ) u).axes.map (·.direction) = #["south", "south"] ∧
    (CartesianCS.create_south_pole_easting_north_northing_north (α := ℝ) u).axes.map (·.direction) = #["north", "north"] ∧
    (CartesianCS.create_north_pole_easting_south_northing_south (α := ℝ) u).axes.map (·.unit) = #[u, u] ∧
    (CartesianCS.create_south_pole_easting_north_northing_north (α := ℝ) u).axes.map (·.unit) = #[u, u] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [CartesianCS.create_north_pole_easting_south_northing_south, CartesianCS.create_south_pole_easting_north_northing_north, Axis.with_meridian, Axis.new]

/-- The vertical CRS a grid starts from goes up, in metres. -/
theorem m4_grid_source (c : VerticalCRS ℝ) : ∃ v, vertical_grid_source (α := ℝ) c = .Vertical v ∧
    v.coordinate_system.axis.direction = "up" ∧ |v.coordinate_system.axis.unit.factor - 1| < 1e-12 := by
  unfold vertical_grid_source
  simp only [Id.run, pure]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨c, rfl, h.1.1, ?_⟩
    have := h.2
    have k : |c.coordinate_system.axis.unit.factor - (1.0 : ℝ)| < (1.0e-12 : ℝ) := this
    norm_num at k ⊢; exact k
  · have m : |(UnitOfMeasure.metre (α := ℝ)).factor - 1| < 1e-12 := by
      have : (UnitOfMeasure.metre (α := ℝ)).factor = (1.0 : ℝ) := rfl
      rw [this]; norm_num
    repeat' split
    all_goals exact ⟨_, rfl, rfl, m⟩

/-! ## Units -/

/-- A node without children has no unit. -/
theorem m4_no_unit (p : WktParser α) (n : WktNode) (k : UnitKind) (h : n.children = #[]) :
    WktParser.unit_in (α := α) p n k = .ok (none, p) := by
  have c : ∀ l, WktNode.child (α := α) n l = none := by intro l; simp [WktNode.child, h]
  unfold WktParser.unit_in
  simp only [c, pure, Except.pure, bind, Except.bind]
  simp [Except.bind, Except.pure, pure, bind]

/-- An angular unit is asked for: the unit given is angular, or it is the fallback. -/
theorem m4_angular (p q : WktParser α) (n : WktNode) (d u : UnitOfMeasure α)
    (h : WktParser.angular_or_warn (α := α) p n d = .ok (u, q)) : u.kind = .Angular ∨ u = d := by
  unfold WktParser.angular_or_warn at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; first | exact .inr rfl | exact .inl (by assumption))

/-- Without a unit, a strict reader stops at the message of `missing_unit`, and a lenient one goes on with the fallback, for
a length and for an angle. -/
theorem m4_linear_missing (p : WktParser α) (n : WktNode) (d : UnitOfMeasure α) (h : n.children = #[]) :
    WktParser.linear_or_warn (α := α) p n d = (WktParser.missing_unit (α := α) p n.value d).map (fun q => (d, q)) ∧
    WktParser.angular_or_warn (α := α) p n d = (WktParser.missing_unit (α := α) p n.value d).map (fun q => (d, q)) := by
  constructor
  · unfold WktParser.linear_or_warn
    simp only [m4_no_unit p n _ h, pure, Except.pure, bind, Except.bind]
    cases WktParser.missing_unit (α := α) p n.value d <;> rfl
  · unfold WktParser.angular_or_warn
    simp only [m4_no_unit p n _ h, pure, Except.pure, bind, Except.bind]
    cases WktParser.missing_unit (α := α) p n.value d <;> rfl

/-- The axes of a temporal or a parametric CRS must be there, but for the base of a derived CRS. -/
theorem m4_cs_missing (p : WktParser α) (n : WktNode) (h : WktNode.child (α := α) n #["CS"] = none) :
    (ci_eq (α := α) n.value "BASETIMECRS" = false →
      WktParser.build_temporal_cs (α := α) p n = .error (niche.missing (α := α) "CS")) ∧
    (ci_eq (α := α) n.value "BASEPARAMCRS" = false →
      WktParser.build_parametric_cs (α := α) p n = .error (niche.missing (α := α) "CS")) := by
  constructor <;> intro k
  · unfold WktParser.build_temporal_cs
    simp only [h, k, Option.isNone_none, Bool.false_eq_true, not_false_eq_true, and_self, ite_true]; rfl
  · unfold WktParser.build_parametric_cs
    simp only [h, k, Option.isNone_none, Bool.false_eq_true, not_false_eq_true, and_self, ite_true]; rfl

/-! ## Conversions -/

/-- A conversion that is no UTM zone, or has a parameter of another method, keeps its name and its parameters. -/
theorem m4_utm_named (c : Conversion α)
    (h : conversion_has_foreign_parameter (α := α) c = true ∨ Conversion.utm_zone (α := α) c = none) :
    wkt1_utm_named (α := α) c = c := by
  unfold wkt1_utm_named
  simp only [Id.run, pure]
  split
  · rfl
  · rename_i k
    rcases h with h | h
    · exact absurd h k
    · rw [h]

/-- The conversion between two steps gets the CRSs of its ends, and keeps its method and its parameters. -/
theorem m4_step_crss (c : Conversion α) (s t : Crs α) :
    let r := set_step_crss (α := α) c s t
    r.source = some s ∧ r.target = some t ∧ r.method = c.method ∧ r.parameters = c.parameters ∧ r.identified = c.identified :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.M4Small
