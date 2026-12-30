import ProjModel.Gen.iso19111.projstring.s03
import ProjModel.Gen.iso19111.projstring.s06
import Mathlib.Tactic

/-! # Ellipsoids, prime meridians and angles of a PROJ string, and the end of an exported pipeline -/

set_option linter.unusedVariables false

namespace ProjModel.S6ProjText

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.projstring

variable {α : Type} [Num α]

/-! ### Ellipsoids -/

private theorem s6_entry (rows : Array (String × String × α × α × Bool)) (major : α) (f : String × String × α × α × Bool → Bool)
    (hf : ∀ r, f r = true → ¬ Num.abs (major - r.2.2.1) ≥ (1.0e-10 : α) * Num.abs r.2.2.1) (r : String × String × α × α × Bool)
    (h : rows.find? f = some r) : r ∈ rows ∧ ¬ Num.abs (major - r.2.2.1) ≥ (1.0e-10 : α) * Num.abs r.2.2.1 :=
  ⟨Array.mem_of_find?_eq_some h, hf r (Array.find?_some h)⟩

/-- The name found for an ellipsoid is that of a row of the table of PROJ, whose semi-major axis is the one of the ellipsoid in metres,
to 1e-10 of it. -/
theorem s6_known_ellipsoid (e : Ellipsoid α) (n : String) (h : look_for_proj_well_known_ellps e = some n) :
    ∃ r ∈ Gen.ellipsoid.PJ_ELLPS (α := α), r.1 = n ∧
      ¬ Num.abs (e.semi_major_axis.si_value - r.2.2.1) ≥ (1.0e-10 : α) * Num.abs r.2.2.1 := by
  unfold look_for_proj_well_known_ellps at h
  dsimp only at h
  unfold well_known_ellps at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold well_known_ellps_entry at hr
  dsimp only at hr
  obtain ⟨m, k⟩ := s6_entry _ e.semi_major_axis.si_value _ (by
    intro r hr hge
    simp only [Id.run] at hr
    rw [ite_eq_left hge] at hr
    exact absurd hr Bool.false_ne_true) r hr
  exact ⟨r, m, rfl, k⟩

private theorem s6_params (e : Ellipsoid α) :
    let a := Gen.iso19111.pipeline.proj_number (α := α) e.semi_major_axis.si_value
    ellipsoid_params e = match look_for_proj_well_known_ellps e with
      | some n => #[("ellps", n)]
      | none =>
        if e.is_sphere = true then #[("R", a)]
        else if ¬ Num.eq e.inverse_flattening' (0.0 : α) ∧ e.inverse_flattening.isSome = true then
          #[("a", a), ("rf", Gen.iso19111.pipeline.proj_number (α := α) e.inverse_flattening')]
        else match e.semi_minor_axis with
          | some b => #[("a", a), ("b", Gen.iso19111.pipeline.proj_number (α := α) b.si_value)]
          | none => #[("R", a)] := by
  intro a
  have d : e.declared_inverse_flattening = e.inverse_flattening := rfl
  unfold ellipsoid_params look_for_proj_well_known_ellps
  simp only [Id.run, d]
  cases well_known_ellps (α := α) e.semi_major_axis.si_value
      (if (decide (¬ Num.eq e.inverse_flattening' (0.0 : α))) = true then some e.inverse_flattening' else none)
      (Option.map (Measure.si_value (α := α)) e.semi_minor_axis) with
  | some n => rfl
  | none =>
    cases e.is_sphere with
    | true => rfl
    | false =>
      by_cases z : Num.eq e.inverse_flattening' (0.0 : α) <;> cases e.inverse_flattening <;> cases e.semi_minor_axis <;>
        simp [z, a, pure]

/-- An ellipsoid is written by the name of the table when it has one there. Otherwise it is written by its semi-major axis in metres:
alone under `+R` for a sphere or when nothing else is known, with `+rf` when its flattening was given and is not null, and with `+b` in
the last case. The name of the table is written in no other case. -/
theorem s6_ellipsoid_proj (e : Ellipsoid α) :
    let a := Gen.iso19111.pipeline.proj_number (α := α) e.semi_major_axis.si_value
    e.export_to_proj_string = ellipsoid_proj e ∧
      ellipsoid_proj e = (match look_for_proj_well_known_ellps e with
        | some n => "+ellps=" ++ n
        | none =>
          if e.is_sphere = true then "+R=" ++ a
          else if ¬ Num.eq e.inverse_flattening' (0.0 : α) ∧ e.inverse_flattening.isSome = true then
            "+a=" ++ a ++ " +rf=" ++ Gen.iso19111.pipeline.proj_number (α := α) e.inverse_flattening'
          else match e.semi_minor_axis with
            | some b => "+a=" ++ a ++ " +b=" ++ Gen.iso19111.pipeline.proj_number (α := α) b.si_value
            | none => "+R=" ++ a) ∧
      ∀ n, look_for_proj_well_known_ellps e = some n ↔ ellipsoid_proj e = "+ellps=" ++ n := by
  intro a
  have text : ellipsoid_proj e = (match look_for_proj_well_known_ellps e with
        | some n => "+ellps=" ++ n
        | none =>
          if e.is_sphere = true then "+R=" ++ a
          else if ¬ Num.eq e.inverse_flattening' (0.0 : α) ∧ e.inverse_flattening.isSome = true then
            "+a=" ++ a ++ " +rf=" ++ Gen.iso19111.pipeline.proj_number (α := α) e.inverse_flattening'
          else match e.semi_minor_axis with
            | some b => "+a=" ++ a ++ " +b=" ++ Gen.iso19111.pipeline.proj_number (α := α) b.si_value
            | none => "+R=" ++ a) := by
    unfold ellipsoid_proj
    rw [s6_params e]
    dsimp only
    cases look_for_proj_well_known_ellps e with
    | some n => rw [← String.toList_inj]; simp [Rs.join]
    | none =>
      dsimp only
      split_ifs with h1 h2
      · rw [← String.toList_inj]; simp [Rs.join, a]
      · rw [← String.toList_inj]; simp [Rs.join, a]
      · cases e.semi_minor_axis <;> (rw [← String.toList_inj]; simp [Rs.join, a])
  refine ⟨rfl, text, fun n => ⟨fun h => by rw [text, h], fun h => ?_⟩⟩
  rw [text] at h
  have second : ∀ s t : String, ("+R=" ++ s ≠ "+ellps=" ++ t) ∧ ("+a=" ++ s ≠ "+ellps=" ++ t) := by
    intro s t
    constructor <;> intro q <;> have := congrArg String.toList q <;> simp at this
  cases k : look_for_proj_well_known_ellps e with
  | some m =>
    rw [k] at h
    have := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq, String.toList_inj] at this
    rw [this]
  | none =>
    rw [k] at h
    dsimp only at h
    split_ifs at h
    · exact absurd h (second _ _).1
    · rw [String.append_assoc, String.append_assoc] at h
      exact absurd h (second _ _).2
    · cases q : e.semi_minor_axis with
      | some b =>
        rw [q] at h
        dsimp only at h
        rw [String.append_assoc, String.append_assoc] at h
        exact absurd h (second _ _).2
      | none =>
        rw [q] at h
        exact absurd h (second _ _).1

/-! ### Prime meridians and angles -/

/-- A prime meridian is written exactly when it is not at 0: by a name of the table within 1e-10 rad of it, or by its degrees. -/
theorem s6_prime_meridian (m : PrimeMeridian α) :
    (prime_meridian_proj m = none ↔ Num.eq m.longitude'.si_value (0.0 : α)) ∧
      ∀ s, prime_meridian_proj m = some s →
        (∃ r ∈ PRIME_MERIDIANS (α := α), s = "+pm=" ++ r.1 ∧
          Num.abs (m.longitude'.si_value - Rs.toRadians r.2) < (1.0e-10 : α)) ∨
        well_known_pm_name (α := α) m.longitude'.si_value = none ∧ s = "+pm=" ++ Gen.iso19111.pipeline.proj_number (α := α)
          (m.longitude'.si_value / (UnitOfMeasure.degree (α := α)).conversion_to_si) := by
  have look : ∀ x : α, ∀ n, well_known_pm_name x = some n → ∃ r ∈ PRIME_MERIDIANS (α := α), n = r.1 ∧
      Num.abs (x - Rs.toRadians r.2) < (1.0e-10 : α) := by
    intro x n h
    unfold well_known_pm_name at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨r, Array.mem_of_find?_eq_some hr, rfl, by simpa using Array.find?_some hr⟩
  unfold prime_meridian_proj prime_meridian_params prime_meridian_radians_params
  generalize m.longitude'.si_value = x at *
  by_cases z : Num.eq x (0.0 : α)
  · simp [Id.run, z, pure]
  · cases h : well_known_pm_name x with
    | none =>
      refine ⟨by simp [Id.run, z, pure], fun s hs => .inr ⟨rfl, ?_⟩⟩
      simp only [Id.run, z, ite_false] at hs
      cases hs
      rfl
    | some n =>
      refine ⟨by simp [Id.run, z, pure], fun s hs => .inl ?_⟩
      simp only [Id.run, z, ite_false] at hs
      cases hs
      obtain ⟨r, hr, rfl, k⟩ := look x n h
      exact ⟨r, hr, rfl, k⟩

/-- The unit of the angles of a geographic CRS has a text exactly when it has an axis whose unit is not written `rad`, and this text is
the one of its first axis. -/
theorem s6_angular_text (g : GeographicCRS α) :
    (∀ t, angular_text g = some t ↔ ∃ a, g.coordinate_system'.axes'[0]? = some a ∧ transform_export.unit_text (α := α) a.unit' = t ∧ t ≠ "rad") ∧
      (angular_text g = none ↔ ∀ a, g.coordinate_system'.axes'[0]? = some a → transform_export.unit_text (α := α) a.unit' = "rad") := by
  unfold angular_text Rs.getO
  rw [show (0 : Int).toNat = 0 from rfl]
  cases g.coordinate_system'.axes'[0]? with
  | none => simp
  | some a =>
    by_cases h : transform_export.unit_text (α := α) a.unit' = "rad"
    · refine ⟨fun t => ?_, ?_⟩
      · simp only [Option.bind_eq_bind, Option.bind_some, h]
        constructor
        · intro k; simp at k
        · rintro ⟨b, hb, rfl, k⟩; cases hb; exact absurd h k
      · simp [h]
    · refine ⟨fun t => ?_, ?_⟩
      · simp only [Option.bind_eq_bind, Option.bind_some, ne_eq, h, not_false_eq_true, decide_true, ite_true]
        constructor
        · intro k; cases k; exact ⟨a, rfl, rfl, h⟩
        · rintro ⟨b, hb, rfl, k⟩; cases hb; rfl
      · simp [h]

/-! ### The end of an exported pipeline -/

private theorem s6_ok_bind {ε β γ : Type} (a : β) (f : β → Except ε γ) : ((Except.ok a : Except ε β) >>= f) = f a := rfl

private theorem s6_error_bind {ε β γ : Type} (e : ε) (f : β → Except ε γ) : ((Except.error e : Except ε β) >>= f) = .error e := rfl

/-- The words of an exported CRS that go into a pipeline: neither `+type=crs` nor `+no_defs`, and `+units=m` only for a geocentric one. -/
def s6_kept (geocentric : Prop) (text : String) (l : List String) : Prop :=
  l.Sublist (Rs.words text).toList ∧ ∀ w ∈ (Rs.words text).toList, w ∈ l ↔ w ≠ "+type=crs" ∧ w ≠ "+no_defs" ∧ (w = "+units=m" → geocentric)

/-- The last step: over a geographic CRS, its angles from radians to their unit, then its axes. -/
def s6_close (crs : Crs α) (f : pipeline.PipelineFormatter) : Except FactoryError pipeline.PipelineFormatter :=
  match geographic_of (base_of crs) with
  | some g => Except.map (fun angular => f.ingest_proj_string (α := α) (angular.finish (α := α) .Single))
      (transform_export.angular_unit_and_axis_swap g.coordinate_system'.axes' default)
  | none => .ok f

/-- A geocentric CRS, or a bound one over it. -/
def s6_geocentric (crs : Crs α) : Prop := ∃ g, base_of crs = .Geodetic (.Geocentric g)

/-- What the axes of the CRS add: a projected one with the north first has its axes swapped. -/
def s6_swapped (crs : Crs α) (f : pipeline.PipelineFormatter) : pipeline.PipelineFormatter :=
  match crs with
  | .Projected p => if has_north_east_axes p = true then (f.add_step (α := α) "axisswap").add_param (α := α) "order" "2,1" else f
  | _ => f

private theorem s6_close_eq (crs : Crs α) (f : pipeline.PipelineFormatter) :
    (match geographic_of (base_of crs) with
      | some g => (transform_export.angular_unit_and_axis_swap g.coordinate_system'.axes' default) >>= fun angular =>
          (.ok (f.ingest_proj_string (α := α) (angular.finish (α := α) .Single)) : Except FactoryError pipeline.PipelineFormatter)
      | none => .ok f) = s6_close crs f := by
  unfold s6_close
  cases geographic_of (base_of crs) with
  | none => rfl
  | some g => dsimp only; cases transform_export.angular_unit_and_axis_swap g.coordinate_system'.axes' default <;> rfl

private theorem s6_keeps (geo : Bool) (P : Prop) (h : geo = true ↔ P) (text : String) :
    s6_kept P text (((Rs.words text).filter fun token => (!(match token with | "+type=crs" | "+no_defs" => true | _ => false)) &&
      (geo || decide (token ≠ "+units=m"))).toList) := by
  rw [Array.toList_filter]
  refine ⟨List.filter_sublist, fun w hw => ?_⟩
  rw [List.mem_filter]
  simp only [hw, true_and, Bool.and_eq_true, Bool.or_eq_true, h, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨fun e => ?_, fun e => ?_, fun e => b.resolve_right fun k => k e⟩ <;> subst e <;> simp at a
  · rintro ⟨a, b, c⟩
    refine ⟨?_, ?_⟩
    · split <;> simp_all
    · by_cases e : w = "+units=m"
      · exact .inl (c e)
      · exact .inr e

/-- The end of a pipeline that arrives in a CRS. A CRS that holds its own PROJ string has this string added to the pipeline. Any other
one has its export added, without the words of a CRS and the metre of a CRS that is not geocentric, or it is refused with the error of this
export; a projected one with the north first then swaps its axes. Over a geographic CRS the angles come last, and a geographic CRS
with no axis is refused. -/
theorem s6_extension_end (crs : Crs α) (f : pipeline.PipelineFormatter) :
    let legacy : ProjExtras α := { (default : ProjExtras α) with legacy_crs_to_crs := true }
    (∀ text, proj_extension crs = some text → write_proj_extension_end crs f = s6_close crs (f.ingest_proj_string (α := α) text)) ∧
      (proj_extension crs = none → ∀ e, crs.export_with legacy = .error e → write_proj_extension_end crs f = .error e) ∧
      (proj_extension crs = none → ∀ text, crs.export_with legacy = .ok text → ∃ l, s6_kept (s6_geocentric crs) text l ∧
        write_proj_extension_end crs f = s6_close crs (s6_swapped crs (f.ingest_proj_string (α := α) (Rs.join l.toArray " ")))) ∧
      ∀ g h, geographic_of (base_of crs) = some g → g.coordinate_system'.axes' = #[] →
        s6_close crs h = .error (.Format "a geographic CRS has no axis") := by
  intro legacy
  refine ⟨fun text h => ?_, fun h e k => ?_, fun h text k => ?_, fun g h hg ha => ?_⟩
  · unfold write_proj_extension_end
    rw [← s6_close_eq]
    simp only [h]
    cases geographic_of (base_of crs) <;> rfl
  · unfold write_proj_extension_end
    simp only [h, legacy] at k ⊢
    rw [k]
    rfl
  · refine ⟨_, s6_keeps (match base_of crs with | .Geodetic (.Geocentric _) => true | _ => false) _ ?_ text, ?_⟩
    · unfold s6_geocentric
      split <;> simp_all
    · unfold write_proj_extension_end
      rw [← s6_close_eq]
      simp only [h, legacy] at k ⊢
      rw [k]
      simp only [s6_ok_bind, Array.toArray_toList]
      unfold s6_swapped
      cases crs with
      | Projected p =>
        dsimp only
        by_cases q : has_north_east_axes p = true
        · simp only [q, ite_true]
          cases geographic_of (base_of (Crs.Projected p)) <;> rfl
        · simp only [q]
          cases geographic_of (base_of (Crs.Projected p)) <;> rfl
      | _ => dsimp only; generalize geographic_of (α := α) (base_of _) = q; cases q <;> rfl
  · unfold s6_close
    rw [hg]
    dsimp only
    rw [ha]
    rfl

end ProjModel.S6ProjText
