import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.projstring.s03

/-! # `iso19111::projstring`: the clauses of a PROJ string, one by one -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- Without a meridian the CRS is on Greenwich; one that is there is kept. -/
theorem m5_meridian_or_greenwich (m : PrimeMeridian α) :
    meridian_or_greenwich (some m) = m ∧ meridian_or_greenwich (none : Option (PrimeMeridian α)) = PrimeMeridian.greenwich := ⟨rfl, rfl⟩

/-- A number is read or refused with the message given, and with no other. -/
theorem m5_parse_proj_number (t m : String) :
    (∀ v, (Rs.parseF t : Except Unit α) = .ok v → parse_proj_number t m = .ok v) ∧
    ((Rs.parseF t : Except Unit α) = .error () → parse_proj_number (α := α) t m = .error (.Invalid m)) := by
  unfold parse_proj_number
  constructor
  · intro v h; rw [h]; rfl
  · intro h; rw [h]; rfl

/-- The value of a parameter of a step is the first of that name; without any it is empty. -/
theorem m5_step_value (s : PipeStep) (k v : String) (h : step_value (α := α) s k = v) (hv : v ≠ "") : (k, v) ∈ s.params := by
  unfold step_value at h
  cases e : s.params.find? (fun x => decide (x.1 = k)) with
  | none => 
    have e' : (s.params.find? fun ((name, _) : String × String) => decide (name = k)) = none := e
    rw [e'] at h; exact absurd h.symm hv
  | some p =>
    have e' : (s.params.find? fun ((name, _) : String × String) => decide (name = k)) = some p := e
    rw [e'] at h
    have a := Array.mem_of_find?_eq_some e
    have b := of_decide_eq_true (Array.find?_some (p := fun x : String × String => decide (x.1 = k)) e)
    obtain ⟨x, y⟩ := p
    cases h; cases b; exact a

/-- An error is written with its number, and with the name and the detail when there is one. -/
theorem m5_with_code (c : Int) (n d : String) : ∃ l, with_code (α := α) c n d =
    if d.isEmpty = true then "Error " ++ toString c ++ " (" ++ l ++ ")" else
      "Error " ++ toString c ++ " (" ++ l ++ "): " ++ n ++ ": " ++ d := ⟨_, rfl⟩

/-- The unit step of degrees to radians: exactly the parameters `+proj=unitconvert +xy_in=deg +xy_out=rad`, whatever their order. -/
theorem m5_degree_radian (s : Array (String × String)) (h : is_degree_radian_convert (α := α) s = true) :
    token (α := α) s "proj" = "unitconvert" ∧ token (α := α) s "xy_in" = "deg" ∧ token (α := α) s "xy_out" = "rad" ∧
    ∀ p ∈ s, p.1 ∈ ["proj", "xy_in", "xy_out"] := by
  unfold is_degree_radian_convert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  intro p hp
  have := Array.all_eq_true_iff_forall_mem.mp h4 p hp
  obtain ⟨k, v⟩ := p
  dsimp only at this
  split at this <;> simp_all

/-- The axis step of a south-west grid: `+proj=axisswap +order=-2,-1` and nothing else. -/
theorem m5_south_west (s : Array (String × String)) (h : is_south_west_swap (α := α) s = true) :
    token (α := α) s "proj" = "axisswap" ∧ token (α := α) s "order" = "-2,-1" ∧ ∀ p ∈ s, p.1 ∈ ["proj", "order"] := by
  unfold is_south_west_swap at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  refine ⟨h1, h2, ?_⟩
  intro p hp
  have := Array.all_eq_true_iff_forall_mem.mp h4 p hp
  obtain ⟨k, v⟩ := p
  dsimp only at this
  split at this <;> simp_all

/-- Without a pole rotation of `ob_tran` on longitudes and latitudes the method is not one of a rotated geographic CRS. -/
theorem m5_geographic_ob_tran :
    geographic_ob_tran (α := α) "PROJ ob_tran o_proj=longlat" = true ∧ geographic_ob_tran (α := α) "PROJ ob_tran o_proj=latlon" = true ∧
    geographic_ob_tran (α := α) "PROJ ob_tran o_proj=merc" = false ∧ geographic_ob_tran (α := α) "" = false := by
  unfold geographic_ob_tran; decide +kernel

/-- The title of a definition is the only thing that is quoted: any other definition is left as it is. -/
theorem m5_quote_title (d : String) (h : Rs.stripPrefix d (Rs.pStr "+title=") = none) : quote_title (α := α) d = d := by
  unfold quote_title
  rw [h]; rfl

/-- The frame of an ensemble is its first geodetic member; an ensemble of vertical datums has none. -/
theorem m5_geodetic_member (e : DatumEnsemble α) (f : GeodeticReferenceFrame α) (h : geodetic_member e = some f) :
    .Geodetic f ∈ e.members := by
  unfold geodetic_member at h
  obtain ⟨l, p, r, e', h1, _⟩ := Array.findSome?_eq_some_iff.mp h
  have m : p ∈ e.members := by
    have : e.members = l.push p ++ r := e'
    rw [this]; simp
  cases p with
  | Geodetic g => cases h1; exact m
  | _ => cases h1

/-- A spherical CRS leaves out `+proj=geoc` only on a sphere, on a meridian that needs no `+pm`. -/
theorem m5_omits_geoc (s : SphericalGeodeticCRS α) (h : spherical_omits_geoc s = true) :
    ∃ f, s.datum = some f ∧ f.ellipsoid.is_sphere = true ∧ prime_meridian_params f.prime_meridian = none := by
  unfold spherical_omits_geoc at h
  cases e : s.datum with
  | none => rw [e] at h; cases h
  | some f =>
    rw [e] at h
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨f, rfl, h.1, h.2⟩

/-- `+ellps` or `+a +b` are added after a space, and nothing is when the CRS has no ellipsoid; the same for `+pm`. -/
theorem m5_append (p : String) (g : GeographicCRS α) :
    append_ellipsoid p g = (match g.ellipsoid with | some e => p.push ' ' ++ ellipsoid_proj e | none => p) ∧
    append_meridian p g = (match (meridian_of g).bind prime_meridian_proj with | some c => p.push ' ' ++ c | none => p) := by
  unfold append_ellipsoid append_meridian
  constructor
  · cases g.ellipsoid <;> rfl
  · cases (meridian_of g).bind prime_meridian_proj <;> rfl

/-- The meridian of the base is written only when the source is on another one: never between a CRS and itself. -/
theorem m5_append_both (p : String) (g h : GeographicCRS ℝ) :
    append_ellipsoid_and_meridian p g g = append_ellipsoid p g ∧
    (same_meridian_angle g h = false → append_ellipsoid_and_meridian p g h = append_meridian (append_ellipsoid p h) h) := by
  unfold append_ellipsoid_and_meridian
  constructor
  · have r : same_meridian_angle g g = true := by
      unfold same_meridian_angle
      simp [Num.abs]; norm_num
    simp only [r, not_true, ite_false]; rfl
  · intro e
    simp only [e, Bool.false_eq_true, not_false_iff, ite_true]; rfl

/-- A projected CRS in metres, heights included, has no unit step; one without axis has none either. -/
theorem m5_projected_unit (p : ProjectedCRS ℝ) (a b : Axis ℝ) (h : p.coordinate_system.axes = #[a, b])
    (k : a.unit.kind = .Linear) (m : a.unit.conversion_to_si = 1) : projected_unit_step p = none := by
  unfold projected_unit_step
  have h' : (p.coordinate_system').axes' = #[a, b] := h
  have z : (Num.abs (a.unit.conversion_to_si - (1.0 : ℝ))) ≤ (1.0e-10 : ℝ) := by
    show |a.unit.conversion_to_si - 1.0| ≤ (1.0e-10 : ℝ)
    rw [m]; norm_num
  have k' : a.unit'.kind' = .Linear := k
  have z' : (Num.abs (a.unit'.conversion_to_si - (1.0 : ℝ))) ≤ (1.0e-10 : ℝ) := z
  have g0 : Rs.getO #[a, b] 0 = some a := rfl
  have g2 : Rs.getO #[a, b] 2 = none := rfl
  simp only [h', g0, g2, Option.bind_eq_bind, Option.bind_some, Option.map_none, Option.getD_none, k', z', decide_true, Bool.and_self,
    and_self, ite_true]

/-- North then east, on two axes, is what `has_north_east_axes` says, and nothing else. -/
theorem m5_north_east (p : ProjectedCRS α) :
    has_north_east_axes p = true ↔ p.coordinate_system.axes.size = 2 ∧ (Rs.idx p.coordinate_system.axes 0).direction = "north" ∧
      (Rs.idx p.coordinate_system.axes 1).direction = "east" := by
  unfold has_north_east_axes
  dsimp only
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

/-- The extension of a CRS is written with one `+type=crs`, at the end; an extension that is only that is none. -/
theorem m5_extension_proj (i : Identified α) (t : String) (h : extension_proj i = some t) :
    ∃ e, i.extension_proj4 = some e ∧ t = Rs.replace e (Rs.pStr " +type=crs") "" ++ " +type=crs" := by
  unfold extension_proj at h
  cases e : i.extension_proj4 with
  | none => rw [e] at h; cases h
  | some x =>
    rw [e] at h
    refine ⟨x, rfl, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · cases h

/-- A method written by one more word than its `+proj` is chosen by that word: a flag that is there, or a key with that value. -/
theorem m5_aux_selects (m : parammap.MethodMap) (tokens : Array (String × String)) :
    (m.proj_aux = none → aux_selects (α := α) m tokens = false) ∧
    (∀ a k v, m.proj_aux = some a → Rs.splitOnce a (Rs.pChar '=') = some (k, v) →
      (aux_selects (α := α) m tokens = true ↔ param_token (α := α) tokens k = some v)) := by
  unfold aux_selects
  constructor
  · intro h; rw [h]
  · intro a k v h h'; rw [h]; dsimp only; rw [h']; exact decide_eq_true_iff

/-- The token of a datum comes from the datum, then from the ensemble; the datum wins. -/
theorem m5_datum_token (g : GeographicCRS α) (f : GeodeticReferenceFrame α) (t : String) (h : g.datum = some f)
    (k : datum_code_token f = some t) : datum_token g = some t := by
  unfold datum_token GeographicCRS.datum'
  rw [h, Option.bind_some, k]
  rfl

/-- The number after `+lat_0=` is an angle only when it is read to its end. -/
theorem m5_angular_value (t : String) (d : α) (h : angular_value t = some d) :
    ∃ r, dms.dmstor_with_end (Rs.bytes t) = (r, Rs.slen t) ∧ d = Rs.toDegrees r := by
  unfold angular_value at h
  rcases e : dms.dmstor_with_end (α := α) (Rs.bytes t) with ⟨r, n⟩
  rw [e] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  split_ifs at h with c
  cases h
  exact ⟨r, by rw [c.2], rfl⟩

/-- A trailing axis step has the order of the axes, except after EPSG 9826 and 9828, whose projection already turns its own axes west: there it is `2,1`, and only when the
second axis of the CRS is the west one. -/
theorem m5_trailing (p : ProjectedCRS α) (t : String) (h : trailing_axis_order p = some t) :
    axes_order p.coordinate_system.axes = some t ∨
      t = "2,1" ∧ ∃ axis, Rs.getO p.coordinate_system.axes 1 = some axis ∧ axis.direction = "west" := by
  unfold trailing_axis_order at h
  dsimp only at h
  split at h
  · rename_i method _
    right
    generalize hw : Rs.getO _ (1 : Int) = o at h
    cases o with
    | none => simp at h
    | some axis =>
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      split_ifs at h with c
      cases h
      refine ⟨rfl, axis, hw, ?_⟩
      simp at c
      exact c.2
  · exact Or.inl h

end ProjModel.Gen.iso19111.projstring
