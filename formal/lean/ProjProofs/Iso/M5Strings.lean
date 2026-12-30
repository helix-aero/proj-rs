import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s03

/-! # `iso19111::projstring`: the text written from tokens, axes, meridians and names -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- A loop that pushes `g x` for some of the items gives these, in order, after what it started with. -/
private theorem m5_loop {ι β : Type} (l : List ι) (g : ι → Option β) (f : ι → Array β → Id (ForInStep (Array β)))
    (hf : ∀ x s, f x s = ForInStep.yield (match g x with | none => s | some y => s.push y)) (s : Array β) :
    (forIn l s f : Id (Array β)) = s ++ (l.filterMap g).toArray := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, hf, List.filterMap_cons]
    show forIn l (match g a with | none => s | some y => s.push y) f = _
    rw [ih]
    cases g a <;> simp

/-- `+key` or `+key=value`, the way a token is written back. -/
def m5_written (t : String × String) : String := if t.2.isEmpty then "+" ++ t.1 else "+" ++ t.1 ++ "=" ++ t.2

/-- `cleaned_proj_string` writes every token back in its order, but the flags without a value that PROJ does not know. -/
theorem m5_cleaned (tokens : Array (String × String)) :
    cleaned_proj_string (α := α) tokens = Rs.join (((tokens.toList.filter fun t =>
      !(t.2.isEmpty && !(KNOWN_PROJ_FLAGS (α := α)).contains t.1)).map m5_written).toArray) " " := by
  unfold cleaned_proj_string
  simp only [Id.run, ← Array.forIn_toList]
  refine congrArg (fun a => Rs.join a " ") ?_
  refine (m5_loop tokens.toList (fun t => if t.2.isEmpty ∧ ¬ (KNOWN_PROJ_FLAGS (α := α)).contains t.1 = true then none else
    some (m5_written t)) _ (fun x s => ?_) #[]).trans ?_
  · obtain ⟨k, v⟩ := x
    unfold m5_written
    dsimp only
    generalize (KNOWN_PROJ_FLAGS (α := α)).contains k = c
    generalize v.isEmpty = e
    cases c <;> cases e <;> rfl
  · rw [Array.empty_append]
    congr 1
    generalize tokens.toList = l
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.filterMap_cons, List.filter_cons, ih]
      generalize (KNOWN_PROJ_FLAGS (α := α)).contains t.1 = c
      generalize t.2.isEmpty = e
      cases c <;> cases e <;> rfl

/-- The operation of a CRS string keeps `+proj` and the tokens that are not about the datum, the units or the CRS, `+proj`
first, and writes them all. -/
theorem m5_operation_body (tokens : Array (String × String)) :
    operation_body (α := α) tokens = Rs.join ((((proj_first (α := α) tokens).toList.filter fun t =>
      decide (t.1 = "proj") || !((PROJ_BASED_SKIP (α := α)).contains t.1 || decide (t.1 = "pm"))).map m5_written).toArray) " " := by
  unfold operation_body
  simp only [Id.run, ← Array.forIn_toList]
  refine congrArg (fun a => Rs.join a " ") ?_
  refine (m5_loop (proj_first (α := α) tokens).toList (fun t => if t.1 ≠ "proj" ∧
    ((PROJ_BASED_SKIP (α := α)).contains t.1 = true ∨ t.1 = "pm") then none else some (m5_written t)) _
    (fun x s => ?_) #[]).trans ?_
  · obtain ⟨k, v⟩ := x
    unfold m5_written
    dsimp only
    generalize (PROJ_BASED_SKIP (α := α)).contains k = c
    generalize v.isEmpty = e
    by_cases h0 : k = "proj" <;> by_cases h1 : k = "pm" <;> cases c <;> cases e <;> simp [h0, h1, pure]
  · rw [Array.empty_append]
    congr 1
    generalize (proj_first (α := α) tokens).toList = l
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.filterMap_cons, List.filter_cons, ih]
      generalize (PROJ_BASED_SKIP (α := α)).contains t.1 = c
      by_cases h0 : t.1 = "proj" <;> by_cases h1 : t.1 = "pm" <;> cases c <;> simp [h0, h1]

/-- The axes written `wnu`, `wsu`, `esu`, `nwu`, `swu` or `seu`: only pairs that a plain east-north or north-east pair does
not describe. -/
theorem m5_reversed_axes (axes : Array (Axis α)) (t : String) (h : reversed_axes axes = some t) :
    2 ≤ axes.size ∧ t ∈ ["wnu", "wsu", "esu", "nwu", "swu", "seu"] ∧
    ¬ ((Rs.idx axes 0).direction = "east" ∧ (Rs.idx axes 1).direction = "north") ∧
    ¬ ((Rs.idx axes 0).direction = "north" ∧ (Rs.idx axes 1).direction = "east") := by
  unfold reversed_axes at h
  simp only [id_run, id_pure, id_bind, Axis.direction'] at h
  by_cases s : 2 ≤ axes.size
  · simp only [s, not_true, ite_false] at h
    refine ⟨s, ?_⟩
    revert h
    generalize (Rs.idx axes 0).direction = d
    generalize (Rs.idx axes 1).direction = e
    intro h
    split at h <;> simp_all
  · simp [s] at h

/-- `+order` of two axes is left out exactly for the pairs that need none, east then north, and for those with an axis that
is not horizontal. -/
theorem m5_axis_order_text (axes : Array (Axis α)) (h : 2 ≤ axes.size) :
    axis_order_text axes = none ↔
      ((Rs.idx axes 0).direction = "east" ∧ (Rs.idx axes 1).direction = "north") ∨
      axis_slot (α := α) (Rs.idx axes 0).direction = none ∨ axis_slot (α := α) (Rs.idx axes 1).direction = none := by
  unfold axis_order_text
  have h' : ¬ (Int.ofNat axes.size < 2) := by simp; omega
  simp only [h', ite_false, Axis.direction', pure, bind]
  generalize (Rs.idx axes 0).direction = d
  generalize (Rs.idx axes 1).direction = e
  unfold axis_slot
  split <;> split <;> simp_all

/-- The first EPSG identifier gives the code; without one there is no code. -/
theorem m5_epsg_code (ids : Array Identifier) (c : String) (h : epsg_code (α := α) ids = some c) :
    ∃ i ∈ ids, i.code_space = "EPSG" ∧ i.code = c := by
  unfold epsg_code at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨i, h1, h2⟩ := h
  have h3 := Array.find?_some h1
  exact ⟨i, Array.mem_of_find?_eq_some h1, of_decide_eq_true h3, h2⟩

/-- The meridian of a geographic CRS is that of its datum when it has one, even with an ensemble. -/
theorem m5_meridian_of (g : GeographicCRS α) (f : GeodeticReferenceFrame α) (h : g.datum = some f) :
    meridian_of g = some f.prime_meridian ∧ ellipsoid_of g = some f.ellipsoid := by
  unfold meridian_of ellipsoid_of GeographicCRS.datum'
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Without a meridian of their own two CRS are on Greenwich: the comparison of the meridians is reflexive and symmetric. -/
theorem m5_same_meridian_angle (a b : GeographicCRS ℝ) :
    same_meridian_angle a a = true ∧ same_meridian_angle a b = same_meridian_angle b a := by
  unfold same_meridian_angle
  constructor
  · simp [Num.abs]; norm_num
  · simp [Num.abs, abs_sub_comm]

/-- Same ellipsoid and same meridian, to 1e-6 m, 1e-8 of inverse flattening and 1e-12 rad: reflexive and symmetric. -/
theorem m5_same_ellipsoid_and_meridian (a b : GeodeticReferenceFrame ℝ) :
    same_ellipsoid_and_meridian a a = true ∧ same_ellipsoid_and_meridian a b = same_ellipsoid_and_meridian b a := by
  unfold same_ellipsoid_and_meridian
  constructor
  · simp [Num.abs]; norm_num
  · simp [Num.abs, abs_sub_comm]

/-- The PROJ string kept with a CRS is the one of its base, through one bound CRS; two CRS have one when either has. -/
theorem m5_proj_extension (b : BoundCRS α) (g : GeographicCRS α) (p : ProjectedCRS α) (v : VerticalCRS α) :
    proj_extension (.Bound b) = (match b.source with | .Bound _ => none | c => proj_extension c) ∧
    proj_extension (.Geographic g) = g.identified.extension_proj4 ∧
    proj_extension (.Projected p) = p.identified.extension_proj4 ∧ proj_extension (.Vertical v) = none ∧
    ∀ s t : Crs α, has_proj_extension s t = has_proj_extension t s := by
  refine ⟨?_, rfl, rfl, rfl, fun s t => Bool.or_comm _ _⟩
  unfold proj_extension base_of
  cases e : b.source with
  | Geodetic g => cases g <;> simp only [e]
  | Bound g => simp only [e]; rfl
  | _ => simp only [e]

/-- `ProjKind::of`: a geographic or spherical CRS is geographic, a geocentric one geocentric, a projected one is known by
whether a method of the tables has its `+proj` name; a vertical, compound or bound CRS has no kind. -/
theorem m5_kind_of (proj : String) (g : GeographicCRS α) (c : GeocentricCRS α) (s : SphericalGeodeticCRS α) (p : ProjectedCRS α)
    (v : VerticalCRS α) (k : CompoundCRS α) (b : BoundCRS α) :
    ProjKind.of (.Geographic g) proj = some .Geographic ∧ ProjKind.of (.Geodetic (.Spherical s)) proj = some .Geographic ∧
    ProjKind.of (.Geodetic (.Geocentric c)) proj = some .Geocentric ∧
    ProjKind.of (.Projected p) proj = some (.Projected (named_methods (α := α) proj).isEmpty) ∧
    ProjKind.of (.Vertical v) proj = none ∧ ProjKind.of (.Compound k) proj = none ∧ ProjKind.of (.Bound b) proj = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `etmerc` and `utm` have the methods of `tmerc`, `somerc` those of `omerc`; every method listed has that name. -/
theorem m5_named_methods :
    named_methods (α := α) "etmerc" = named_methods (α := α) "tmerc" ∧ named_methods (α := α) "utm" = named_methods (α := α) "tmerc" ∧
    named_methods (α := α) "somerc" = named_methods (α := α) "omerc" := ⟨rfl, rfl, rfl⟩

/-- The string is kept in the remarks once: writing it twice leaves the remarks of the first time, when they are found there,
and the string kept as the PROJ extension is the last one written. -/
theorem m5_extend_identified (i : Identified α) (bare : String) :
    (extend_identified i bare).extension_proj4 = some bare ∧ (extend_identified i bare).name = i.name ∧
    (extend_identified i bare).identifiers = i.identifiers ∧
    (Rs.contains i.remarks (Rs.pStr "PROJ CRS string: ") = true → (extend_identified i bare).remarks = i.remarks) := by
  unfold extend_identified
  simp only [Id.run, pure, bind]
  by_cases h : Rs.contains i.remarks (Rs.pStr "PROJ CRS string: ") = true <;> simp [h]

/-- Attaching the PROJ string changes neither the kind of a CRS nor its axes, its base or its conversion, and leaves alone
what is not projected, geographic or geodetic. -/
theorem m5_attach (proj : String) (tokens : Array (String × String)) (g : GeographicCRS α) (p : ProjectedCRS α)
    (v : VerticalCRS α) (k : CompoundCRS α) (b : BoundCRS α) :
    (∃ i, attach_proj_extension (.Geographic g) proj tokens = .Geographic { g with identified := i } ∧ i.name = g.identified.name) ∧
    (∃ i, attach_proj_extension (.Projected p) proj tokens = .Projected { p with identified := i } ∧ i.name = p.identified.name) ∧
    attach_proj_extension (.Vertical v) proj tokens = .Vertical v ∧
    attach_proj_extension (.Compound k) proj tokens = .Compound k ∧ attach_proj_extension (.Bound b) proj tokens = .Bound b :=
  ⟨⟨_, rfl, (m5_extend_identified _ _).2.1⟩, ⟨_, rfl, (m5_extend_identified _ _).2.1⟩, rfl, rfl, rfl⟩

/-- A CRS that has a kind but no PROJ string of its own is never kept with one: only geographic, geocentric and projected. -/
theorem m5_keeps_kind (crs : Crs α) (proj : String) (tokens : Array (String × String))
    (h : keeps_proj_string crs proj tokens = true) : ∃ k, ProjKind.of crs proj = some k := by
  unfold keeps_proj_string at h
  cases e : ProjKind.of crs proj with
  | none => simp [e, Id.run, pure] at h
  | some k => exact ⟨k, rfl⟩

end ProjModel.Gen.iso19111.projstring
