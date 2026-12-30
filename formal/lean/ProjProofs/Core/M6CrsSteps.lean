import ProjProofs.LemmasC
import ProjModel.Gen.crs.s08

/-! # `crs`: the keys, the numbers and the choice of the steps

The answers of the database are not in the model: a statement here holds for every answer. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6CrsSteps

open Gen.crs LotC

variable {α : Type} [Num α]

/-! ## Numbers and keys -/

/-- A zero is not written; any other value adds one word at the end. -/
theorem m6_push_num (l : Array String) (k : String) (v : α) :
    (Num.eq v (0.0 : α) → push_num l k v = l) ∧ (¬ Num.eq v (0.0 : α) → push_num l k v = l.push ("+" ++ k ++ "=" ++ format_f64 v)) := by
  unfold push_num
  constructor
  · intro h; simp only [id_run, id_pure]; rw [ite_eq_right (not_not.2 h)]
  · intro h; simp only [id_run, id_pure]; rw [ite_eq_left h]

/-- A length without a factor is refused, a scale without one is already a scale; with a factor both are multiplied. -/
theorem m6_to_metres_scale (v f : α) :
    to_metres v (some f) = .ok (v * f) ∧ (∃ e, to_metres v none = .error e) ∧
      (¬ Num.abs (f - (1.0 : α)) < (1.0e-12 : α) → to_scale v (some f) = .ok (v * f)) ∧
      (Num.abs (f - (1.0 : α)) < (1.0e-12 : α) → to_scale v (some f) = .ok v) ∧ (∀ c, ∃ r, to_scale v c = .ok r) := by
  refine ⟨rfl, ⟨_, rfl⟩, fun h => ?_, fun h => ?_, fun c => ?_⟩
  · unfold to_scale; simp only [Option.getD_some]; rw [ite_eq_right h]
  · unfold to_scale; simp only [Option.getD_some]; rw [ite_eq_left h]
  · unfold to_scale; dsimp only; split <;> exact ⟨_, rfl⟩

/-- The figure of the Earth in a step: the inverse flattening when it is positive, else the small axis, else a sphere. -/
theorem m6_ellipsoid_clause (e : Earth α) :
    (∀ rf, e.rf = some rf → rf > (0.0 : α) → ellipsoid_clause e = "+a=" ++ format_f64 e.a ++ " +rf=" ++ format_f64 rf) ∧
    ((e.rf = none ∨ ∃ rf, e.rf = some rf ∧ ¬ rf > (0.0 : α)) → ellipsoid_clause e = "+a=" ++ format_f64 e.a ++ " +b=" ++ format_f64 (e.b.getD e.a)) := by
  constructor
  · intro rf h h2
    unfold ellipsoid_clause
    rw [h, Option.filter_some, ite_eq_left (by simpa using h2)]
  · intro h
    have : e.rf.filter (fun rf => decide (rf > (0.0 : α))) = none := by
      rcases h with h | ⟨rf, h, h2⟩
      · rw [h]; rfl
      · rw [h, Option.filter_some, ite_eq_right (by simpa using h2)]
    unfold ellipsoid_clause
    rw [this]
    cases e.b <;> rfl

/-- The word of the parameters most used, for every method: the false origin, the scale and the second parallel always have
the same; the latitude of the origin, the first parallel, the longitude and the azimuth have another one for the methods
listed. -/
theorem m6_param_use (m : Int) :
    param_use (α := α) m 8806 = .Key "x_0" ∧ param_use (α := α) m 8807 = .Key "y_0" ∧ param_use (α := α) m 8802 = .Key "lon_0" ∧
      param_use (α := α) m 8805 = .Key "k_0" ∧ param_use (α := α) m 8824 = .Key "lat_2" ∧
      param_use (α := α) m 8801 = .Key (if m = 9827 then "lat_1" else "lat_0") ∧
      param_use (α := α) m 8823 = .Key (if m = 9834 ∨ m = 9835 ∨ m = 1028 ∨ m = 1029 ∨ m = 9805 then "lat_ts" else "lat_1") ∧
      param_use (α := α) m 8812 = .Key (if m = 9812 ∨ m = 9815 then "lonc" else "lon_0") ∧
      param_use (α := α) m 8813 = .Key (if m = 9813 then "azi" else "alpha") := by
  unfold param_use
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [id_run, id_pure] <;> split <;> simp_all

/-- Only one projection is computed on a sphere of the size of the Earth: the one of the web maps; its code is 1024. -/
theorem m6_method_spec_sphere (m : Int) (s : MethodSpec) (h : method_spec (α := α) m = some s) : s.sphere_radius = true ↔ m = 1024 := by
  unfold method_spec at h
  simp only [id_run, id_pure] at h
  split at h <;> first
    | (cases h; done)
    | (have h := Option.some.inj h; subst h; simp)

/-- A list of datums asks for two values each, put after those there; an empty list gives a condition that is never true. -/
theorem m6_datum_predicate (a : String) (l : Array (String × String)) (b : Array String) :
    (datum_predicate (α := α) a l b).2.size = b.size + 2 * l.size ∧ datum_predicate (α := α) a #[] b = ("0", b) := by
  refine ⟨?_, rfl⟩
  unfold datum_predicate
  simp only [id_run, id_pure, id_bind]
  have key : ∀ s : Array String × Array String, (if s.2.isEmpty = true then ("0", s.1) else (Rs.join s.2 " OR ", s.1)).2 = s.1 := by
    intro s; split <;> rfl
  have key' : ∀ s : Array String × Array String, (if s.1.isEmpty = true then ("0", s.2) else (Rs.join s.1 " OR ", s.2)).2 = s.2 := by
    intro s; split <;> rfl
  first | rw [key] | rw [key']
  first
    | (refine array_inv _ _ _ (fun i (s : Array String × Array String) => s.1.size = b.size + 2 * i) (fun s => s.1.size = b.size + 2 * l.size) rfl (fun _ h => h) ?_
       intro i hi s hs
       exact .inr ⟨_, rfl, by simp [hs]; omega⟩)
    | (refine array_inv _ _ _ (fun i (s : Array String × Array String) => s.2.size = b.size + 2 * i) (fun s => s.2.size = b.size + 2 * l.size) rfl (fun _ h => h) ?_
       intro i hi s hs
       exact .inr ⟨_, rfl, by simp [hs]; omega⟩)

/-! ## The choice of the steps -/

/-- Heights above the same surface ask for nothing; heights above two surfaces ask for a grid between them, which is
refused; two CRS without a vertical one ask for nothing. -/
theorem m6_vertical_step (c : Gen.outside.Connection α) (s d : Bound α) :
    (∀ a k, s.height = .Vertical a k → d.height = .Vertical a k → vertical_step c s d = .ok none) ∧
    (∀ a k a' k', s.height = .Vertical a k → d.height = .Vertical a' k' → (a, k) ≠ (a', k') → ∃ e, vertical_step c s d = .error e) ∧
    ((∀ a k, s.height ≠ .Vertical a k) → (∀ a k, d.height ≠ .Vertical a k) → vertical_step c s d = .ok none) := by
  refine ⟨fun a k h h' => ?_, fun a k a' k' h h' n => ?_, fun h h' => ?_⟩
  · unfold vertical_step; rw [h, h']; dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]; rfl
  · unfold vertical_step; rw [h, h']; dsimp only; rw [ite_eq_right (fun c => n (by rw [c.1, c.2]))]; exact ⟨_, rfl⟩
  · unfold vertical_step
    cases k : s.height with
    | Vertical a c => exact absurd k (h a c)
    | _ =>
      cases k' : d.height with
      | Vertical a c => exact absurd k' (h' a c)
      | _ => rfl

theorem min_mem {β : Type} (f : β → β → Ordering) (l : Array β) (x : β) (h : Rs.minBy f l = some x) : x ∈ l := by
  unfold Rs.minBy at h
  rw [← Array.foldl_toList] at h
  have key : ∀ (l : List β) (m : Option β) (x : β), l.foldl (fun m x => match m with
      | none => some x
      | some y => if f y x == .gt then some x else some y) m = some x → x ∈ l ∨ m = some x := by
    intro l
    induction l with
    | nil => intro m x h; exact .inr h
    | cons a l ih =>
      intro m x h
      rcases ih _ x h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · cases m with
        | none => cases h; exact .inl List.mem_cons_self
        | some y =>
          dsimp only at h
          split at h
          · cases h; exact .inl List.mem_cons_self
          · exact .inr h
  rcases key _ _ x h with h | h
  · simpa using h
  · cases h

/-- A step between two datums that is accepted is one of the candidates of the tables: a Helmert transformation that was
found, or one of the grids that were. -/
theorem m6_require_bridge (c : Gen.outside.Connection α) (f t : Earth α) (s : DatumStep) (h : require_bridge c f t = .ok s) :
    ∃ lf lt al hs gs, datum_family c f.datum_auth f.datum_code = .ok lf ∧ datum_family c t.datum_auth t.datum_code = .ok lt ∧
      allowed_authorities c = .ok al ∧ helmert_candidates c lf lt al = .ok hs ∧ horizontal_grids c lf lt al = .ok gs ∧
      ((∃ x ∈ hs, s = .Helmert x.step) ∨ ∃ x ∈ gs, s = x.step) := by
  unfold require_bridge at h
  obtain ⟨lf, h1, h⟩ := bind_eq_ok h
  obtain ⟨lt, h2, h⟩ := bind_eq_ok h
  obtain ⟨al, h3, h⟩ := bind_eq_ok h
  obtain ⟨hs, h4, h⟩ := bind_eq_ok h
  obtain ⟨gs, h5, h⟩ := bind_eq_ok h
  obtain ⟨bl, -, h⟩ := bind_eq_ok h
  refine ⟨lf, lt, al, hs, gs, h1, h2, h3, h4, h5, ?_⟩
  dsimp only at h
  generalize hm : Rs.minBy _ (_ ++ gs) = m at h
  have fin : ∀ e : Gen.outside.SqlError, Rs.okOr (Option.map (fun item : DatumChoice α => item.step) m) e = Except.ok s →
      (∃ x ∈ hs, s = .Helmert x.step) ∨ ∃ x ∈ gs, s = x.step := by
    intro e h
    cases m with
    | none => cases h
    | some x =>
      have h := Except.ok.inj h
      subst h
      rcases Array.mem_append.1 (min_mem _ _ _ hm) with k | k
      · obtain ⟨y, hy, rfl⟩ := Array.mem_map.1 k
        exact .inl ⟨y, hy, rfl⟩
      · exact .inr ⟨x, k, rfl⟩
  split at h
  · split at h
    · cases h
    · exact fin _ h
  · exact fin _ h

/-- Every step made from the table of the grids is a horizontal grid, one way or the other. -/
theorem m6_horizontal_grids (c : Gen.outside.Connection α) (f t : Array (String × String)) (al : Array String) (l : Array (DatumChoice α))
    (h : horizontal_grids c f t al = .ok l) :
    ∀ x ∈ l, ∃ g, Gen.gridpath.known_available (α := α) g = true ∧
      (x.step = .HorizontalGrid ("+proj=hgridshift +grids=" ++ g) ∨ x.step = .HorizontalGrid ("+inv +proj=hgridshift +grids=" ++ g)) := by
  let Fine : DatumChoice α → Prop := fun x => ∃ g, Gen.gridpath.known_available (α := α) g = true ∧
      (x.step = .HorizontalGrid ("+proj=hgridshift +grids=" ++ g) ∨ x.step = .HorizontalGrid ("+inv +proj=hgridshift +grids=" ++ g))
  show ∀ x ∈ l, Fine x
  unfold horizontal_grids at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have h := Except.ok.inj h
  subst h
  refine array_inv_e _ _ _ _ (fun _ s => ∀ x ∈ s, Fine x) (fun s => ∀ x ∈ s, Fine x) (by simp) (fun _ h => h) ?_ hr
  intro i hi s t hs ht
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, g, inv⟩, -, ht⟩ := bind_eq_ok ht
  dsimp only at ht
  split at ht
  · split at ht
    · have ht := Except.ok.inj ht; subst ht; exact hs
    next hg =>
    split at ht
    · have ht := Except.ok.inj ht; subst ht; exact hs
    · have ht := Except.ok.inj ht; subst ht
      intro x hx
      rcases Array.mem_push.1 hx with hx | rfl
      · exact hs x hx
      · refine ⟨g, not_not.1 hg, ?_⟩
        dsimp only
        split
        · exact .inr rfl
        · exact .inl rfl
  · have ht := Except.ok.inj ht; subst ht; exact hs

/-- The path of a pair is the text of its steps, on the figure of the target; a geocentric target is never said to have
its north first. -/
theorem m6_pipeline_of (c : Gen.outside.Connection α) (s t : Int) (r : String × Bool) (h : pipeline_of c s t = .ok r) :
    ∃ a b datum v, bound_of c s = .ok a ∧ bound_of c t = .ok b ∧ r.1 = pipeline_string b.earth (assemble a b datum v) ∧
      (same_datum a.earth b.earth = true → datum = none) ∧ (b.horizontal = .Geocentric → r.2 = false) ∧ (b.horizontal ≠ .Geocentric → r.2 = b.swap) := by
  unfold pipeline_of at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have fin : ∀ datum : Option DatumStep, (same_datum a.earth b.earth = true → datum = none) →
      (vertical_step c a b >>= fun v => (pure (pipeline_string b.earth (assemble a b datum v),
        b.swap && !(match b.horizontal with | Horizontal.Geocentric => true | _ => false)) : Except Gen.outside.SqlError (String × Bool))) = .ok r →
      ∃ a' b' datum v, bound_of c s = .ok a' ∧ bound_of c t = .ok b' ∧ r.1 = pipeline_string b'.earth (assemble a' b' datum v) ∧
        (same_datum a'.earth b'.earth = true → datum = none) ∧ (b'.horizontal = .Geocentric → r.2 = false) ∧ (b'.horizontal ≠ .Geocentric → r.2 = b'.swap) := by
    intro datum hd h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    have h := Except.ok.inj h
    subst h
    refine ⟨a, b, datum, v, ha, hb, rfl, hd, fun k => ?_, fun k => ?_⟩
    · simp [k]
    · cases k' : b.horizontal <;> simp_all
  by_cases hs : same_datum a.earth b.earth = true
  · rw [ite_eq_left hs] at h; exact fin none (fun _ => rfl) h
  · rw [ite_eq_right hs] at h
    obtain ⟨d, -, h⟩ := bind_eq_ok h
    exact fin (some d) (fun k => absurd k hs) h

/-- A pair of the short way is refused before the database is opened when one of the two is not an EPSG code. -/
theorem m6_epsg_pipeline (s t : String) (h : authority_code (α := α) (Rs.trim s) = none ∨ authority_code (α := α) (Rs.trim t) = none) :
    ∃ e, epsg_pipeline (α := α) s t = .error e := by
  unfold epsg_pipeline
  rcases h with h | h
  · rw [h]; exact ⟨_, rfl⟩
  · rw [h]
    cases authority_code (α := α) (Rs.trim s) <;> exact ⟨_, rfl⟩

end ProjModel.M6CrsSteps
