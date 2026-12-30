import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.crs.s07
import ProjModel.Gen.crs.s17

/-! # `crs`: the definitions written for a code, and what is taken for a CRS

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6CrsMore

open Gen.crs LotC

variable {α : Type} [Num α]

theorem of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | ok b => cases h; rfl
  | error e => cases h

theorem refused {ε β γ : Type} {c : Prop} [Decidable c] {e : ε} {f : β → Except ε γ} {g : Except ε γ} {p : γ}
    (h : (if c then (throw e : Except ε β) >>= f else g) = .ok p) : ¬ c ∧ g = .ok p := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

/-- The text of a projected CRS made from the rows of its conversion: the method is one that is known, the text starts
with its projection and ends in metres, and no parameter of the conversion is one the crate cannot write. -/
theorem n6_conversion_proj (c : Gen.outside.Connection α) (k : String) (e : Earth α) (code : Int) (t : String)
    (h : conversion_proj c k e code = .ok t) :
    ∃ method params spec mid, conversion_row c k = .ok (method, params) ∧ method_spec (α := α) method = some spec ∧
      t = Rs.join (#["+proj=" ++ spec.proj] ++ mid ++ #["+units=m", "+no_defs"]) " " ∧ ∀ p ∈ params, param_use (α := α) method p.code ≠ .Reject := by
  unfold conversion_proj at h
  obtain ⟨⟨method, params⟩, h1, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · next spec hs =>
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have ka : ∃ m, a = #["+proj=" ++ spec.proj] ++ m := by
      refine array_inv_e spec.flags _ a _ (fun _ s => ∃ m, s = #["+proj=" ++ spec.proj] ++ m) (fun s => ∃ m, s = #["+proj=" ++ spec.proj] ++ m)
        ⟨#[], rfl⟩ (fun _ h => h) ?_ ha
      rintro i hi s t ⟨m, rfl⟩ ht
      cases ht
      exact ⟨m ++ #["+" ++ spec.flags[i]], by rw [Array.push_eq_append, Array.append_assoc]⟩
    have kb : (∃ m, b = #["+proj=" ++ spec.proj] ++ m) ∧ ∀ p ∈ params, param_use (α := α) method p.code ≠ .Reject := by
      refine array_inv_e params a b _ (fun n s => (∃ m, s = #["+proj=" ++ spec.proj] ++ m) ∧ ∀ j (_ : j < n) (hj : j < params.size), param_use (α := α) method params[j].code ≠ .Reject)
        (fun s => (∃ m, s = #["+proj=" ++ spec.proj] ++ m) ∧ ∀ p ∈ params, param_use (α := α) method p.code ≠ .Reject) ⟨ka, fun j hj => by omega⟩ ?_ ?_ hb
      · rintro s ⟨h1, h2⟩
        refine ⟨h1, fun p hp => ?_⟩
        obtain ⟨j, hj, e⟩ := Array.getElem_of_mem hp
        rw [← e]; exact h2 j hj hj
      · rintro i hi s t ⟨⟨m, hm⟩, h2⟩ ht
        have more : ∀ t', param_use (α := α) method params[i].code ≠ .Reject → (∃ m', t' = s ++ m') →
            (∃ m, t' = #["+proj=" ++ spec.proj] ++ m) ∧ ∀ j (_ : j < i + 1) (hj : j < params.size), param_use (α := α) method params[j].code ≠ .Reject := by
          rintro t' k ⟨m', rfl⟩
          refine ⟨⟨m ++ m', by rw [hm, Array.append_assoc]⟩, fun j j1 j2 => ?_⟩
          by_cases hj : j < i
          · exact h2 j hj j2
          · have : j = i := by omega
            subst this; exact k
        split at ht
        · next hu => cases ht; exact more _ (by rw [hu]; exact fun h => nomatch h) ⟨#[], by simp⟩
        · cases ht
        · next key hu =>
          have hn : param_use (α := α) method params[i].code ≠ .Reject := by rw [hu]; exact fun h => nomatch h
          obtain ⟨number, _, ht⟩ := bind_eq_ok ht
          split at ht
          · cases ht; exact more _ hn ⟨#[_, _], by rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc]; rfl⟩
          · split at ht
            · replace ht := (refused ht).2
              cases ht; exact more _ hn ⟨#[], by simp⟩
            · cases ht; exact more _ hn ⟨#[_], Array.push_eq_append⟩
    obtain ⟨⟨m, hm⟩, kb2⟩ := kb
    split at h
    · cases h
      refine ⟨method, params, spec, m ++ #["+a=" ++ format_f64 (α := α) e.a, "+b=" ++ format_f64 (α := α) e.a], h1, hs, ?_, kb2⟩
      rw [hm]; congr 1; apply Array.toList_inj.1; simp
    · cases h
      refine ⟨method, params, spec, m ++ #[ellipsoid_clause (α := α) e], h1, hs, ?_, kb2⟩
      rw [hm]; congr 1; apply Array.toList_inj.1; simp
  · cases h

/-- A geodetic CRS loaded: its type is one of three, a geocentric one is written `cart` and the two others `longlat`, and
its figure of the Earth and its datum are those of the database. -/
theorem n6_load_geodetic (c : Gen.outside.Connection α) (code : Int) (ty : String) (l : Loaded α) (h : load_geodetic c code ty = .ok l) :
    ∃ e, earth_of c code = .ok e ∧ l.a = e.a ∧ l.b = e.b ∧ l.rf = e.rf ∧ l.datum_auth = e.datum_auth ∧ l.datum_code = e.datum_code ∧
      ((ty = "geocentric" ∧ l.kind = .Geocentric ∧ l.definition = "+proj=cart " ++ ellipsoid_clause (α := α) e ++ " +no_defs") ∨
        ((ty = "geographic 2D" ∨ ty = "geographic 3D") ∧ l.kind = .Geographic ∧ l.definition = "+proj=longlat " ++ ellipsoid_clause (α := α) e ++ " +no_defs")) := by
  unfold load_geodetic at h
  dsimp only at h
  split at h
  · obtain ⟨e, h1, h⟩ := bind_eq_ok h
    cases h
    exact ⟨e, h1, rfl, rfl, rfl, rfl, rfl, .inr ⟨.inl rfl, rfl, rfl⟩⟩
  · obtain ⟨e, h1, h⟩ := bind_eq_ok h
    cases h
    exact ⟨e, h1, rfl, rfl, rfl, rfl, rfl, .inr ⟨.inr rfl, rfl, rfl⟩⟩
  · obtain ⟨e, h1, h⟩ := bind_eq_ok h
    cases h
    exact ⟨e, h1, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · cases h

/-- The words read for a call of a dictionary call no dictionary themselves. -/
theorem n6_dictionary_section (spec : String) (l : Array String) (h : dictionary_section (α := α) spec = .ok l) :
    ∀ w ∈ l, Rs.startsWith (bare (α := α) w) (Rs.pStr "init=") = false := by
  unfold dictionary_section at h
  obtain ⟨⟨f, s⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have h := Except.ok.inj h
  subst h
  intro w hw
  simp only [Array.mem_map, Array.mem_filter] at hw
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hw
  simpa using hx

/-- A PROJ text taken for a CRS is no pipeline, and it is the one of a topocentric CRS that can be built, or gives an
operation that is geographic, geocentric, or goes from angles to lengths. -/
theorem n6_check_proj (d : String) (u : Unit) (h : check_proj (α := α) d = .ok u) :
    Rs.contains d (Rs.pStr "proj=pipeline") = false ∧
      ((is_topocentric_crs (α := α) d = true ∧ check_topocentric (α := α) d = .ok ()) ∨
        ∃ op, Gen.engine.Operation.create (α := α) d = .ok op ∧
          ((∃ w ∈ ["proj=cart", "proj=geocent", "proj=longlat", "proj=latlong", "proj=latlon", "proj=lonlat"], Rs.contains d (Rs.pStr w) = true) ∨
            (op.angular_input false = true ∧ op.angular_output false = false))) := by
  unfold check_proj at h
  obtain ⟨c, h⟩ := refused h
  refine ⟨by simpa using c, ?_⟩
  split at h
  · next ht => left; exact ⟨ht, h⟩
  · obtain ⟨op, ho, h⟩ := bind_eq_ok h
    right
    refine ⟨op, of_mapError ho, ?_⟩
    dsimp only at h
    split at h
    · next hc =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
      rcases hc with ((((( hc | hc) | hc) | hc) | hc) | hc) | hc
      · exact .inl ⟨_, by simp, hc⟩
      · exact .inl ⟨_, by simp, hc⟩
      · exact .inl ⟨_, by simp, hc⟩
      · exact .inl ⟨_, by simp, hc⟩
      · exact .inl ⟨_, by simp, hc⟩
      · exact .inl ⟨_, by simp, hc⟩
      · exact .inr hc
    · cases h

/-- A text taken for a CRS is a code that was checked, or a PROJ text that was checked, both without the blanks around. -/
theorem n6_check_crs (t : String) (u : Unit) (h : check_crs (α := α) t = .ok u) :
    (∃ code, authority_code (α := α) (Rs.trim t) = some code ∧ check_epsg (α := α) code = .ok ()) ∨
      (authority_code (α := α) (Rs.trim t) = none ∧ check_proj (α := α) (Rs.trim t) = .ok ()) := by
  unfold check_crs at h
  dsimp only at h
  split at h
  · next code hc => left; exact ⟨code, hc, h⟩
  · next hc =>
    right
    refine ⟨Option.eq_none_iff_forall_ne_some.2 hc, ?_⟩
    split at h
    · exact h
    · cases h

/-- A derived projected CRS is accepted only when the text is one, and its pipeline gives an operation. -/
theorem n6_check_derived_projected (t : String) (u : Unit) (h : check_derived_projected (α := α) t = .ok u) :
    ∃ d s x op, user_crs (α := α) t = .ok (.DerivedProjected d) ∧ derived_projected_pipeline d = .ok (s, x) ∧
      Gen.engine.Operation.create_projection (α := α) s = .ok op := by
  unfold check_derived_projected at h
  obtain ⟨crs, h1, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · next d =>
    obtain ⟨⟨s, x⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨op, h3, h⟩ := bind_eq_ok h
    exact ⟨d, s, x, op, h1, h2, of_mapError h3⟩
  · cases h

/-- The row of a conversion gives seven parameters at most. A parameter whose unit is named has the kind, the factor and
the name of this unit in the database; one without a unit has none. -/
theorem n6_conversion_row (c : Gen.outside.Connection α) (k : String) (method : Int) (ps : Array (RawParam α))
    (h : conversion_row c k = .ok (method, ps)) :
    ∀ p ∈ ps, (p.unit_type = "" ∧ p.conv = none ∧ p.unit_name = "") ∨ ∃ a u, unit_of c a u = .ok (p.unit_type, p.conv, p.unit_name) := by
  unfold conversion_row at h
  obtain ⟨⟨m, slots⟩, _, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases h
  refine array_inv_e slots #[] _ _ (fun _ (s : Array (RawParam α)) => ∀ p ∈ s, (p.unit_type = "" ∧ p.conv = none ∧ p.unit_name = "") ∨ ∃ a u, unit_of c a u = .ok (p.unit_type, p.conv, p.unit_name))
    (fun (s : Array (RawParam α)) => ∀ p ∈ s, (p.unit_type = "" ∧ p.conv = none ∧ p.unit_name = "") ∨ ∃ a u, unit_of c a u = .ok (p.unit_type, p.conv, p.unit_name))
    (fun p hp => by simp at hp) (fun _ h => h) ?_ hr
  intro i hi s t hs ht
  split at ht
  · obtain ⟨⟨a, b, n⟩, h1, ht⟩ := bind_eq_ok ht
    cases ht
    intro p hp
    rcases Array.mem_push.1 hp with hp | hp
    · exact hs p hp
    · subst hp; exact .inr ⟨_, _, h1⟩
  · cases ht
    intro p hp
    rcases Array.mem_push.1 hp with hp | hp
    · exact hs p hp
    · subst hp; exact .inl ⟨rfl, rfl, rfl⟩

end ProjModel.N6CrsMore
