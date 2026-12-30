import ProjProofs.LemmasC
import ProjProofs.Core.M6CrsSteps
import ProjModel.Gen.crs.s01
import ProjModel.Gen.crs.s07

/-! # `crs`: what is read of `proj.db`

Over any `Num`. The rows of the database are not in the model: a statement here holds for every row. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6CrsRows

open Gen.crs LotC

variable {α : Type} [Num α]

/-- A value read by `query_row` was read in the first row answered. -/
theorem of_query {T : Type} [Inhabited T] {c : Gen.outside.Connection α} {sql : String} {ps : Array (Gen.outside.ValueRef α)}
    {read : Gen.outside.Row α → Except Gen.outside.SqlError T} {v : T} (h : c.query_row sql ps read = .ok v) :
    ∃ rows row, c.ask sql ps = .ok rows ∧ Rs.getO rows 0 = some row ∧ read row = .ok v := by
  unfold Gen.outside.Connection.query_row at h
  obtain ⟨rows, h1, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · next row hr => exact ⟨rows, row, h1, hr, h⟩
  · cases h

/-- The axes of a system: there is one at least, one per row and in their order, each of the kind its name and its
orientation say; a kind that is not known is refused. -/
theorem n6_axes_of (c : Gen.outside.Connection α) (a k : String) (l : Array AxisKind) (h : axes_of c a k = .ok l) :
    l ≠ #[] ∧ ∃ rows : Array (Except Gen.outside.SqlError (String × String)), rows.size = l.size ∧
      ∀ i (hi : i < l.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧ classify_axis (α := α) name orientation = some l[i] := by
  unfold axes_of at h
  obtain ⟨st, _, h⟩ := bind_eq_ok h
  obtain ⟨rows, _, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  dsimp only at h
  have key : r.size = rows.size ∧ ∀ i (hi : i < r.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧
      classify_axis (α := α) name orientation = some r[i] := by
    refine array_inv_e rows #[] r _ (fun n s => s.size = n ∧ ∀ i (hi : i < s.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧
      classify_axis (α := α) name orientation = some s[i]) (fun s => s.size = rows.size ∧ ∀ i (hi : i < s.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧
      classify_axis (α := α) name orientation = some s[i]) ⟨rfl, fun i hi => absurd hi (by simp)⟩ (fun s hs => hs) ?_ hr
    rintro i hi s t ⟨hs1, hs2⟩ ht
    obtain ⟨⟨name, orientation⟩, h1, ht⟩ := bind_eq_ok ht
    obtain ⟨kind, h2, ht⟩ := bind_eq_ok ht
    cases ht
    have h2' : classify_axis (α := α) name orientation = some kind := by
      revert h2
      cases classify_axis (α := α) name orientation with
      | none => intro e; cases e
      | some x => intro e; cases e; rfl
    refine ⟨by simp [hs1], fun j hj => ?_⟩
    by_cases hj' : j < s.size
    · obtain ⟨n, o, k1, k2⟩ := hs2 j hj'
      exact ⟨n, o, k1, by rw [k2]; simp [Array.getElem_push, hj']⟩
    · have : j = i := by simp at hj; omega
      subst this
      refine ⟨name, orientation, ?_, by rw [h2']; simp [Array.getElem_push, hs1]⟩
      rw [Array.getElem?_eq_getElem hi, h1]
  split at h
  · cases h
  · next hne =>
    cases h
    exact ⟨fun e => hne (by rw [e]; rfl), rows, key.1.symm, key.2⟩

/-- The figure of the Earth of a CRS is read in the first row the base answers for its code: both axes are multiplied by the same factor, the one of their
unit (1 when there is none), and the datum is the one of the row. -/
theorem n6_earth_of (c : Gen.outside.Connection α) (code : Int) (e : Earth α) (h : earth_of c code = .ok e) :
    ∃ sql rows row f a b, c.ask sql #[.Integer code] = .ok rows ∧ Rs.getO rows 0 = some row ∧ column_f64_opt (α := α) row 5 = .ok f ∧ column_f64 (α := α) row 2 = .ok a ∧ column_f64_opt (α := α) row 4 = .ok b ∧
      column_f64_opt (α := α) row 3 = .ok e.rf ∧ e.a = a * f.getD 1.0 ∧ e.b = b.map (· * f.getD 1.0) ∧
      column_text (α := α) row 0 = .ok e.datum_auth ∧ column_text (α := α) row 1 = .ok e.datum_code := by
  unfold earth_of at h
  obtain ⟨rows, row, q, q', h⟩ := of_query h
  obtain ⟨f, h1, h⟩ := bind_eq_ok h
  obtain ⟨a, h2, h⟩ := bind_eq_ok h
  obtain ⟨rf, h3, h⟩ := bind_eq_ok h
  obtain ⟨b, h4, h⟩ := bind_eq_ok h
  obtain ⟨d1, h5, h⟩ := bind_eq_ok h
  obtain ⟨d2, h6, h⟩ := bind_eq_ok h
  cases h
  exact ⟨_, rows, row, f, a, b, q, q', h1, h2, h4, h3, rfl, rfl, h5, h6⟩

/-- A vertical CRS is taken only when the first row the base answers for its authority and its code says `up`, whatever the case. -/
theorem n6_require_up (c : Gen.outside.Connection α) (a k : String) (u : Unit) (h : require_up c a k = .ok u) :
    ∃ sql rows row o, c.ask sql #[.Text (Rs.bytes a), .Text (Rs.bytes k)] = .ok rows ∧ Rs.getO rows 0 = some row ∧
      column_text (α := α) row 0 = .ok o ∧ Rs.eqIgnoreCase o "up" = true := by
  unfold require_up at h
  obtain ⟨o, h1, h⟩ := bind_eq_ok h
  obtain ⟨rows, row, q, q', h1⟩ := of_query h1
  dsimp only at h
  split at h
  · next c => exact ⟨_, rows, row, o, q, q', h1, c⟩
  · cases h

/-- What is loaded for a code is a geodetic or a projected CRS, read by the function of its table; any other table is refused. -/
theorem n6_load_crs (c : Gen.outside.Connection α) (code : Int) (l : Loaded α) (h : load_crs c code = .ok l) :
    (∃ t, load_geodetic c code t = .ok l) ∨ load_projected c code = .ok l := by
  unfold load_crs at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · split at h
    · exact .inl ⟨_, h⟩
    · exact .inr h
    · cases h
  · cases h

/-- A projected CRS loaded is said to be one, and its figure of the Earth and its datum are those of its base CRS. -/
theorem n6_load_projected (c : Gen.outside.Connection α) (code : Int) (l : Loaded α) (h : load_projected c code = .ok l) :
    l.kind = .Projected ∧ ∃ base e d, earth_of c base = .ok e ∧ l.a = e.a ∧ l.b = e.b ∧ l.rf = e.rf ∧ l.datum_auth = e.datum_auth ∧
      l.datum_code = e.datum_code ∧ with_linear_unit c code d = .ok l.definition := by
  unfold load_projected at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · obtain ⟨u, _, h⟩ := bind_eq_ok h
          obtain ⟨e, h2, h⟩ := bind_eq_ok h
          obtain ⟨d, h3, h⟩ := bind_eq_ok h
          cases h
          exact ⟨rfl, _, e, _, h2, rfl, rfl, rfl, rfl, rfl, h3⟩
        · cases h
    · split at h
      · obtain ⟨b, _, h⟩ := bind_eq_ok h
        obtain ⟨u, _, h⟩ := bind_eq_ok h
        obtain ⟨e, h2, h⟩ := bind_eq_ok h
        obtain ⟨d, _, h⟩ := bind_eq_ok h
        obtain ⟨d', h3, h⟩ := bind_eq_ok h
        cases h
        exact ⟨rfl, _, e, _, h2, rfl, rfl, rfl, rfl, rfl, h3⟩
      · cases h
  · cases h

/-- A projected CRS put in a pair has no height; its text is the one loaded, with its prime meridian written after it
when it is not Greenwich, and its figure of the Earth is the one loaded. -/
theorem n6_projected_bound (c : Gen.outside.Connection α) (code : Int) (b : Bound α) (h : projected_bound c code = .ok b) :
    ∃ l, load_projected c code = .ok l ∧ b.height = .None ∧ b.angle = .Degree ∧ b.earth.a = l.a ∧ b.earth.b = l.b ∧ b.earth.rf = l.rf ∧
      b.earth.datum_auth = l.datum_auth ∧ b.earth.datum_code = l.datum_code ∧ prime_degrees c b.earth = .ok b.pm_deg ∧
      b.horizontal = .Projected (if Num.abs b.pm_deg > 1.0e-12 then l.definition ++ " +pm=" ++ format_f64 (α := α) b.pm_deg else l.definition) := by
  unfold projected_bound at h
  obtain ⟨l, h1, h⟩ := bind_eq_ok h
  obtain ⟨⟨a, k⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨ax, _, h⟩ := bind_eq_ok h
  obtain ⟨sw, _, h⟩ := bind_eq_ok h
  obtain ⟨pm, h2, h⟩ := bind_eq_ok h
  dsimp only at h
  refine ⟨l, h1, ?_⟩
  split at h
  · next hc => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h2, by rw [if_pos hc]⟩
  · next hc => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h2, by rw [if_neg hc]⟩

/-- A Helmert transformation of the database that is kept: its authority is allowed, its method is known, it has no pivot
point; its accuracy is the one written, or the worst one when there is none. -/
theorem n6_helmert_candidate (c : Gen.outside.Connection α) (raw : HelmertRaw α) (ds : Array (String × String)) (f : UnitFactors α)
    (ok : Array String) (k : HelmertCandidate α) (h : helmert_candidate c raw ds f ok = .ok (some k)) :
    authority_kept (α := α) raw.auth ok = some k.rank ∧ (∃ w, bridge_convention (α := α) raw.method = some w) ∧
      Num.eq raw.px 0.0 ∧ Num.eq raw.py 0.0 ∧ Num.eq raw.pz 0.0 ∧ k.accuracy = raw.accuracy.getD 1.7976931348623157e308 := by
  unfold helmert_candidate at h
  split at h
  · next rank hr =>
    split at h
    · next w hw =>
      split at h
      · cases h
      · next hp =>
        rw [not_or, not_or, not_not, not_not, not_not] at hp
        have fin : ∀ x : HelmertCandidate α, x.rank = rank → x.accuracy = raw.accuracy.getD 1.7976931348623157e308 → x = k →
            authority_kept (α := α) raw.auth ok = some k.rank ∧ (∃ w, bridge_convention (α := α) raw.method = some w) ∧
              Num.eq raw.px 0.0 ∧ Num.eq raw.py 0.0 ∧ Num.eq raw.pz 0.0 ∧ k.accuracy = raw.accuracy.getD 1.7976931348623157e308 := by
          intro x e1 e2 e3; subst e3; exact ⟨by rw [e1]; exact hr, ⟨w, hw⟩, hp.1.1, hp.1.2, hp.2, e2⟩
        iterate 14 obtain ⟨_, -, h⟩ := bind_eq_ok h
        extract_lets _ _ _ jp at h
        have q : ∀ e, jp () e = .ok (some k) → authority_kept (α := α) raw.auth ok = some k.rank ∧ (∃ w, bridge_convention (α := α) raw.method = some w) ∧
              Num.eq raw.px 0.0 ∧ Num.eq raw.py 0.0 ∧ Num.eq raw.pz 0.0 ∧ k.accuracy = raw.accuracy.getD 1.7976931348623157e308 := by
          intro e h
          unfold jp at h
          beta_reduce at h
          iterate 7 obtain ⟨_, -, h⟩ := bind_eq_ok h
          exact fin _ rfl rfl (Option.some.inj (Except.ok.inj h))
        split at h
        · obtain ⟨_, -, h⟩ := bind_eq_ok h; exact q _ h
        · exact q _ h
    · cases h
  · cases h

/-- Every candidate between two datums comes from one row of the table, kept by the rules above; at most one per row. -/
theorem n6_helmert_candidates (c : Gen.outside.Connection α) (s t : Array (String × String)) (ok : Array String) (l : Array (HelmertCandidate α))
    (h : helmert_candidates c s t ok = .ok l) :
    ∃ (raws : Array (HelmertRaw α)) (f : UnitFactors α), l.size ≤ raws.size ∧ ∀ k ∈ l, ∃ raw ∈ raws, helmert_candidate c raw s f ok = .ok (some k) := by
  unfold helmert_candidates at h
  extract_lets t0 c0 jp at h
  have q : ∀ raws, jp () raws = .ok l → ∃ (raws : Array (HelmertRaw α)) (f : UnitFactors α), l.size ≤ raws.size ∧
      ∀ k ∈ l, ∃ raw ∈ raws, helmert_candidate c raw s f ok = .ok (some k) := by
    intro raws h
    unfold jp at h
    beta_reduce at h
    obtain ⟨f, _, h⟩ := bind_eq_ok h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases h
    refine ⟨raws, f, ?_⟩
    refine array_inv_e raws #[] l _ (fun n s' => s'.size ≤ n ∧ ∀ k ∈ s', ∃ raw ∈ raws, helmert_candidate c raw s f ok = .ok (some k))
      (fun s' => s'.size ≤ raws.size ∧ ∀ k ∈ s', ∃ raw ∈ raws, helmert_candidate c raw s f ok = .ok (some k)) ⟨le_refl _, fun k hk => by simp at hk⟩ (fun _ h => h) ?_ hr
    rintro i hi s' t ⟨h1, h2⟩ ht
    obtain ⟨o, ho, ht⟩ := bind_eq_ok ht
    dsimp only at ht
    split at ht
    · next k0 =>
      cases ht
      refine ⟨by simp; exact h1, fun k hk => ?_⟩
      rcases Array.mem_push.1 hk with hk | hk
      · exact h2 k hk
      · subst hk; exact ⟨_, Array.getElem_mem hi, ho⟩
    · cases ht
      exact ⟨by omega, h2⟩
  clear_value jp
  rw [if_pos True.intro] at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact q _ h

end ProjModel.N6CrsRows
