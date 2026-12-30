import ProjProofs.LemmasC
import ProjProofs.Iso.M2Database
import ProjModel.Gen.iso19111.factory.s16

/-! # `iso19111::factory`: the objects built from a row of the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Objects

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

/-- What is known of the value of a computation when it does not fail. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

theorem Ok.bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Ok P (k v)) : Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

theorem Ok.pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

theorem Ok.ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Ok P x) (h2 : ¬ c → Ok P y) :
    Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

/-- A loop that keeps `P` and never stops early. -/
def Stays {σ : Type} (P : σ → Prop) (t : ForInStep σ) : Prop := ∃ s, t = .yield s ∧ P s

theorem Ok.loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Ok (Stays P) (f x s)) : Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  obtain ⟨s', rfl, h⟩ := step _ (Array.getElem_mem hi) s hs t ht
  exact h

theorem Ok.next {ε σ : Type} {P : σ → Prop} {s : σ} (h : P s) : Ok (Stays P) (Pure.pure (ForInStep.yield s) : Except ε _) :=
  Ok.pure ⟨s, rfl, h⟩

variable {α : Type} [Num α]

theorem mapError_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- An identification that carries a name, and as its only identifier the authority and the code asked for when neither is empty. -/
def Wears (i : Identified α) (f : AuthorityFactory α) (code name : String) (deprecated : Cell α) : Prop :=
  i.name = name ∧ i.deprecated = deprecated.flag ∧ (f.authority ≠ "" → code ≠ "" → i.identifiers = #[Identifier.new (α := α) f.authority code])

theorem wears {f : AuthorityFactory α} {code name remarks table : String} {deprecated : Cell α} {i : Identified α}
    (h : f.properties code name deprecated remarks table = .ok i) : Wears i f code name deprecated := by
  obtain ⟨a, b, _, _, c⟩ := M2.properties_spec f code name remarks table deprecated i h
  exact ⟨a, b, c⟩

/-- A cell read as a number that may be missing: missing exactly when the cell is empty. -/
def Reads (c : Cell α) (x : Option α) : Prop := (x = none ↔ c.empty = true) ∧ ∀ v, x = some v → c.f64 = .ok v

theorem reads_none {c : Cell α} (h : c.empty = true) : Reads c none := ⟨iff_of_true rfl h, fun v e => by cases e⟩

theorem reads_some {c : Cell α} {v : α} (h : ¬ c.empty = true) (g : c.f64 = .ok v) : Reads c (some v) :=
  ⟨iff_of_false (by simp) h, fun w e => by cases e; exact g⟩

/-- The ellipsoid that a row says: its name, the code asked for, the semi-major axis in the unit of the row, an inverse flattening and a
semi-minor axis exactly when their cells are not empty, the second in the same unit. -/
def EllipsoidOf (f : AuthorityFactory α) (code : String) (e : Ellipsoid α) : Prop :=
  ∃ sql row, f.one sql code = .ok row ∧ Wears e.identified f code (Rs.idx row 0).text (Rs.idx row 7)
    ∧ (Rs.idx row 1).f64 = .ok e.semi_major.value
    ∧ (f.child (Rs.idx row 2).text).create_unit_of_measure (Rs.idx row 3).text = .ok e.semi_major.unit
    ∧ Reads (Rs.idx row 4) e.inverse_flattening ∧ Reads (Rs.idx row 5) (e.semi_minor.map (·.value))
    ∧ (∀ m, e.semi_minor = some m → m.unit = e.semi_major.unit) ∧ e.body = (Rs.idx row 6).text

/-- An ellipsoid of the registry is the one its row says. -/
theorem n1_create_ellipsoid (f : AuthorityFactory α) (code : String) : Ok (EllipsoidOf f code) (f.create_ellipsoid code) := by
  unfold AuthorityFactory.create_ellipsoid
  refine Ok.bind (fun row hr => Ok.bind (fun major hm => Ok.bind (fun unit hu => ?_)))
  have hr := mapError_ok hr
  have hm := mapError_ok hm
  have hu := mapError_ok hu
  extract_lets t0 t1 t2 t3 rest t4
  have rest_ok : ∀ u inverse, Reads (Rs.idx row 4) inverse → Ok (EllipsoidOf f code) (rest u inverse) := by
    intro u inverse h4
    dsimp -zeta only [rest]
    extract_lets _ last
    have last_ok : ∀ u minor, Reads (Rs.idx row 5) (minor.map (·.value)) → (∀ m : Measure α, minor = some m → m.unit = unit) →
        Ok (EllipsoidOf f code) (last u minor) := by
      intro u minor h5 h6
      dsimp only [last]
      exact Ok.bind (fun i hi => Ok.pure ⟨_, row, hr, wears hi, hm, hu, h4, h5, h6, rfl⟩)
    refine Ok.ite (fun e => last_ok () _ (reads_none e) (fun m h => by cases (show (none : Option (Measure α)) = some m from h))) (fun n => Ok.bind (fun v hv => ?_))
    exact last_ok () _ (reads_some n (mapError_ok hv)) (fun m h => by cases h; rfl)
  exact Ok.ite (fun e => rest_ok () _ (reads_none e)) (fun n => Ok.bind (fun v hv => rest_ok () _ (reads_some n (mapError_ok hv))))

/-- The prime meridian that a row says: its name, the code asked for, and the longitude of the row, normalized with its unit. -/
def MeridianOf (f : AuthorityFactory α) (code : String) (m : PrimeMeridian α) : Prop :=
  ∃ sql row unit_code, f.one sql code = .ok row ∧ Wears m.identified f code (Rs.idx row 0).text (Rs.idx row 4)
    ∧ normalize_measure (Rs.idx row 3).text (Rs.idx row 1).text = .ok (m.longitude.value, unit_code)
    ∧ (f.child (Rs.idx row 2).text).create_unit_of_measure unit_code = .ok m.longitude.unit

/-- A prime meridian of the registry is the one its row says. -/
theorem n1_create_prime_meridian (f : AuthorityFactory α) (code : String) : Ok (MeridianOf f code) (f.create_prime_meridian code) := by
  unfold AuthorityFactory.create_prime_meridian
  refine Ok.bind (fun row hr => Ok.bind (fun p hp => ?_))
  obtain ⟨value, unit_code⟩ := p
  exact Ok.bind (fun unit hu => Ok.bind (fun i hi => Ok.pure ⟨_, row, unit_code, mapError_ok hr, wears hi, hp, mapError_ok hu⟩))

/-- What the cells of a row write in the identification of a frame: a cell that is not empty is written as it is. -/
def Dated (i : Identified α) (published anchor epoch : Cell α) : Prop :=
  (published.empty = false → i.publication_date = some published.text) ∧ (anchor.empty = false → i.anchor = some anchor.text)
    ∧ (epoch.empty = false → ∃ v, epoch.f64 = .ok v ∧ i.anchor_epoch = some v)

/-- An engineering datum of the registry: its name, the code asked for, and each cell that is not empty as it is written. -/
theorem n1_create_engineering_datum (f : AuthorityFactory α) (code : String) :
    Ok (fun d : EngineeringDatum α => ∃ sql row, f.one sql code = .ok row ∧ Wears d.identified f code (Rs.idx row 0).text (Rs.idx row 4)
      ∧ Dated d.identified (Rs.idx row 1) (Rs.idx row 2) (Rs.idx row 3)) (f.create_engineering_datum code) := by
  unfold AuthorityFactory.create_engineering_datum
  refine Ok.bind (fun row hr => Ok.bind (fun i hi => ?_))
  have hr := mapError_ok hr
  have w := wears hi
  dsimp only
  refine Ok.ite (fun a => ?_) (fun a => ?_) <;> refine Ok.ite (fun b => ?_) (fun b => ?_)
    <;> refine Ok.ite (fun c => Ok.bind (fun v hv => ?_)) (fun c => ?_)
  all_goals
    refine Ok.pure ⟨_, row, hr, w, ?_, ?_, ?_⟩ <;> intro e <;> first
      | rfl
      | exact ⟨_, hv, rfl⟩
      | (exfalso; simp_all)

/-- The frame that a row says: the ellipsoid and the prime meridian are those the row names, and it has a reference epoch exactly when the
cell is not empty. -/
def FrameOf (f : AuthorityFactory α) (code : String) (renamed : Bool) (d : GeodeticReferenceFrame α) : Prop :=
  ∃ sql row, f.one sql code = .ok row
    ∧ Wears d.identified f code (if renamed = true then (ensemble_name_as_datum (α := α) (Rs.idx row 0).text).getD (Rs.idx row 0).text else (Rs.idx row 0).text)
      (Rs.idx row 10)
    ∧ (f.child (Rs.idx row 1).text).create_ellipsoid (Rs.idx row 2).text = .ok d.ellipsoid
    ∧ (f.child (Rs.idx row 3).text).create_prime_meridian (Rs.idx row 4).text = .ok d.prime_meridian
    ∧ Dated d.identified (Rs.idx row 5) (Rs.idx row 8) (Rs.idx row 9) ∧ Reads (Rs.idx row 6) d.frame_epoch
    ∧ (renamed = false → (Rs.idx row 7).empty = true)

/-- The ensemble that a row says: the members are those that the database lists, in order, with the accuracy of the row. -/
def EnsembleOf (r : Unit → AuthorityFactory.create_datum.Cycle α) (f : AuthorityFactory α) (code : String) (d : DatumEnsemble α) : Prop :=
  ∃ sql row sql', f.one sql code = .ok row ∧ Wears d.identified f code (Rs.idx row 0).text (Rs.idx row 10)
    ∧ (Rs.idx row 7).empty = false ∧ (Rs.idx row 7).f64 = .ok d.accuracy
    ∧ (r ()).iso19111_factory_AuthorityFactory_ensemble_members f sql' code = .ok d.members

theorem geodetic_datum_once (r : Unit → AuthorityFactory.create_datum.Cycle α) (f : AuthorityFactory α) (code : String)
    (handling : EnsembleHandling) :
    Ok (fun d => match d with
      | .Datum d => FrameOf f code (decide (handling = .AsDatum)) d
      | .Ensemble e => handling = .Keep ∧ EnsembleOf r f code e) (AuthorityFactory.geodetic_datum.once r f code handling) := by
  unfold AuthorityFactory.geodetic_datum.once
  refine Ok.bind (fun row hr => ?_)
  have hr := mapError_ok hr
  extract_lets row' name0 _ t9 rest
  have rest_ok : ∀ u name, name = (if decide (handling = .AsDatum) = true then (ensemble_name_as_datum (α := α) (Rs.idx row 0).text).getD (Rs.idx row 0).text
      else (Rs.idx row 0).text) → Ok (fun d => match d with
      | .Datum d => FrameOf f code (decide (handling = .AsDatum)) d
      | .Ensemble e => handling = .Keep ∧ EnsembleOf r f code e) (rest u name) := by
    intro u name hn
    dsimp only [rest]
    refine Ok.ite (fun k => ?_) (fun k => ?_)
    · refine Ok.bind (fun members hm => Ok.bind (fun i hi => Ok.bind (fun v hv => Ok.pure ⟨k.1, _, row, _, hr, ?_, by simpa using k.2, hv, hm⟩)))
      have w := wears hi
      rw [hn, k.1] at w
      exact w
    · refine Ok.bind (fun e he => Ok.bind (fun m hm => Ok.bind (fun i hi => ?_)))
      have w := wears hi
      rw [hn] at w
      have hk : decide (handling = .AsDatum) = false → (Rs.idx row 7).empty = true := by
        intro q
        cases handling
        · by_contra n; exact k ⟨rfl, n⟩
        · simp at q
      refine Ok.ite (fun a => ?_) (fun a => ?_) <;> refine Ok.ite (fun b => ?_) (fun b => ?_)
        <;> refine Ok.ite (fun c => Ok.bind (fun v hv => ?_)) (fun c => ?_)
        <;> refine Ok.ite (fun d => ?_) (fun d => Ok.bind (fun x hx => ?_))
      all_goals
        refine Ok.pure ⟨_, row, hr, w, he, hm, ⟨?_, ?_, ?_⟩, by first | exact reads_none d | exact reads_some d hx, hk⟩ <;> intro e <;> first
          | rfl
          | exact ⟨_, hv, rfl⟩
          | (exfalso; exact absurd e (by simpa using a))
          | (exfalso; exact absurd e (by simpa using b))
          | (exfalso; exact absurd e (by simpa using c))
  refine Ok.ite (fun k => ?_) (fun k => rest_ok () _ (by rw [ite_eq_right (by simpa using k)]))
  split
  · rename_i renamed e
    exact rest_ok () _ (by rw [ite_eq_left (by simpa using k)]; exact (by rw [show ensemble_name_as_datum (α := α) (Rs.idx row 0).text = some renamed from e]; rfl))
  · rename_i n
    refine rest_ok () _ ?_
    rw [ite_eq_left (by simpa using k)]
    cases e : ensemble_name_as_datum (α := α) (Rs.idx row 0).text with
    | none => rfl
    | some x => exact absurd e (n x)

/-- A geodetic datum of the registry: the frame its row says, or, only when ensembles are wanted and the row has an accuracy of ensemble, the
ensemble it says. A frame that stands for an ensemble has the name of the datum, not the one of the ensemble. -/
theorem n1_geodetic_datum (f : AuthorityFactory α) (code : String) (handling : EnsembleHandling) :
    Ok (fun d => match d with
      | .Datum d => FrameOf f code (decide (handling = .AsDatum)) d
      | .Ensemble e => handling = .Keep ∧ EnsembleOf (AuthorityFactory.create_datum.deep Rs.loopFuel) f code e) (f.geodetic_datum code handling) :=
  geodetic_datum_once _ f code handling

/-- `create_geodetic_datum` never answers an ensemble for a frame without saying so: what it gives back is the frame of the row, under the name of
the datum. -/
theorem n1_create_geodetic_datum (f : AuthorityFactory α) (code : String) : Ok (FrameOf f code true) (f.create_geodetic_datum code) := by
  unfold AuthorityFactory.create_geodetic_datum AuthorityFactory.create_geodetic_datum.once
  refine Ok.bind (fun d hd => ?_)
  have := geodetic_datum_once (AuthorityFactory.create_datum.deep (α := α) 999999) f code .AsDatum d hd
  split
  · exact Ok.pure this
  · intro v hv; cases hv

/-- The vertical frame that a row says, with a reference epoch exactly when the cell is not empty. -/
def VerticalOf (f : AuthorityFactory α) (code : String) (kept : Bool) (d : VerticalReferenceFrame α) : Prop :=
  ∃ sql row, f.one sql code = .ok row ∧ Wears d.identified f code (Rs.idx row 0).text (Rs.idx row 6)
    ∧ Dated d.identified (Rs.idx row 1) (Rs.idx row 4) (Rs.idx row 5) ∧ Reads (Rs.idx row 2) d.frame_epoch
    ∧ (kept = true → (Rs.idx row 3).empty = true)

/-- The vertical ensemble that a row says: the members are those that the database lists, in order, with the accuracy of the row. -/
def VerticalEnsembleOf (r : Unit → AuthorityFactory.create_datum.Cycle α) (f : AuthorityFactory α) (code : String) (d : DatumEnsemble α) : Prop :=
  ∃ sql row sql', f.one sql code = .ok row ∧ Wears d.identified f code (Rs.idx row 0).text (Rs.idx row 6)
    ∧ (Rs.idx row 3).empty = false ∧ (Rs.idx row 3).f64 = .ok d.accuracy
    ∧ (r ()).iso19111_factory_AuthorityFactory_ensemble_members f sql' code = .ok d.members

theorem vertical_datum_once (r : Unit → AuthorityFactory.create_datum.Cycle α) (f : AuthorityFactory α) (code : String)
    (handling : EnsembleHandling) :
    Ok (fun d => match d with
      | .Datum d => VerticalOf f code (decide (handling = .Keep)) d
      | .Ensemble e => handling = .Keep ∧ VerticalEnsembleOf r f code e) (AuthorityFactory.vertical_datum.once r f code handling) := by
  unfold AuthorityFactory.vertical_datum.once
  refine Ok.bind (fun row hr => ?_)
  have hr := mapError_ok hr
  dsimp only
  refine Ok.ite (fun k => ?_) (fun k => ?_)
  · exact Ok.bind (fun members hm => Ok.bind (fun i hi => Ok.bind (fun v hv => Ok.pure ⟨k.1, _, row, _, hr, wears hi, by simpa using k.2, hv, hm⟩)))
  · refine Ok.bind (fun i hi => ?_)
    have w := wears hi
    have hk : decide (handling = .Keep) = true → (Rs.idx row 3).empty = true := by
      intro q
      by_contra n
      exact k ⟨by simpa using q, n⟩
    refine Ok.ite (fun a => ?_) (fun a => ?_) <;> refine Ok.ite (fun b => ?_) (fun b => ?_)
      <;> refine Ok.ite (fun c => Ok.bind (fun v hv => ?_)) (fun c => ?_)
      <;> refine Ok.ite (fun d => ?_) (fun d => Ok.bind (fun x hx => ?_))
    all_goals
      refine Ok.pure ⟨_, row, hr, w, ⟨?_, ?_, ?_⟩, by first | exact reads_none d | exact reads_some d hx, hk⟩ <;> intro e <;> first
        | rfl
        | exact ⟨_, hv, rfl⟩
        | (exfalso; exact absurd e (by simpa using a))
        | (exfalso; exact absurd e (by simpa using b))
        | (exfalso; exact absurd e (by simpa using c))

/-- A vertical datum of the registry: the frame its row says, or, only when ensembles are wanted and the row has an accuracy of ensemble, the
ensemble it says. -/
theorem n1_vertical_datum (f : AuthorityFactory α) (code : String) (handling : EnsembleHandling) :
    Ok (fun d => match d with
      | .Datum d => VerticalOf f code (decide (handling = .Keep)) d
      | .Ensemble e => handling = .Keep ∧ VerticalEnsembleOf (AuthorityFactory.create_datum.deep Rs.loopFuel) f code e) (f.vertical_datum code handling) :=
  vertical_datum_once _ f code handling

/-- `create_vertical_datum` gives back the vertical frame of the row. -/
theorem n1_create_vertical_datum (f : AuthorityFactory α) (code : String) : Ok (VerticalOf f code false) (f.create_vertical_datum code) := by
  unfold AuthorityFactory.create_vertical_datum AuthorityFactory.create_vertical_datum.once
  refine Ok.bind (fun d hd => ?_)
  have := vertical_datum_once (AuthorityFactory.create_datum.deep (α := α) 999999) f code .AsDatum d hd
  split
  · exact Ok.pure this
  · intro v hv; cases hv

/-- A vertical CRS of the registry: its name and the code asked for, a vertical coordinate system (any other is refused), and the datum or the
ensemble its row names, exactly one of the two. -/
theorem n1_create_vertical_crs (f : AuthorityFactory α) (code : String) :
    Ok (fun c : VerticalCRS α => ∃ sql row, f.one sql code = .ok row ∧ Wears c.identified f code (Rs.idx row 0).text (Rs.idx row 5)
      ∧ (f.child (Rs.idx row 1).text).create_coordinate_system (Rs.idx row 2).text = .ok (.Vertical c.coordinate_system)
      ∧ ((∃ d, c.datum = some d ∧ c.ensemble = none ∧ (f.child (Rs.idx row 3).text).vertical_datum (Rs.idx row 4).text .Keep = .ok (.Datum d))
        ∨ (∃ e, c.datum = none ∧ c.ensemble = some e ∧ (f.child (Rs.idx row 3).text).vertical_datum (Rs.idx row 4).text .Keep = .ok (.Ensemble e))))
      (f.create_vertical_crs code) := by
  unfold AuthorityFactory.create_vertical_crs
  refine Ok.bind (fun row hr => Ok.bind (fun cs hc => ?_))
  have hr := mapError_ok hr
  dsimp only
  split
  · refine Ok.bind (fun d hd => ?_)
    split
    · exact Ok.bind (fun i hi => Ok.pure ⟨_, row, hr, wears hi, hc, Or.inl ⟨_, rfl, rfl, hd⟩⟩)
    · exact Ok.bind (fun i hi => Ok.pure ⟨_, row, hr, wears hi, hc, Or.inr ⟨_, rfl, rfl, hd⟩⟩)
  · intro v hv; cases hv

theorem members_once (r : Unit → AuthorityFactory.create_datum.Cycle α) (f : AuthorityFactory α) (sql code : String) :
    Ok (fun l : Array (Datum α) => ∃ rows, f.db.query sql #[f.authority, code] = .ok rows
      ∧ List.Forall₂ (fun (row : Array (Cell α)) d => (r ()).iso19111_factory_AuthorityFactory_create_datum (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok d)
        rows.toList l.toList) (AuthorityFactory.ensemble_members.once r f sql code) := by
  unfold AuthorityFactory.ensemble_members.once
  refine Ok.bind (fun rows hq => Ok.bind (fun l hl => Ok.pure ⟨rows, hq, ?_⟩))
  refine LotC.array_inv_e _ _ _ _ (fun k (s : Array (Datum α)) => List.Forall₂ (fun (row : Array (Cell α)) d => (r ()).iso19111_factory_AuthorityFactory_create_datum (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok d)
    (rows.toList.take k) s.toList) (fun s => List.Forall₂ _ rows.toList s.toList) List.Forall₂.nil (fun s h => ?_) ?_ hl
  · rwa [List.take_of_length_le (by simp)] at h
  · intro i hi s t hs ht
    obtain ⟨d, hd, ht⟩ := LotC.bind_eq_ok ht
    cases ht
    dsimp only
    rw [List.take_succ_eq_append_getElem (by simpa using hi), Array.toList_push]
    exact List.rel_append hs (List.Forall₂.cons (by simpa using hd) List.Forall₂.nil)

/-- The members of an ensemble are exactly those the database lists, in order: one that cannot be built is an error, never left out. -/
theorem n1_ensemble_members (f : AuthorityFactory α) (sql code : String) :
    Ok (fun l : Array (Datum α) => ∃ rows, f.db.query sql #[f.authority, code] = .ok rows
      ∧ List.Forall₂ (fun (row : Array (Cell α)) d => AuthorityFactory.create_datum.once (AuthorityFactory.create_datum.deep 999999) (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok d)
        rows.toList l.toList) (f.ensemble_members sql code) :=
  members_once (AuthorityFactory.create_datum.deep (999999 + 1)) f sql code

end ProjModel.N1Objects
