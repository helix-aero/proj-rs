import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s06

/-! # What the readers of `json.rs` take from a PROJJSON object: names, identifiers, datums, coordinate systems -/

namespace ProjModel.M3JsonLenient

open ProjModel Gen.iso19111.json Gen.iso19111.model

local notation "Obj" => Gen.crs_text.Object

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- An `id` without an authority identifies nothing. -/
theorem m3_read_id_no_authority (o : Obj α) (db : Db)
    (h : (o.get "authority").bind Gen.crs_text.Value.as_str = none) : read_id o db = .ok none := by
  unfold read_id
  rw [h]
  rfl

/-- An `id` with an authority has a code, else it is refused. -/
theorem m3_read_id_no_code (o : Obj α) (db : Db) (a : String)
    (h : (o.get "authority").bind Gen.crs_text.Value.as_str = some a) (k : o.get "code" = none) :
    ∃ e, read_id o db = .error e := by
  unfold read_id
  rw [h]
  dsimp only
  rw [k]
  exact ⟨_, rfl⟩

/-- Without a version, the identifier is the authority and the code written. -/
theorem m3_read_id (o : Obj α) (db : Db) (a c : String) (v : Gen.crs_text.Value α)
    (h : (o.get "authority").bind Gen.crs_text.Value.as_str = some a) (k : o.get "code" = some v)
    (hc : json_code v = .ok c) (n : o.get "version" = none) :
    read_id o db = .ok (some (Identifier.new (α := α) a c)) := by
  unfold read_id
  rw [h]
  dsimp only
  rw [k]
  dsimp only
  rw [hc, n]
  rfl

/-- The name read is the one written, and at most one identifier is kept. -/
theorem m3_read_name_id (o : Obj α) (db : Db) (i : Identified α) (h : read_name_id o db = .ok i) :
    required_str o "name" = .ok i.name ∧ i.identifiers.size ≤ 1 := by
  unfold read_name_id at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  obtain ⟨d, -, h⟩ := bind_ok h
  dsimp only at h
  split at h <;> cases h
  · exact ⟨hn, by simp [Identified.named]⟩
  · exact ⟨hn, by simp [Identified.named]⟩

/-- No `id`: neither code space nor code. -/
theorem m3_id_parts_none (o : Obj α) (db : Db) (h : o.get "id" = none) : id_parts o db = .ok ("", "") := by
  unfold id_parts
  rw [h]
  rfl

/-- A parameter keeps its name; with a unit its value is the number written in that unit. -/
theorem m3_read_parameter (o : Obj α) (db : Db) (p : Parameter α) (h : read_parameter o db = .ok p) :
    required_str o "name" = .ok p.name ∧ ∃ x, (o.get "value").bind Gen.crs_text.Value.as_f64 = some x ∧
      ∀ u, o.get "unit" = some u → ∃ w, read_unit_value u = .ok w ∧ p.value = .Measure { value := x, unit := w } := by
  unfold read_parameter at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨c, -, h⟩ := bind_ok h
  have hx : (o.get "value").bind Gen.crs_text.Value.as_f64 = some x := by
    revert hx
    cases (o.get "value").bind Gen.crs_text.Value.as_f64 with
    | none => intro k; cases k
    | some y => intro k; cases k; rfl
  dsimp only at h
  split at h
  · next u e =>
    obtain ⟨w, hw, h⟩ := bind_ok h
    obtain ⟨n, hn, h⟩ := bind_ok h
    cases h
    refine ⟨hn, x, hx, fun v k => ?_⟩
    rw [e] at k
    cases k
    exact ⟨w, hw, rfl⟩
  · next e =>
    split at h
    all_goals
      obtain ⟨n, hn, h⟩ := bind_ok h
      cases h
      exact ⟨hn, x, hx, fun v k => absurd k (e v)⟩

/-- A datum keeps its name and its anchor. -/
theorem m3_read_datum_identified (o : Obj α) (db : Db) (i : Identified α) (h : read_datum_identified o db = .ok i) :
    required_str o "name" = .ok i.name ∧
    ∀ a, (o.get "anchor").bind Gen.crs_text.Value.as_str = some a → i.anchor = some a := by
  unfold read_datum_identified at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  have k := (m3_read_name_id o db n hn).1
  dsimp only at h
  split at h <;> cases h
  · next a e => exact ⟨k, fun b hb => by rw [e] at hb; exact hb⟩
  · next e => exact ⟨k, fun b hb => absurd hb (e b)⟩

theorem m3_read_engineering_crs (o : Obj α) (db : Db) (p : EngineeringCRS α) (h : read_engineering_crs o db = .ok p) :
    read_name_id o db = .ok p.identified ∧ read_cs_object o = .ok p.coordinate_system ∧
    ∃ d, child_object o "datum" = .ok d ∧ read_engineering_datum d db = .ok p.datum := by
  unfold read_engineering_crs at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  obtain ⟨d, hd, h⟩ := bind_ok h
  obtain ⟨e, he, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  cases h
  exact ⟨hn, hc, d, hd, he⟩

theorem m3_read_engineering_datum (o : Obj α) (db : Db) (d : EngineeringDatum α)
    (h : read_engineering_datum o db = .ok d) : required_str o "name" = .ok d.identified.name := by
  unfold read_engineering_datum at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  cases h
  exact (m3_read_datum_identified o db n hn).1

/-- A parametric CRS has a parametric coordinate system, and the datum of its object. -/
theorem m3_read_parametric_crs (o : Obj α) (db : Db) (p : Gen.iso19111.niche.ParametricCRS α)
    (h : read_parametric_crs o db = .ok p) :
    read_cs_object o = .ok (.Parametric p.coordinate_system) ∧ read_name_id o db = .ok p.identified ∧
    ∃ d, child_object o "datum" = .ok d ∧ read_parametric_datum d db = .ok p.datum := by
  unfold read_parametric_crs at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨n, hn, h⟩ := bind_ok h
    obtain ⟨d, hd, h⟩ := bind_ok h
    obtain ⟨e, he, h⟩ := bind_ok h
    cases h
    exact ⟨hc, hn, d, hd, he⟩
  · cases h

theorem m3_read_parametric_datum (o : Obj α) (db : Db) (d : Gen.iso19111.niche.ParametricDatum α)
    (h : read_parametric_datum o db = .ok d) : required_str o "name" = .ok d.identified.name := by
  unfold read_parametric_datum at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  cases h
  exact (m3_read_datum_identified o db n hn).1

/-- A temporal CRS has a temporal coordinate system, and the datum of its object. -/
theorem m3_read_temporal_crs (o : Obj α) (db : Db) (p : Gen.iso19111.niche.TemporalCRS α)
    (h : read_temporal_crs o db = .ok p) :
    read_cs_object o = .ok (.Temporal p.coordinate_system) ∧ read_name_id o db = .ok p.identified ∧
    ∃ d, child_object o "datum" = .ok d ∧ read_temporal_datum d db = .ok p.datum := by
  unfold read_temporal_crs at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨n, hn, h⟩ := bind_ok h
    obtain ⟨d, hd, h⟩ := bind_ok h
    obtain ⟨e, he, h⟩ := bind_ok h
    cases h
    exact ⟨hc, hn, d, hd, he⟩
  · cases h

/-- A temporal datum keeps its origin and its calendar; the calendar is the proleptic Gregorian one when none is given. -/
theorem m3_read_temporal_datum (o : Obj α) (db : Db) (d : Gen.iso19111.niche.TemporalDatum α)
    (h : read_temporal_datum o db = .ok d) :
    required_str o "name" = .ok d.identified.name ∧
    (o.get "calendar" = none → d.calendar = Gen.iso19111.niche.PROLEPTIC_GREGORIAN (α := α)) ∧
    (∀ s, (o.get "time_origin").bind Gen.crs_text.Value.as_str = some s → d.origin = s) := by
  unfold read_temporal_datum at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  cases h
  refine ⟨(m3_read_datum_identified o db n hn).1, fun k => ?_, fun s k => ?_⟩
  · dsimp only; rw [k]; rfl
  · dsimp only; rw [k]; rfl

/-- A vertical CRS has a vertical coordinate system and the name of its object. -/
theorem m3_read_vertical_crs (o : Obj α) (db : Db) (p : VerticalCRS α) (h : read_vertical_crs o db = .ok p) :
    read_cs_object o = .ok (.Vertical p.coordinate_system) ∧ read_name_id o db = .ok p.identified := by
  unfold read_vertical_crs at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨n, -, h⟩ := bind_ok h
    obtain ⟨d, hd, h⟩ := bind_ok h
    cases h
    exact ⟨hc, hd⟩
  · cases h

/-- The datum of a vertical CRS is read from its `datum` object. -/
theorem m3_read_vertical_crs_datum (o d : Obj α) (db : Db) (p : VerticalCRS α) (h : read_vertical_crs o db = .ok p)
    (k : (o.get "datum").bind Gen.crs_text.Value.as_object = some d) :
    ∃ f, read_vertical_frame d db = .ok f ∧ p.datum = some f := by
  unfold read_vertical_crs at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · rw [k] at h
    obtain ⟨n, hn, h⟩ := bind_ok h
    obtain ⟨i, -, h⟩ := bind_ok h
    cases h
    cases e : read_vertical_frame d db with
    | error x => simp [Rs.transposeO, e] at hn
    | ok f => simp [Rs.transposeO, e] at hn; exact ⟨f, rfl, hn.symm⟩
  · cases h

theorem m3_read_vertical_frame (o : Obj α) (db : Db) (d : VerticalReferenceFrame α)
    (h : read_vertical_frame o db = .ok d) : required_str o "name" = .ok d.identified.name ∧ d.frame_epoch = none := by
  unfold read_vertical_frame at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  cases h
  exact ⟨(m3_read_datum_identified o db n hn).1, rfl⟩

/-- A geographic CRS has a datum when the key is there, else an ensemble, never both. -/
theorem m3_read_geographic (o : Obj α) (db : Db) (p : GeographicCRS α) (h : read_geographic o db = .ok p) :
    p.datum.isSome = (o.get "datum").isSome ∧ p.ensemble.isSome = !(o.get "datum").isSome := by
  unfold read_geographic at h
  dsimp only at h
  split at h
  · next k =>
    obtain ⟨a, -, h⟩ := bind_ok h
    obtain ⟨b, -, h⟩ := bind_ok h
    obtain ⟨c, -, h⟩ := bind_ok h
    obtain ⟨d, -, h⟩ := bind_ok h
    split at h <;> cases h <;> simp [k]
  · next k =>
    obtain ⟨a, -, h⟩ := bind_ok h
    obtain ⟨b, -, h⟩ := bind_ok h
    obtain ⟨c, -, h⟩ := bind_ok h
    obtain ⟨d, -, h⟩ := bind_ok h
    split at h <;> cases h <;> simp [k]

/-- The method keeps the name written. -/
theorem m3_read_method (o : Obj α) (db : Db) (m : OperationMethod α) (q : Gen.iso19111.parammap.MethodMap) (n : String)
    (hn : (o.get "name").bind Gen.crs_text.Value.as_str = some n) (h : read_method o db = .ok (m, q)) :
    m.name = n := by
  unfold read_method at h
  obtain ⟨a, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  dsimp only at h
  rw [hn] at h
  cases h
  rfl

theorem loop_size {β σ ε : Type} (l : Array β) (a b : Array σ) (f : β → Array σ → Except ε (ForInStep (Array σ)))
    (h : forIn l a f = .ok b) (hf : ∀ x s r, f x s = .ok r → ∃ t, r = ForInStep.yield (s.push t)) :
    b.size = a.size + l.size := by
  rw [← Array.forIn_toList] at h
  rw [← Array.length_toList (xs := l)]
  generalize l.toList = l at h
  induction l generalizing a with
  | nil => rw [List.forIn_nil] at h; cases h; rfl
  | cons c l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := bind_ok h
    obtain ⟨t, rfl⟩ := hf c a r h1
    have k := ih (a.push t) h2
    rw [k, Array.size_push, List.length_cons]
    omega

/-- One parameter per item: none is dropped. -/
theorem m3_read_parameters (l : Array (Gen.crs_text.Value α)) (m : Gen.iso19111.parammap.MethodMap) (db : Db)
    (p : Array (Parameter α)) (h : read_parameters l m db = .ok p) : p.size = l.size := by
  unfold read_parameters at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  cases h
  have k := loop_size _ _ _ _ hs (by
    intro x s r hr
    obtain ⟨a, -, hr⟩ := bind_ok hr
    obtain ⟨b, -, hr⟩ := bind_ok hr
    obtain ⟨c, -, hr⟩ := bind_ok hr
    dsimp only at hr
    split at hr
    all_goals
      obtain ⟨d, -, hr⟩ := bind_ok hr
      cases hr
      exact ⟨_, rfl⟩)
  simpa using k

end ProjModel.M3JsonLenient
