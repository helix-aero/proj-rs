import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # Ensembles, bound CRSs and the numbers of a WKT parameter -/

namespace ProjModel.M3JsonRest

open ProjModel Gen.iso19111.model Gen.iso19111.json_read

local notation "Obj" => Gen.crs_text.Object

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- An invariant kept by each item of the array holds after the loop. -/
theorem loop_mem {β σ ε : Type} (P : σ → Prop) (l : Array β) (a b : σ) (f : β → σ → Except ε (ForInStep σ))
    (h : forIn l a f = .ok b) (ha : P a)
    (hf : ∀ x ∈ l, ∀ s r, P s → f x s = .ok r → ∃ t, r = ForInStep.yield t ∧ P t) : P b := by
  rw [← Array.forIn_toList] at h
  have hf : ∀ x ∈ l.toList, ∀ s r, P s → f x s = .ok r → ∃ t, r = ForInStep.yield t ∧ P t :=
    fun x hx => hf x (Array.mem_toList_iff.mp hx)
  generalize l.toList = l at h hf
  induction l generalizing a with
  | nil => rw [List.forIn_nil] at h; cases h; exact ha
  | cons c l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := bind_ok h
    obtain ⟨t, rfl, h3⟩ := hf c (List.mem_cons_self ..) a r ha h1
    exact ih t h3 h2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- The value and the unit of a WKT parameter are a number and a node written directly in it. -/
theorem m3_parameter_number (n : Gen.crs_text.Node α) (x : α) (u : Option (Gen.crs_text.Node α))
    (h : Gen.crs_text.parameter_number n = .ok (x, u)) :
    Gen.crs_text.Item.Number x ∈ n.values ∧ ∀ c, u = some c → Gen.crs_text.Item.Node c ∈ n.values := by
  unfold Gen.crs_text.parameter_number at h
  obtain ⟨s, hs, h1⟩ := bind_ok h
  have k := loop_mem (fun s : Option α × Option (Gen.crs_text.Node α) × Bool =>
      (∀ y, s.1 = some y → Gen.crs_text.Item.Number y ∈ n.values) ∧
      ∀ c, s.2.1 = some c → Gen.crs_text.Item.Node c ∈ n.values) _ _ _ _ hs ⟨by simp, by simp⟩ (by
    intro y hy s r hk hr
    simp only [pure, Except.pure] at hr
    cases y <;> dsimp only at hr
    all_goals repeat' split at hr
    all_goals cases hr
    all_goals refine ⟨_, rfl, ?_⟩
    all_goals first
      | exact hk
      | exact ⟨fun z hz => by cases hz; exact hy, hk.2⟩
      | exact ⟨hk.1, fun z hz => by cases hz; exact hy⟩)
  dsimp only at h1
  cases e : s.1 with
  | none => rw [e] at h1; cases h1
  | some y =>
    rw [e] at h1
    cases h1
    exact ⟨k.1 _ e, k.2⟩

theorem create_size (n : String) (m : Array (Datum α)) (a : α) (e : DatumEnsemble α)
    (h : DatumEnsemble.create n m a = .ok e) : 2 ≤ m.size := by
  by_contra k
  have k : Int.ofNat m.size < 2 := by simp only [Int.ofNat_eq_natCast]; omega
  unfold DatumEnsemble.create at h
  rw [ite_eq_left k] at h
  cases h

/-- An ensemble read by `json.rs` has a name and a list of at least two members. -/
theorem m3_read_ensemble (o : Obj α) (db : Db) (e : DatumEnsemble α) (h : Gen.iso19111.json.read_ensemble o db = .ok e) :
    ∃ n l, Gen.iso19111.json.required_str o "name" = .ok n ∧
      (o.get "members").bind Gen.crs_text.Value.as_array = some l ∧ 2 ≤ l.size := by
  unfold Gen.iso19111.json.read_ensemble at h
  obtain ⟨n, hn, h1⟩ := bind_ok h
  obtain ⟨l, hl, h2⟩ := bind_ok h1
  obtain ⟨s, hs, h3⟩ := bind_ok h2
  obtain ⟨c, hc, -⟩ := bind_ok h3
  have k := create_size _ _ _ _ hc
  refine ⟨n, l, hn, ?_, ?_⟩
  · revert hl
    cases (o.get "members").bind Gen.crs_text.Value.as_array with
    | none => intro x; cases x
    | some y => intro x; cases x; rfl
  · have : ∀ (l : List (Gen.crs_text.Value α)) (a b : Array (Datum α)) (f : _ → _ → Except FactoryError (ForInStep _)),
        forIn l a f = .ok b → (∀ x s r, f x s = .ok r → ∃ t, r = ForInStep.yield t ∧ t.size ≤ s.size + 1) →
        b.size ≤ a.size + l.length := by
      intro l
      induction l with
      | nil => intro a b f h _; rw [List.forIn_nil] at h; cases h; exact Nat.le_refl _
      | cons c l ih =>
        intro a b f h hf
        rw [List.forIn_cons] at h
        obtain ⟨r, h1, h2⟩ := bind_ok h
        obtain ⟨t, rfl, h3⟩ := hf c a r h1
        have := ih t b f h2 hf
        rw [List.length_cons]
        omega
    rw [← Array.forIn_toList] at hs
    have := this _ _ _ _ hs (by
      intro x s r hr
      split at hr
      · obtain ⟨d, -, hr⟩ := bind_ok hr
        cases hr
        exact ⟨_, rfl, by simp⟩
      · cases hr
        exact ⟨_, rfl, by simp⟩)
    simp at this
    omega

/-- Without a database, a member of an ensemble is geodetic exactly when the ensemble has an ellipsoid. -/
theorem m3_build_ensemble_member (r : Reader α) (p m : Obj α) (b : Bool) (d : Datum α) (hr : r.db = none)
    (h : r.build_ensemble_member p m b = .ok d) :
    (b = true ∧ ∃ g, d = .Geodetic g) ∨ (b = false ∧ ∃ v, d = .Vertical v) := by
  unfold Reader.build_ensemble_member Reader.build_ensemble_member.once at h
  obtain ⟨n, -, h1⟩ := bind_ok h
  rw [hr] at h1
  obtain ⟨i, -, h2⟩ := bind_ok h1
  cases b with
  | true =>
    obtain ⟨x, -, h3⟩ := bind_ok h2
    obtain ⟨y, -, h4⟩ := bind_ok h3
    cases h4
    exact .inl ⟨rfl, _, rfl⟩
  | false =>
    cases h2
    exact .inr ⟨rfl, _, rfl⟩

/-- The text of a writer that wrote nothing is empty. -/
theorem m3_writer_new (f : Gen.iso19111.json.JsonFormat) :
    Gen.iso19111.json.Writer.finish (α := α) (Gen.iso19111.json.Writer.new (α := α) f) = "" := rfl

/-- The type written for a derived CRS follows its base: a vertical base, and only it, gives `DerivedVerticalCRS`. -/
theorem m3_derived_json_type (c : Gen.iso19111.niche.DerivedCRS α) :
    Gen.iso19111.json.derived_json_type c = "DerivedVerticalCRS" ↔ ∃ v, c.base_crs = .Vertical v := by
  unfold Gen.iso19111.json.derived_json_type
  dsimp only
  cases Gen.iso19111.niche.DerivedCRS.base_crs c <;> simp <;> split <;> simp

/-- The ellipsoid of a PROJJSON text is the one the walk finds. -/
theorem m3_json_ellipsoid (o : Obj α) (s : Gen.crs_text.Shape α) :
    Gen.crs_text.json_ellipsoid o = .ok s ↔ Gen.crs_text.walk_ellipsoid (.Object o) none = some s := by
  unfold Gen.crs_text.json_ellipsoid
  dsimp only
  cases Gen.crs_text.walk_ellipsoid (.Object o) none <;> simp [Rs.okOr]

end ProjModel.M3JsonRest
