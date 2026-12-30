import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.identify.s16
import ProjModel.Gen.iso19111.identify.s17

/-! # Loops: accuracy of a chain, answers added to a list -/

namespace ProjModel.M8Loops

open ProjModel Gen.iso19111 Gen.iso19111.model

theorem via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

def Sound (x : ℝ) : Prop := x = -1 ∨ 0 ≤ x

/-- What the loop leaves: the early answer, or the sum. -/
def Out (s : Option ℝ × ℝ × ℤ) : Prop := Sound (s.1.getD s.2.1)

theorem steps_sound (r : Unit → Gen.crs.ignf_definition.Cycle ℝ) (l : Array (CoordinateOperation ℝ)) (h : l.size < Rs.loopFuel) :
    Sound (compound.get_accuracy_of_steps.once r l) := by
  unfold compound.get_accuracy_of_steps.once
  refine via _ _ Sound Out
    (LotC.while_inv Rs.loopFuel _ _ (fun s : Option ℝ × ℝ × ℤ => s.1 = none ∧ Sound s.2.1 ∧ 0 ≤ s.2.2)
    Out (fun s => (Int.ofNat l.size - s.2.2).toNat) ?_ ?_ ?_) ?_
  · exact ⟨rfl, Or.inl (by simp only [LotC.num_neg]; norm_num), le_refl _⟩
  · simpa using h
  · rintro i ⟨q, a, k⟩ ⟨hq, ha, hk⟩
    simp only [] at hq ha hk ⊢
    subst hq
    generalize (r ()).part0.iso19111_compound_get_accuracy (Rs.idx l k) = u
    generalize (r ()).part0.iso19111_compound_get_accuracy (Rs.idx l (k + 1)) = w
    split_ifs
    all_goals first
      | exact Or.inl ⟨_, rfl, ha⟩
      | exact Or.inl ⟨_, rfl, Or.inl (by simp only [LotC.num_neg, Option.getD_some]; norm_num)⟩
      | refine Or.inr ⟨_, rfl, ⟨rfl, ?_, ?_⟩, ?_⟩
    all_goals simp only [Sound, LotC.num_lt, LotC.num_add, num_max, Int.ofNat_eq_natCast, not_lt] at *
    all_goals first
      | omega
      | skip
    all_goals
      norm_num at *
      right
      first
        | (rcases ha with ha | ha <;> linarith [le_max_left u w])
        | exact Or.inl (by assumption)
  · rintro ⟨q, a, k⟩ g
    cases q <;> exact g

/-- The accuracy of a chain of operations is -1 (unknown) or not negative, for fewer than a million steps. -/
theorem m8_get_accuracy_of_steps (l : Array (CoordinateOperation ℝ)) (h : l.size < 1000000) :
    compound.get_accuracy_of_steps l = -1 ∨ 0 ≤ compound.get_accuracy_of_steps l := steps_sound _ l h

variable {α : Type} [Num α]

/-- The answers `l` are still there, and each new one has the confidence `n`. -/
def Grown (l : Array (identify.Hit α)) (n : ℤ) (m : Array (identify.Hit α)) : Prop :=
  (∀ x ∈ l, x ∈ m) ∧ ∀ x ∈ m, x ∈ l ∨ x.confidence = n

omit [Num α] in
theorem Grown.push {l m : Array (identify.Hit α)} {n : ℤ} (h : Grown l n m) (c : GeodeticCRS α) : Grown l n (m.push ⟨c, n⟩) := by
  refine ⟨fun x hx => Array.mem_push_of_mem _ (h.1 x hx), fun x hx => ?_⟩
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h.2 x hx
  · exact Or.inr rfl

omit [Num α] in
theorem Grown.refl (l : Array (identify.Hit α)) (n : ℤ) : Grown l n l := ⟨fun _ h => h, fun _ h => Or.inl h⟩

theorem inv {σ β : Type} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (P : σ → Prop) (h : P init)
    (step : ∀ x s, P s → ∃ s', f x s = .yield s' ∧ P s') : P (Id.run (forIn a init f)) :=
  LotC.array_inv a init f (fun _ => P) P h (fun _ h => h) (fun i _ s hs => Or.inr (step a[i] s hs))

/-- The answers `l` are still there, and each new one has confidence 70 or 60. -/
def Two (l m : Array (identify.Hit α)) : Prop :=
  (∀ x ∈ l, x ∈ m) ∧ ∀ x ∈ m, x ∈ l ∨ x.confidence = 70 ∨ x.confidence = 60

/-- `search_by_datum_code` only adds answers, all with confidence 70. -/
theorem m8_search_by_datum_code (c : GeodeticCRS α) (d : GeodeticReferenceFrame α) (f : factory.AuthorityFactory α)
    (db : factory.DatabaseContext α) (o : equiv.IdentifyAxisOrder) (t : String) (l : Array (identify.Hit α)) :
    (∀ x ∈ l, x ∈ (identify.search_by_datum_code c d f db o t l).2)
      ∧ ∀ x ∈ (identify.search_by_datum_code c d f db o t l).2, x ∈ l ∨ x.confidence = 70 := by
  change Grown l 70 _
  unfold identify.search_by_datum_code
  refine via _ _ (fun s : Bool × Array (identify.Hit α) => Grown l 70 s.2)
    (fun s : Array (identify.Hit α) × Bool => Grown l 70 s.1) (inv _ _ _ (fun s : Array (identify.Hit α) × Bool => Grown l 70 s.1)
      (Grown.refl l 70) ?_) (fun s h => h)
  rintro x ⟨m, b⟩ h
  simp only [] at h ⊢
  split
  · rename_i found _
    refine ⟨_, rfl, ?_⟩
    refine inv found (m, b) _ (fun s : Array (identify.Hit α) × Bool => Grown l 70 s.1) h ?_
    rintro y ⟨m', b'⟩ h'
    simp only [] at h' ⊢
    split
    · exact ⟨_, rfl, h'.push y⟩
    · exact ⟨_, rfl, h'⟩
  · exact ⟨_, rfl, h⟩

/-- `search_by_ellipsoid` only adds answers, all with confidence 60. -/
theorem m8_search_by_ellipsoid (c : GeodeticCRS α) (d : GeodeticReferenceFrame α) (f : factory.AuthorityFactory α)
    (db : factory.DatabaseContext α) (o : equiv.IdentifyAxisOrder) (t : String) (l : Array (identify.Hit α)) :
    (∀ x ∈ l, x ∈ identify.search_by_ellipsoid c d f db o t l)
      ∧ ∀ x ∈ identify.search_by_ellipsoid c d f db o t l, x ∈ l ∨ x.confidence = 60 := by
  change Grown l 60 _
  unfold identify.search_by_ellipsoid
  refine via _ _ (Grown l 60) (Grown l 60) (inv _ _ _ _ (Grown.refl l 60) ?_) (fun s h => h)
  intro e m h
  refine ⟨_, rfl, ?_⟩
  refine inv _ m _ (Grown l 60) h ?_
  intro i m h
  simp only []
  split
  · rename_i found _
    refine ⟨_, rfl, ?_⟩
    refine inv found m _ (Grown l 60) h ?_
    intro y m h
    split
    · split
      · exact ⟨_, rfl, h.push y⟩
      · exact ⟨_, rfl, h⟩
    · exact ⟨_, rfl, h⟩
  · exact ⟨_, rfl, h⟩

/-- `search_by_datum_or_ellipsoid` keeps the answers there were; each new one has confidence 70 (datum) or 60 (ellipsoid), and
there is none without a datum. -/
theorem m8_search_by_datum_or_ellipsoid (c : GeodeticCRS α) (f : factory.AuthorityFactory α) (db : factory.DatabaseContext α)
    (o : equiv.IdentifyAxisOrder) (t : String) (l : Array (identify.Hit α)) :
    ((∀ x ∈ l, x ∈ identify.search_by_datum_or_ellipsoid c f db o t l)
      ∧ ∀ x ∈ identify.search_by_datum_or_ellipsoid c f db o t l, x ∈ l ∨ x.confidence = 70 ∨ x.confidence = 60)
      ∧ (identify.owning_frame c = none → identify.search_by_datum_or_ellipsoid c f db o t l = l) := by
  have d (g : GeodeticReferenceFrame α) (m : Array (identify.Hit α)) (h : Two l m) :
      Two l (identify.search_by_datum_code c g f db o t m).2 := by
    have k := m8_search_by_datum_code c g f db o t m
    refine ⟨fun x hx => k.1 x (h.1 x hx), fun x hx => ?_⟩
    rcases k.2 x hx with y | y
    · exact h.2 x y
    · exact Or.inr (Or.inl y)
  have e (g : GeodeticReferenceFrame α) (m : Array (identify.Hit α)) (h : Two l m) :
      Two l (identify.search_by_ellipsoid c g f db o t m) := by
    have k := m8_search_by_ellipsoid c g f db o t m
    refine ⟨fun x hx => k.1 x (h.1 x hx), fun x hx => ?_⟩
    rcases k.2 x hx with y | y
    · exact h.2 x y
    · exact Or.inr (Or.inr y)
  have i : Two l l := ⟨fun _ h => h, fun _ h => Or.inl h⟩
  constructor
  · change Two l _
    unfold identify.search_by_datum_or_ellipsoid
    cases identify.owning_frame c with
    | none => exact i
    | some g =>
      simp only []
      split
      · exact d g l i
      · split
        · rename_i ds _
          refine via _ _ (Two l) (fun s : Array (identify.Hit α) × Bool => Two l s.1)
            (inv ds _ _ (fun s : Array (identify.Hit α) × Bool => Two l s.1) i ?_) ?_
          · rintro x ⟨m, b⟩ h
            simp only [] at h ⊢
            split
            · exact ⟨_, rfl, d x m h⟩
            · exact ⟨_, rfl, d x m h⟩
          · rintro ⟨m, b⟩ h
            cases b
            · exact e g m h
            · exact h
        · exact e g l i
  · intro h
    unfold identify.search_by_datum_or_ellipsoid
    rw [h]; rfl

end ProjModel.M8Loops
