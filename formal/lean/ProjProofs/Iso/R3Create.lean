import ProjProofs.Reals
import ProjModel.Gen.iso19111.model.s12

/-! # Exactly what the constructors of the model accept -/

set_option maxRecDepth 100000

namespace ProjModel.R3Create

open ProjModel Gen.iso19111 Gen.iso19111.model

private theorem r3_check {ε γ : Type} (good : γ → Prop) (f : γ → PUnit.{1} → Except ε (ForInStep PUnit.{1})) (l : List γ)
    (hy : ∀ c, good c → f c ⟨⟩ = .ok (.yield ⟨⟩)) (hn : ∀ c, ¬ good c → ∃ e, f c ⟨⟩ = .error e) :
    ((∀ c ∈ l, good c) ∧ forIn l ⟨⟩ f = .ok ⟨⟩) ∨ (¬ (∀ c ∈ l, good c) ∧ ∃ e, forIn l ⟨⟩ f = .error e) := by
  induction l with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons c l ih =>
    rw [List.forIn_cons]
    by_cases h : good c
    · rw [hy c h]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simpa [h] using h1, h2⟩
      · exact Or.inr ⟨by simpa [h] using h1, h2⟩
    · obtain ⟨e, he⟩ := hn c h
      rw [he]
      exact Or.inr ⟨by simp [h], e, rfl⟩

private theorem r3_tail {β : Type} (a : Array β) : (Rs.slice a 1 (Int.ofNat a.size)).toList = a.toList.tail := by
  simp [Rs.slice, List.extract_eq_take_drop]

private theorem r3_guard {ε γ β : Type} (good : γ → Prop) (f : γ → PUnit.{1} → Except ε (ForInStep PUnit.{1})) (l : List γ) (x d : β)
    (hy : ∀ c, good c → f c ⟨⟩ = .ok (.yield ⟨⟩)) (hn : ∀ c, ¬ good c → ∃ e, f c ⟨⟩ = .error e) :
    ((forIn l ⟨⟩ f >>= fun _ => pure x) = .ok d) ↔ (∀ c ∈ l, good c) ∧ d = x := by
  rcases r3_check good f l hy hn with ⟨h1, h2⟩ | ⟨h1, e, h2⟩
  · rw [h2]
    constructor
    · intro h; cases h; exact ⟨h1, rfl⟩
    · rintro ⟨-, rfl⟩; rfl
  · rw [h2]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; exact absurd h h1

/-- An ensemble is made exactly from two datums or more of one kind, whose ellipsoids and prime meridians, when they are geodetic, are each
equivalent to those of the first; it holds the members, the accuracy and the name given. -/
theorem r3_ensemble_create (n : String) (l : Array (Datum ℝ)) (a : ℝ) (d : DatumEnsemble ℝ) : DatumEnsemble.create n l a = .ok d ↔
    2 ≤ l.size ∧ (∀ m ∈ l, m.ctorIdx = (Rs.idx l 0).ctorIdx)
      ∧ (∀ g f, Rs.idx l 0 = .Geodetic g → Datum.Geodetic f ∈ l.toList.tail →
          g.ellipsoid.is_equivalent_to f.ellipsoid = true ∧ g.prime_meridian.is_equivalent_to f.prime_meridian = true)
      ∧ d = { identified := Identified.named n, members := l, accuracy := a, accuracy_text := none } := by
  unfold DatumEnsemble.create
  by_cases h1 : Int.ofNat l.size < 2
  · rw [ite_eq_left h1]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; simp at h1; omega
  have g1 : 2 ≤ l.size := by simp at h1; omega
  rw [ite_eq_right h1]
  by_cases h2 : (l.any fun m => decide (Int.ofNat m.ctorIdx ≠ Int.ofNat (Rs.idx l 0).ctorIdx)) = true
  · simp only [h2, ite_true]
    constructor
    · intro h; cases h
    · rintro ⟨-, h, -⟩
      rw [Array.any_eq_true'] at h2
      obtain ⟨m, hm, g⟩ := h2
      simp [h m hm] at g
  have g2 : ∀ m ∈ l, m.ctorIdx = (Rs.idx l 0).ctorIdx := by
    intro m hm
    by_contra c
    exact h2 (Array.any_eq_true'.2 ⟨m, hm, by simpa using c⟩)
  simp only [h2]
  cases h3 : Rs.idx l 0 with
  | Geodetic g =>
    dsimp only
    rw [← Array.forIn_toList, r3_tail]
    rw [ite_eq_right (by simp)]
    refine (r3_guard (fun m : Datum ℝ => ∀ f, m = .Geodetic f →
      g.ellipsoid.is_equivalent_to f.ellipsoid = true ∧ g.prime_meridian.is_equivalent_to f.prime_meridian = true) _ _ _ _ ?_ ?_).trans ?_
    · intro m hm
      cases m <;> try rfl
      rename_i f
      obtain ⟨q1, q2⟩ := hm f rfl
      simp [q1, q2]; rfl
    · intro m hm
      cases m with
      | Geodetic f =>
        by_cases q1 : g.ellipsoid.is_equivalent_to f.ellipsoid = true
        · by_cases q2 : g.prime_meridian.is_equivalent_to f.prime_meridian = true
          · exact absurd (fun f' e => by cases e; exact ⟨q1, q2⟩) hm
          · exact ⟨_, by simp [q1, q2]; rfl⟩
        · exact ⟨_, by simp [q1]; rfl⟩
      | _ => exact absurd (fun f' e => by cases e) hm
    · constructor
      · rintro ⟨h, rfl⟩
        exact ⟨g1, by rw [← h3]; exact g2, fun g' f e hf => by cases e; exact h _ hf f rfl, rfl⟩
      · rintro ⟨-, -, h, rfl⟩
        exact ⟨fun m hm f e => h g f rfl (e ▸ hm), rfl⟩
  | _ =>
    constructor
    · intro h
      cases h
      exact ⟨g1, by rw [← h3]; exact g2, fun g f e => by (cases e), rfl⟩
    · rintro ⟨-, -, -, rfl⟩; rfl

/-- What a compound CRS cannot be made of: a geographic CRS of three axes beside a vertical one. -/
def r3_height_twice (l : Array (Crs ℝ)) : Prop :=
  (∃ g, Crs.Geographic g ∈ l ∧ g.coordinate_system.axes.size = 3) ∧ ∃ v, Crs.Vertical v ∈ l

/-- A compound CRS is made exactly from two CRS or more, one at most being horizontal, and without a height given twice; it holds them in
their order, under the name given, or their names joined when it is empty. -/
theorem r3_compound_create (n : String) (l : Array (Crs ℝ)) (c : CompoundCRS ℝ) : CompoundCRS.create n l = .ok c ↔
    2 ≤ l.size ∧ (l.filter fun x => x.is_horizontal).size ≤ 1 ∧ ¬ r3_height_twice l
      ∧ c = { identified := Identified.named (if n.isEmpty = true then Rs.join (l.map Crs.name) " + " else n), components := l } := by
  have e3 : ∀ P : Crs ℝ → Bool, (∀ g, P (.Geographic g) = true ↔ g.coordinate_system.axes.size = 3) → (∀ x, P x = true → ∃ g, x = .Geographic g) →
      (l.any P = true ↔ ∃ g, Crs.Geographic g ∈ l ∧ g.coordinate_system.axes.size = 3) := by
    intro P p1 p2
    rw [Array.any_eq_true']
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨g, rfl⟩ := p2 x h
      exact ⟨g, hx, (p1 g).1 h⟩
    · rintro ⟨g, hg, h⟩; exact ⟨_, hg, (p1 g).2 h⟩
  have ev : ∀ P : Crs ℝ → Bool, (∀ g, P (.Vertical g) = true) → (∀ x, P x = true → ∃ g, x = .Vertical g) →
      (l.any P = true ↔ ∃ v, Crs.Vertical v ∈ l) := by
    intro P p1 p2
    rw [Array.any_eq_true']
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨g, rfl⟩ := p2 x h
      exact ⟨g, hx⟩
    · rintro ⟨g, hg⟩; exact ⟨_, hg, p1 g⟩
  unfold CompoundCRS.create r3_height_twice
  by_cases h1 : Int.ofNat l.size < 2
  · rw [ite_eq_left h1]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; simp at h1; omega
  have g1 : 2 ≤ l.size := by simp at h1; omega
  rw [ite_eq_right h1]
  by_cases h2 : Int.ofNat (l.filter fun x => x.is_horizontal).size > 1
  · simp only [h2, ite_true]
    constructor
    · intro h; cases h
    · rintro ⟨-, h, -⟩; simp at h2; omega
  have g2 : (l.filter fun x => x.is_horizontal).size ≤ 1 := by simp at h2; omega
  simp only [h2, ite_false]
  split_ifs with h3 h4
  all_goals rw [e3 _ (fun g => by dsimp only; split_ifs with q <;> simp at q ⊢ <;> omega) (fun x hx => by cases x <;> first | exact ⟨_, rfl⟩ | cases hx),
    ev _ (fun g => rfl) (fun x hx => by cases x <;> first | exact ⟨_, rfl⟩ | cases hx)] at h3
  all_goals first
    | (constructor
       · intro h; cases h; exact ⟨g1, g2, h3, rfl⟩
       · rintro ⟨-, -, -, rfl⟩; rfl)
    | (constructor
       · intro h; cases h
       · rintro ⟨-, -, h, -⟩; exact absurd h3 h)

/-- Two operations follow each other: the first arrives where the second starts. -/
def r3_follows (x y : CoordinateOperation ℝ) : Prop :=
  ∃ s t, x.target_crs = some s ∧ y.source_crs = some t ∧ s.is_equivalent_to t = true

private theorem r3_windows (l : Array (CoordinateOperation ℝ)) (P : CoordinateOperation ℝ → CoordinateOperation ℝ → Prop) :
    (∀ w ∈ (Rs.windowsA l 2).toList, P (Rs.idx w 0) (Rs.idx w 1)) ↔ ∀ i (h : i + 1 < l.size), P (l[i]'(by omega)) l[i + 1] := by
  have at' : ∀ i (h : i + 1 < l.size), Rs.idx (l.extract i (i + 2)) 0 = l[i]'(by omega) ∧ Rs.idx (l.extract i (i + 2)) 1 = l[i + 1] := by
    intro i h
    have s : (l.extract i (i + 2)).size = 2 := by simp; omega
    constructor
    · simp [Rs.idx, s]
    · simp [Rs.idx, s]
  constructor
  · intro h i hi
    have := h (l.extract i (i + 2)) (by
      unfold Rs.windowsA
      rw [Array.mem_toList_iff, Array.mem_map]
      exact ⟨i, by simp; omega, rfl⟩)
    rwa [(at' i hi).1, (at' i hi).2] at this
  · intro h w hw
    unfold Rs.windowsA at hw
    rw [Array.mem_toList_iff, Array.mem_map] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have hi : i + 1 < l.size := by simp at hi; omega
    change P (Rs.idx (l.extract i (i + 2)) 0) (Rs.idx (l.extract i (i + 2)) 1)
    rw [(at' i hi).1, (at' i hi).2]
    exact h i hi

/-- A chain is made exactly from two operations or more, each arriving at a CRS equivalent to the one where the next starts; it keeps them all
in their order, and goes from where the first starts to where the last arrives. -/
theorem r3_chain_create (p : buildop.OpProps) (l : Array (CoordinateOperation ℝ)) (a : Option ℝ) :
    ((∃ c, ConcatenatedOperation.create p l a = .ok c) ↔
      2 ≤ l.size ∧ ∀ i (h : i + 1 < l.size), r3_follows (l[i]'(by omega)) l[i + 1])
    ∧ ∀ c, ConcatenatedOperation.create p l a = .ok c → c.steps.map (·.operation) = l ∧ c.source = l[0]?.bind (·.source_crs)
        ∧ c.target = l.back?.bind (·.target_crs) ∧ c.accuracy = a := by
  rw [← r3_windows l r3_follows]
  unfold ConcatenatedOperation.create
  by_cases h1 : Int.ofNat l.size < 2
  · rw [ite_eq_left h1]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨c, h⟩; cases h
    · rintro ⟨h, -⟩; simp at h1; omega
    · intro c h; cases h
  have g1 : 2 ≤ l.size := by simp at h1; omega
  rw [ite_eq_right h1]
  dsimp only
  rw [← Array.forIn_toList]
  generalize hr : (forIn (Rs.windowsA l 2).toList PUnit.unit _ : Except FactoryError PUnit) = r
  have key : ((∀ w ∈ (Rs.windowsA l 2).toList, r3_follows (Rs.idx w 0) (Rs.idx w 1)) ∧ r = .ok ⟨⟩)
      ∨ (¬ (∀ w ∈ (Rs.windowsA l 2).toList, r3_follows (Rs.idx w 0) (Rs.idx w 1)) ∧ ∃ e, r = .error e) := by
    rw [← hr]
    refine r3_check (fun w : Array (CoordinateOperation ℝ) => r3_follows (Rs.idx w 0) (Rs.idx w 1)) _ _ ?_ ?_
    · rintro w ⟨s, t, e1, e2, e3⟩
      simp only [e1, e2, e3, not_true, ite_false]; rfl
    · intro w hw
      unfold r3_follows at hw
      cases e1 : (Rs.idx w 0).target_crs with
      | none => exact ⟨_, rfl⟩
      | some s =>
        cases e2 : (Rs.idx w 1).source_crs with
        | none => exact ⟨_, rfl⟩
        | some t =>
          by_cases e3 : s.is_equivalent_to t = true
          · exact absurd ⟨s, t, e1, e2, e3⟩ hw
          · simp only [e3]
            exact ⟨_, rfl⟩
  have same : ∀ x : Option (Crs ℝ), x.map (fun x => x) = x := fun x => by cases x <;> rfl
  clear hr
  rcases key with ⟨k, rfl⟩ | ⟨k, e, rfl⟩
  · split_ifs
    all_goals
      refine ⟨⟨fun _ => ⟨g1, k⟩, fun _ => ⟨_, rfl⟩⟩, fun c h => ?_⟩
      cases h
      refine ⟨by simp; exact Array.map_id _, ?_, ?_, rfl⟩
      · exact same _
      · exact same _
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨c, h⟩; cases h
    · rintro ⟨-, h⟩; exact absurd h k
    · intro c h; cases h

end ProjModel.R3Create
