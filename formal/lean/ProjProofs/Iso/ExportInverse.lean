import ProjProofs.Iso.PipeHelmert
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # `Transformation::approximate_inverse`: the inverse Helmert has the opposite values -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportInverse
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open LotC

/-- The integer of a parameter's `code` text, 0 when it is none. -/
def codeOf (p : Parameter ℝ) : ℤ := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption.getD 0

/-- What the loop of `approximate_inverse` does to one parameter. -/
noncomputable def negated (op : Transformation ℝ) (p : Parameter ℝ) : Parameter ℝ :=
  match approximate_unit (α := ℝ) (codeOf p) with
  | some (to_si, unit) => { p with value := .Measure (Measure.new (α := ℝ) (0 - numeric (α := ℝ) op (codeOf p) to_si) unit) }
  | none => p

theorem forIn_yield {σ : Type} (g : ℤ → σ → σ) (f : ℤ → σ → Option (ForInStep σ))
    (h : ∀ i s, f i s = some (.yield (g i s))) (l : Array ℤ) (init : σ) :
    forIn l init f = some (l.toList.foldl (fun s i => g i s) init) := by
  have e : f = fun i s => pure (.yield (g i s)) := by funext i s; exact h i s
  rw [e, ← Array.forIn_toList, List.forIn_pure_yield_eq_foldl]
  rfl

/-- One round of the loop. -/
noncomputable def round (op : Transformation ℝ) (i : ℤ) (s : Transformation ℝ × Bool) : Transformation ℝ × Bool :=
  match approximate_unit (α := ℝ) (codeOf (Rs.idx s.1.parameters i)) with
  | some (to_si, unit) =>
    ({ s.1 with parameters := Rs.setIdx s.1.parameters i (negated op (Rs.idx s.1.parameters i)) },
     s.2 && ((!(decide ((8608 ≤ codeOf (Rs.idx s.1.parameters i) ∧ codeOf (Rs.idx s.1.parameters i) ≤ 8611) ∨
        (1043 ≤ codeOf (Rs.idx s.1.parameters i) ∧ codeOf (Rs.idx s.1.parameters i) ≤ 1046)))) ||
        decide (Num.eq (0 - numeric (α := ℝ) op (codeOf (Rs.idx s.1.parameters i)) to_si) (0 : ℝ))))
  | none => s

theorem rounds (op a0 : Transformation ℝ) (h0 : a0.parameters = op.parameters) (b : Bool) (n : ℕ)
    (hn : n ≤ op.parameters.size) :
    ∃ q : Array (Parameter ℝ),
      (((List.range n).map fun k : ℕ => (k : ℤ)).foldl (fun s i => round op i s) (a0, b)).1 =
        { a0 with parameters := q } ∧ q.size = op.parameters.size ∧
      ∀ (k : ℕ) (h : k < op.parameters.size) (h' : k < q.size),
        q[k] = if k < n then negated op op.parameters[k] else op.parameters[k] := by
  induction n with
  | zero =>
    refine ⟨op.parameters, ?_, rfl, fun k h h' => by simp⟩
    simp only [List.range_zero, List.map_nil, List.foldl_nil]
    cases a0
    simp only at h0
    rw [h0]
  | succ n ih =>
    obtain ⟨q, hq, hs, hk⟩ := ih (by omega)
    have n1 : n < op.parameters.size := by omega
    have n2 : n < q.size := by omega
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    generalize hS : ((List.range n).map fun k : ℕ => (k : ℤ)).foldl (fun s i => round op i s) (a0, b) = S at hq ⊢
    have sp : S.1.parameters = q := by rw [hq]
    have get : Rs.idx S.1.parameters n = op.parameters[n] := by
      have g : Rs.idx q n = q[n] := by simp [Rs.idx, n2]
      rw [sp, g, hk n n1 n2, if_neg (by omega)]
    unfold round
    rw [get]
    rcases hu : approximate_unit (α := ℝ) (codeOf op.parameters[n]) with _ | ⟨to_si, unit⟩
    · refine ⟨q, hq, hs, fun k h h' => ?_⟩
      rw [hk k h h']
      by_cases e : k = n
      · subst e
        rw [if_neg (by omega), if_pos (by omega)]
        unfold negated; rw [hu]
      · by_cases c : k < n
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]
    · have hset : Rs.setIdx S.1.parameters n (negated op op.parameters[n]) =
          q.set n (negated op op.parameters[n]) n2 := by
        rw [sp]; simp [Rs.setIdx, Array.setIfInBounds_def, n2]
      refine ⟨q.set n (negated op op.parameters[n]) n2, ?_, by simpa using hs, fun k h h' => ?_⟩
      · dsimp only
        rw [hset, hq]
      · rw [Array.getElem_set]
        by_cases e : n = k
        · subst e; rw [if_pos rfl, if_pos (by omega)]
        · rw [if_neg e, hk k h (by simpa using h')]
          by_cases c : k < n
          · rw [if_pos c, if_pos (by omega)]
          · rw [if_neg c, if_neg (by omega)]

/-- An inverted 7 or 15 parameter Helmert is rebuilt as a forward one: same method, every parameter `negated`. -/
theorem approximate_inverse_params (op : Transformation ℝ) (kind : HelmertKind) (hi : op.inverted = true)
    (hk : helmert_kind (α := ℝ) op = some kind) (h3 : kind.params ≠ .Three) :
    ∃ r, Transformation.approximate_inverse (α := ℝ) op = some r ∧ r.inverted = false ∧
      r.parameters = op.parameters.map (negated op) ∧
      Transformation.method' (α := ℝ) r = Transformation.method' (α := ℝ) op := by
  unfold Transformation.approximate_inverse
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  simp only [hi, not_true_eq_false, ↓reduceIte, hk, h3, bind, Option.bind, z0]
  set a0 : Transformation ℝ := { op with inverted := false, version := none } with ha0
  have size0 : a0.parameters = op.parameters := rfl
  rw [forIn_yield (round op)]
  swap
  · intro i s
    unfold round codeOf negated codeOf
    rcases approximate_unit (α := ℝ)
      ((Rs.parseInt (-2 ^ 31) (2 ^ 31 - 1) (Rs.idx s.1.parameters i).code).toOption.getD 0) with _ | ⟨to_si, unit⟩ <;>
      rfl
  have range : (Rs.rangeI 0 (Int.ofNat a0.parameters.size)).toList =
      (List.range op.parameters.size).map fun k : ℕ => (k : ℤ) := by
    rw [size0]
    simp [Rs.rangeI]
  rw [range]
  obtain ⟨q, hq, hs, hk'⟩ := rounds op a0 size0 true op.parameters.size le_rfl
  have hm : q = op.parameters.map (negated op) := by
    apply Array.ext
    · simpa using hs
    · intro k k1 k2
      have k3 : k < op.parameters.size := hs ▸ k1
      rw [hk' k k3 k1, if_pos k3, Array.getElem_map]
  dsimp only
  split_ifs <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> simp only [← ha0, hq, hm] <;> simp [ha0, Transformation.method']

theorem approximate_unit_factor (k : ℤ) (to_si : ℝ) (unit : UnitOfMeasure ℝ)
    (h : approximate_unit (α := ℝ) k = some (to_si, unit)) : unit.factor = to_si ∧ to_si ≠ 0 := by
  obtain ⟨u1, u2, u3, u4, u5, _⟩ := ProjProofs.PipeHelmert.units
  have pi := Real.pi_ne_zero
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold approximate_unit at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals simp [pure] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | rfl
    | (simp only [UnitOfMeasure.metre, one]; done)
    | (simp only [u1, u2, u3, u4, u5, one]; positivity)

/-- What `measure_in` sees in one parameter. -/
noncomputable def pick (k : ℤ) (p : Parameter ℝ) : Option (Measure ℝ) := measure_in (α := ℝ) #[p] k

theorem single {β γ : Type} (f : β → Option γ) (b : β) : #[b].findSome? f = f b := by
  rw [← Array.findSome?_toList]
  simp only [List.findSome?_cons, List.findSome?_nil]
  cases f b <;> rfl

theorem pick_other (k : ℤ) (p : Parameter ℝ) (h : ¬Parameter.epsg_code (α := ℝ) p = k) : pick k p = none := by
  unfold pick measure_in
  rw [single, if_neg h]

theorem pick_hit (k : ℤ) (p : Parameter ℝ) (m : Measure ℝ) (h : Parameter.epsg_code (α := ℝ) p = k)
    (hm : p.value = .Measure m) : pick k p = some m := by
  unfold pick measure_in
  rw [single, if_pos h]
  simp only [Parameter.value', hm]

theorem measure_in_pick (ps : Array (Parameter ℝ)) (k : ℤ) :
    measure_in (α := ℝ) ps k = ps.findSome? (pick k) := by
  have e : pick k = fun p => _ := funext fun p => by unfold pick measure_in; exact single _ p
  rw [e]
  unfold measure_in
  rfl

/-- With every parameter a measure that carries its EPSG code, the rebuilt Helmert holds, in SI units, the exact
opposite of each translation, rotation, scale and rate (codes 8605-8611, 1040-1046). -/
theorem approximate_inverse_opposite (op : Transformation ℝ) (kind : HelmertKind) (hi : op.inverted = true)
    (hk : helmert_kind (α := ℝ) op = some kind) (h3 : kind.params ≠ .Three)
    (coded : ∀ p ∈ op.parameters, Rs.eqIgnoreCase p.code_space "EPSG" = true ∧
      (∃ n, Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code = .ok n) ∧ ∃ m, p.value = .Measure m) :
    ∃ r, Transformation.approximate_inverse (α := ℝ) op = some r ∧ r.inverted = false ∧
      ∀ k to_si unit, approximate_unit (α := ℝ) k = some (to_si, unit) →
        si_value (α := ℝ) r k = -si_value (α := ℝ) op k := by
  obtain ⟨r, hr, hinv, hp, hmeth⟩ := approximate_inverse_params op kind hi hk h3
  refine ⟨r, hr, hinv, fun k to_si unit hu => ?_⟩
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  obtain ⟨hfac, hne⟩ := approximate_unit_factor k to_si unit hu
  have keep : ∀ p, (negated op p).code = p.code ∧ (negated op p).code_space = p.code_space := by
    intro p; unfold negated; split <;> exact ⟨rfl, rfl⟩
  have code_eq : ∀ p ∈ op.parameters, Parameter.epsg_code (α := ℝ) p = codeOf p ∧
      Parameter.epsg_code (α := ℝ) (negated op p) = codeOf p := by
    intro p hp'
    obtain ⟨c1, ⟨n, c2⟩, _⟩ := coded p hp'
    have : ∀ q : Parameter ℝ, q.code = p.code → q.code_space = p.code_space →
        Parameter.epsg_code (α := ℝ) q = codeOf p := by
      intro q e1 e2
      unfold Parameter.epsg_code codeOf
      simp only [Id.run, Parameter.code_space', Parameter.code', e1, e2, c1, ↓reduceIte, c2]
      rfl
    exact ⟨this p rfl rfl, this _ (keep p).1 (keep p).2⟩
  have nonempty : ∀ p ∈ op.parameters, p.code.isEmpty = false := by
    intro p hp'
    obtain ⟨_, ⟨n, c2⟩, _⟩ := coded p hp'
    by_contra h
    have e : p.code = "" := by simpa using h
    rw [e] at c2
    have : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) "" = .error () := by rfl
    rw [this] at c2; cases c2
  set newm := Measure.new (α := ℝ) (0 - numeric (α := ℝ) op k to_si) unit with hnewm
  have found : ∀ l : List (Parameter ℝ), (∀ p ∈ l, p ∈ op.parameters) →
      (l.map (negated op)).findSome? (pick k) = (l.findSome? (pick k)).map fun _ => newm := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro h
      have hp' := h p List.mem_cons_self
      obtain ⟨c1, c2⟩ := code_eq p hp'
      obtain ⟨_, _, m, hm⟩ := coded p hp'
      rw [List.map_cons, List.findSome?_cons, List.findSome?_cons]
      by_cases e : codeOf p = k
      · have nv : (negated op p).value = .Measure newm := by
          unfold negated; rw [e, hu]
        rw [pick_hit k p m (c1.trans e) hm, pick_hit k _ newm (c2.trans e) nv]
        rfl
      · rw [pick_other k p (c1.symm ▸ e), pick_other k _ (c2.symm ▸ e)]
        exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  have byName : ∀ (name : String) (ps : Array (Parameter ℝ)), (∀ p ∈ ps, p.code.isEmpty = false) →
      measure_of_method (α := ℝ) name ps k = ps.findSome? (pick k) := by
    intro name ps h
    have mi := measure_in_pick ps k
    have none' : ∀ f : Parameter ℝ → Bool, (∀ p, f p = true → p.code.isEmpty = true) → ps.find? f = none := by
      intro f hf
      rw [Array.find?_eq_none]
      intro p hp' c
      have := hf p c
      rw [h p hp'] at this; cases this
    unfold measure_of_method
    rcases hm : measure_in (α := ℝ) ps k with _ | m
    swap
    · rw [← mi, hm]
    rw [← mi, hm]
    have nf : ∀ (name' : String), ps.find? (fun p => (Parameter.code' (α := ℝ) p).isEmpty &&
        Gen.iso19111.buildop.names_match (α := ℝ) (Parameter.name' (α := ℝ) p) name') = none := by
      intro name'
      refine none' _ fun p hp' => ?_
      simp only [Bool.and_eq_true, Parameter.code'] at hp'
      exact hp'.1
    generalize Gen.iso19111.parammap.method_by_name (α := ℝ) name = o
    cases o with
    | none => rfl
    | some method =>
      simp only [bind, Option.bind, pure, nf]
      generalize method.params.find? _ = o'
      cases o' <;> rfl
  have rcodes : ∀ p ∈ r.parameters, p.code.isEmpty = false := by
    intro q hq
    rw [hp] at hq
    obtain ⟨p, hp', rfl⟩ := Array.mem_map.mp hq
    rw [(keep p).1]; exact nonempty p hp'
  have value : r.parameters.findSome? (pick k) = (op.parameters.findSome? (pick k)).map fun _ => newm := by
    rw [hp, ← Array.findSome?_toList, ← Array.findSome?_toList, Array.toList_map]
    exact found _ fun p hp' => by simpa using hp'
  have mm : ∀ t : Transformation ℝ, si_value (α := ℝ) t k =
      ((measure_of_method (α := ℝ) (Transformation.method' (α := ℝ) t).name t.parameters k).map
        (Measure.si_value (α := ℝ))).getD 0 := by
    intro t
    have z : (0.0 : ℝ) = 0 := zero_lit
    unfold si_value measure_by_code
    rw [z]
    rfl
  rw [mm r, mm op, byName _ _ rcodes, byName _ _ nonempty, value]
  have sv := mm op
  rw [byName _ _ nonempty] at sv
  rcases hm : op.parameters.findSome? (pick k) with _ | m
  · simp
  · rw [hm] at sv
    simp only [Option.map_some, Option.getD_some] at sv ⊢
    have e : newm.si_value (α := ℝ) = (0 - numeric (α := ℝ) op k to_si) * unit.factor := rfl
    rw [e, hfac, ← sv]
    have n : numeric (α := ℝ) op k to_si = si_value (α := ℝ) op k / to_si := rfl
    rw [n]
    field_simp
    ring

end ProjProofs.ExportInverse
