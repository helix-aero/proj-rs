import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # Creating an operation: `+init=`, unknown names, pipelines -/

namespace ProjModel.TxCreate

open ProjModel Gen.engine

variable {α : Type} [Num α]

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {r : γ} (h : (x >>= f) = .ok r) :
    ∃ y, x = .ok y ∧ f y = .ok r := by
  cases x with
  | error e => exact nomatch h
  | ok y => exact ⟨y, rfl, h⟩

/-- The items an expansion adds: those of the file, in order, each hidden when the key is already there. -/
def added (items : List Item) : List Item → List Item
  | [] => []
  | e :: rest =>
    let item := { e with visible := !((items.find? fun i => i.visible && decide (i.key = e.key)).isSome), used := false }
    item :: added (items ++ [item]) rest

theorem added_same (l : List Item) : ∀ items, (added items l).map (fun i => (i.key, i.value, i.text))
    = l.map fun i => (i.key, i.value, i.text) := by
  induction l with
  | nil => intro _; rfl
  | cons e l ih => intro items; simp only [added, List.map_cons, ih]

theorem expand_loop (l : List Item) : ∀ (p : Params),
    (forIn l p fun item params => (do
      let visible := !(Params.contains (α := α) params item.key)
      pure (ForInStep.yield ({ params with items := params.items.push { item with visible := visible, used := false } } : Params)))
      : Except CreateError Params) = .ok { p with items := p.items ++ (added p.items.toList l).toArray } := by
  induction l with
  | nil => intro p; simp [added]; rfl
  | cons e l ih =>
    intro p
    rw [List.forIn_cons, pure_bind]
    dsimp only
    rw [ih]
    simp only [Except.ok.injEq, Params.mk.injEq]
    apply Array.ext'
    simp [added, Params.contains, Params.lookup]

theorem expand_loop' (extra : Array Item) (p : Params) :
    (forIn extra p fun item params =>
      pure (ForInStep.yield ({ items := (params.items.push
        ({ item with visible := !(Params.contains (α := α) params item.key), used := false } : Item)) } : Params))
      : Except CreateError Params) = .ok { items := p.items ++ (added p.items.toList extra.toList).toArray } := by
  rw [← Array.forIn_toList]
  exact expand_loop (α := α) extra.toList p

/-- What an accepted `+init=` gives: the caller's parameters, then those of the definition it names, a key already
there being hidden, and every `init` taken away, the one the definition may hold included: it is not followed. -/
theorem tx_expand_init_exact (params : Params) (r : Params) (spec : String)
    (hs : Params.text (α := α) params "init" = some spec) (h : expand_init (α := α) params = .ok r) :
    ∃ definition extra, Params.parse (α := α) definition = .ok extra
      ∧ r.items.toList = (params.items.toList ++ added params.items.toList extra.items.toList).filter
        fun i => decide (i.key ≠ "init") := by
  unfold expand_init expand_init.once at h
  simp only [hs, Option.map_some] at h
  obtain ⟨definition, h1, h⟩ := bind_ok h
  obtain ⟨extra, h2, h⟩ := bind_ok h
  refine ⟨definition, extra, h2, ?_⟩
  rw [expand_loop'] at h
  cases h
  simp [Params.remove]

/-- An expansion loses no parameter the caller wrote but `init` itself: they come first, in order, unchanged. -/
theorem tx_expand_init_keeps (params r : Params) (h : expand_init (α := α) params = .ok r)
    (hi : (Params.text (α := α) params "init").isSome) :
    params.items.toList.filter (fun i => decide (i.key ≠ "init")) <+: r.items.toList ∧ ∀ i ∈ r.items.toList, i.key ≠ "init" := by
  obtain ⟨spec, hs⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨_, _, _, e⟩ := tx_expand_init_exact params r spec hs h
  rw [e]
  refine ⟨by rw [List.filter_append]; exact List.prefix_append _ _, fun i hi => by simpa using (List.mem_filter.1 hi).2⟩

/-- What the caller wrote wins over the file: a key the caller gave reads the same after the expansion. -/
theorem tx_expand_init_caller_wins (params r : Params) (h : expand_init (α := α) params = .ok r)
    (key : String) (hk : key ≠ "init") (hp : Params.contains (α := α) params key = true) :
    Params.lookup (α := α) r key = Params.lookup (α := α) params key := by
  cases hi : Params.text (α := α) params "init" with
  | none =>
    unfold expand_init expand_init.once at h
    simp only [hi, Option.map_none] at h
    cases h; rfl
  | some spec =>
    obtain ⟨_, _, _, e⟩ := tx_expand_init_exact params r spec hi h
    have filt : ∀ l : List Item, (l.filter fun i => decide (i.key ≠ "init")).find? (fun i => i.visible && decide (i.key = key))
        = l.find? fun i => i.visible && decide (i.key = key) := by
      intro l
      rw [List.find?_filter]
      congr 1
      funext i
      by_cases h : i.key = key
      · simp [h, hk]
      · simp [h]
    unfold Params.contains Params.lookup at hp
    unfold Params.lookup
    rw [← Array.find?_toList] at hp ⊢
    rw [← Array.find?_toList, e, filt, List.find?_append]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hp
    rw [hi]; rfl

/-- Without `+init=` nothing changes. -/
theorem tx_expand_init_none (params : Params) (h : Params.text (α := α) params "init" = none) :
    expand_init (α := α) params = .ok params := by
  unfold expand_init expand_init.once
  simp only [h, Option.map_none]
  rfl

/-! ## Pipelines -/

def Named (steps : Array (PipeStep α)) : Prop := ∀ s ∈ steps.toList, s.name ≠ "pipeline" ∧ s.name ≠ ""

theorem loop_ok {ε β σ : Type} (P : σ → Prop) (f : β → σ → Except ε (ForInStep σ)) (l : List β)
    (hf : ∀ b ∈ l, ∀ s, P s → ∀ r, f b s = .ok r → P r.value) :
    ∀ s, P s → ∀ r, forIn l s f = .ok r → P r := by
  induction l with
  | nil => intro s hs r h; cases h; exact hs
  | cons b l ih =>
    intro s hs r h
    rw [List.forIn_cons] at h
    obtain ⟨y, h1, h2⟩ := bind_ok h
    have := hf b (by simp) s hs y h1
    cases y with
    | done y => cases h2; exact this
    | yield y => exact ih (fun b hb => hf b (by simp [hb])) y this r h2

theorem loop_okA {ε β σ : Type} (P : σ → Prop) (f : β → σ → Except ε (ForInStep σ)) (l : Array β)
    (hf : ∀ b, ∀ s, P s → ∀ r, f b s = .ok r → P r.value) (s : σ) (hs : P s) (r : σ) (h : forIn l s f = .ok r) : P r := by
  rw [← Array.forIn_toList] at h
  exact loop_ok P f l.toList (fun b _ => hf b) s hs r h

theorem refused {ε β γ : Type} {c : Prop} [Decidable c] {e : ε} {f : β → Except ε γ} {g : Except ε γ} {p : γ}
    (h : (if c then (throw e : Except ε β) >>= f else g) = .ok p) : ¬ c ∧ g = .ok p := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact nomatch h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

theorem pick {β : Type} {c : Prop} [Decidable c] {a b r : β} (h : (if c then a else b) = r) : a = r ∨ b = r := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact .inl h
  · rw [ite_eq_right hc] at h; exact .inr h

theorem named_set (steps : Array (PipeStep α)) (h : Named steps) (i : ℤ) (s : PipeStep α)
    (e : s.name = (Rs.idx steps i).name) : Named (Rs.setIdx steps i s) := by
  intro x hx
  unfold Rs.setIdx at hx
  rw [Array.toList_setIfInBounds] at hx
  by_cases hi : i.toNat < steps.size
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h x hx
    · rw [e]
      refine h _ ?_
      unfold Rs.idx
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
      simp
  · rw [List.set_eq_of_length_le (by simpa using hi)] at hx
    exact h x hx

theorem pipeline_tail (steps : Array (PipeStep α)) (hs : Named steps) (f : Array (PipeStep α) → Except CreateError (Pipeline α))
    (p : Pipeline α) (hf : ∀ s, f s = .ok p → p.steps = s ∧ s ≠ #[]) (b : Bool)
    (h : (if b = true then
        (forIn (Rs.rangeI 0 (Int.ofNat steps.reverse.size)) steps.reverse fun i steps =>
          pure (ForInStep.yield (Rs.setIdx steps i ({ Rs.idx steps i with inverted := !(Rs.idx steps i).inverted } : PipeStep α)))) >>= f
      else f steps) = .ok p) : Named p.steps ∧ p.steps ≠ #[] := by
  have done : ∀ s, Named s → f s = .ok p → Named p.steps ∧ p.steps ≠ #[] := by
    intro s h1 h2
    obtain ⟨e, h3⟩ := hf s h2
    rw [e]; exact ⟨h1, h3⟩
  by_cases hb : b = true
  · rw [ite_eq_left hb] at h
    obtain ⟨s, h1, h2⟩ := bind_ok h
    refine done s (loop_okA Named _ _ ?_ _ ?_ _ h1) h2
    · intro i s hs r hr
      cases hr
      exact named_set s hs i _ rfl
    · intro x hx
      exact hs x (by simpa using hx)
  · rw [ite_eq_right hb] at h
    exact done _ hs h

/-- No pipeline inside a pipeline: when a pipeline is accepted, none of its steps is a pipeline and none is without
a name. -/
theorem tx_no_nested_pipeline (definition : String) (force : Gen.proj.ForceOver) (unknown : UnknownKeys) (p : Pipeline α)
    (h : build_pipeline (α := α) definition force unknown = .ok p) : Named p.steps ∧ p.steps ≠ #[] := by
  unfold build_pipeline build_pipeline.once at h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨header, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  rcases ha : Params.append (α := α) header "over" true with ⟨i, header'⟩
  rw [ha] at h
  rcases pick h with h | h
  all_goals
    obtain ⟨steps, h1, h⟩ := bind_ok h
    refine pipeline_tail steps (loop_okA Named _ _ ?_ _ ?_ _ h1) _ p ?_ _ h
    · intro chunk s hs r hr
      obtain ⟨_, -, hr⟩ := bind_ok hr
      obtain ⟨_, -, hr⟩ := bind_ok hr
      obtain ⟨_, -, hr⟩ := bind_ok hr
      obtain ⟨_, -, hr⟩ := bind_ok hr
      obtain ⟨_, -, hr⟩ := bind_ok hr
      obtain ⟨n1, hr⟩ := refused hr
      obtain ⟨n2, hr⟩ := refused hr
      obtain ⟨_, -, hr⟩ := bind_ok hr
      obtain ⟨_, -, hr⟩ := bind_ok hr
      cases hr
      intro x hx
      dsimp only [ForInStep.value] at hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hs x hx
      · exact ⟨n1, by simpa using n2⟩
    · intro x hx; simp at hx
    · intro s hs
      obtain ⟨n, hs⟩ := refused hs
      obtain ⟨_, -, hs⟩ := bind_ok hs
      obtain ⟨_, -, hs⟩ := bind_ok hs
      cases hs
      exact ⟨rfl, by simpa using n⟩

/-! ## Names -/

/-- A name that no table knows is refused, and the message says which. -/
theorem tx_unknown_name_refused (name : String) (params : Params) (frame : Frame α)
    (h1 : (catalogue (α := α)).find? (fun spec => decide (spec.name = name)) = none)
    (h2 : datum_ops.build (α := α) name params frame = .ok none)
    (h3 : (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part2.projections_build name params frame = .ok none) :
    build_step (α := α) name params frame = .error (.UnknownProj name) := by
  unfold build_step build_step.once
  simp only [h1, h2, h3]
  rfl

theorem created_deep (n : ℕ) : ∀ (definition : String) (datum : DatumMode) (force : Gen.proj.ForceOver)
    (unknown : UnknownKeys) (op : Operation α),
    (Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_Operation_create_with definition datum force unknown = .ok op →
      op.name ≠ "" := by
  induction n with
  | zero => intro _ _ _ _ _ h; exact nomatch h
  | succ n ih =>
    intro definition datum force unknown op h
    change Operation.create_with.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition datum force unknown = .ok op at h
    unfold Operation.create_with.once at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨o, -, h⟩ := bind_ok h
    cases o with
    | some step => cases h; simp
    | none =>
      obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨params, -, h⟩ := bind_ok h
      obtain ⟨-, h⟩ := refused h
      have last : ∀ (name : String) (frame : Frame α) (step : Except CreateError (Step α)) (list : Array ParamUse),
          ¬ (name.isEmpty = true) →
          (step >>= fun step => pure (Operation.mk step name (Gen.context.Context.new (α := α)) list (reads_height (α := α) name))) = .ok op →
            op.name ≠ "" := by
        intro name _ step list hn h
        obtain ⟨_, -, h⟩ := bind_ok h
        cases h
        simpa using hn
      rcases pick h with h | h
      · obtain ⟨_, -, h⟩ := bind_ok h
        cases h; simp
      rcases pick h with h | h
      · exact ih _ _ _ _ _ h
      rcases ha : Params.append (α := α) params "over" true with ⟨i, params'⟩
      rw [ha] at h
      rcases pick h with h | h
      all_goals
        obtain ⟨_, -, h⟩ := bind_ok h
        rcases pick h with h | h
        · obtain ⟨_, -, h⟩ := bind_ok h
          obtain ⟨n, h⟩ := refused h
          obtain ⟨f, -, h⟩ := bind_ok h
          rcases pick h with h | h <;> exact last _ f _ _ n h
        · obtain ⟨n, h⟩ := refused h
          obtain ⟨f, -, h⟩ := bind_ok h
          rcases pick h with h | h <;> exact last _ f _ _ n h

/-- An operation that is created always has a name: a definition that names none is refused. -/
theorem tx_created_has_name (definition : String) (datum : DatumMode) (force : Gen.proj.ForceOver)
    (unknown : UnknownKeys) (op : Operation α)
    (h : Operation.create_with (α := α) definition datum force unknown = .ok op) : op.name ≠ "" :=
  created_deep (Rs.loopFuel + 1) definition datum force unknown op h

end ProjModel.TxCreate
