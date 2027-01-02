import ProjProofs.Reals
import ProjModel.Gen.crs_text

/-! # What the searches in a WKT tree or a PROJJSON value find -/

namespace ProjModel.TxCrsTree

open ProjModel Gen.crs_text

/-- At most `n` levels of nodes. -/
def Within : ℕ → Node ℝ → Prop
  | 0, _ => False
  | n + 1, t => ∀ c, Item.Node c ∈ t.values.toList → Within n c

def kids (l : List (Item ℝ)) : List (Node ℝ) :=
  l.filterMap fun | Item.Node c => some c | _ => none

/-- The node, then the nodes under it, in the order of the text. -/
def nodes : ℕ → Node ℝ → List (Node ℝ)
  | 0, _ => []
  | n + 1, t => t :: (kids t.values.toList).flatMap (nodes n)

theorem collect_deep (n : ℕ) : ∀ m, n ≤ m → ∀ (t : Node ℝ) (kw : String) (out : Array (Node ℝ)), Within n t →
    (collect.deep (α := ℝ) m t kw out).toList
      = out.toList ++ (nodes n t).filter fun x => Rs.eqIgnoreCase x.keyword kw := by
  induction n with
  | zero => intro m _ t _ _ h; exact h.elim
  | succ n ih =>
    intro m hm t kw out h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    change (collect.once (α := ℝ) (collect.deep (α := ℝ) m) t kw out).toList = _
    have loop : ∀ (l : List (Item ℝ)) (out : Array (Node ℝ)), (∀ c, Item.Node c ∈ l → Within n c) →
        (Id.run (forIn l out fun item out => match item with
          | Item.Node child => pure (ForInStep.yield (collect.deep (α := ℝ) m child kw out))
          | _ => pure (ForInStep.yield out))).toList
        = out.toList ++ ((kids l).flatMap (nodes n)).filter fun x => Rs.eqIgnoreCase x.keyword kw := by
      intro l
      induction l with
      | nil => intro out _; simp [kids]
      | cons x l il =>
        intro out hl
        rw [List.forIn_cons]
        cases x with
        | Node c =>
          rw [pure_bind]
          dsimp only
          rw [il _ (fun c hc => hl c (by simp [hc])), ih m (by omega) c kw out (hl c (by simp))]
          simp [kids]
        | String s => rw [pure_bind]; exact il out (fun c hc => hl c (by simp [hc]))
        | Number s => rw [pure_bind]; exact il out (fun c hc => hl c (by simp [hc]))
    unfold collect.once
    by_cases hk : Rs.eqIgnoreCase t.keyword kw = true
    · have := loop t.values.toList (out.push t) h
      simp only [hk, ite_true, ← Array.forIn_toList, bind_pure]
      simp only [nodes, List.filter_cons, hk, ite_true]
      refine Eq.trans ?_ (this.trans (by simp))
      refine congrArg (fun f : Item ℝ → Array (Node ℝ) → Id (ForInStep (Array (Node ℝ))) => (Id.run (forIn t.values.toList _ f)).toList) ?_
      funext x s
      cases x <;> rfl
    · have := loop t.values.toList out h
      simp only [hk, Bool.false_eq_true, ite_false, ← Array.forIn_toList, bind_pure]
      simp only [nodes, List.filter_cons, hk, Bool.false_eq_true, ite_false]
      refine Eq.trans ?_ (this.trans (by simp))
      refine congrArg (fun f : Item ℝ → Array (Node ℝ) → Id (ForInStep (Array (Node ℝ))) => (Id.run (forIn t.values.toList _ f)).toList) ?_
      funext x s
      cases x <;> rfl

theorem has_deep (n : ℕ) : ∀ m, n ≤ m → ∀ (t : Node ℝ) (kw : String), Within n t →
    has_keyword.deep (α := ℝ) m t kw = (nodes n t).any fun x => Rs.eqIgnoreCase x.keyword kw := by
  induction n with
  | zero => intro m _ t _ h; exact h.elim
  | succ n ih =>
    intro m hm t kw h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    change has_keyword.once (α := ℝ) (has_keyword.deep (α := ℝ) m) t kw = _
    have loop : ∀ (l : List (Item ℝ)), (∀ c, Item.Node c ∈ l → Within n c) →
        l.any (fun item => match item with | Item.Node child => has_keyword.deep (α := ℝ) m child kw | _ => false)
        = ((kids l).flatMap (nodes n)).any fun x => Rs.eqIgnoreCase x.keyword kw := by
      intro l
      induction l with
      | nil => intro _; simp [kids]
      | cons x l il =>
        intro hl
        have il := il (fun c hc => hl c (by simp [hc]))
        rw [List.any_cons, il]
        cases x with
        | Node c => dsimp only; rw [ih m (by omega) c kw (hl c (by simp))]; simp [kids]
        | String s => simp [kids]
        | Number s => simp [kids]
    unfold has_keyword.once
    by_cases hk : Rs.eqIgnoreCase t.keyword kw = true
    · simp [nodes, hk, Id.run, pure]
    · have := loop t.values.toList h
      rw [Array.any_toList] at this
      simp only [hk, nodes, List.any_cons, Bool.false_or, ← this, Bool.false_eq_true, ite_false]
      refine congrArg (fun f : Item ℝ → Bool => t.values.any f) ?_
      funext x
      cases x <;> rfl

/-- `find_all` gives every node of the tree whose keyword is the one asked, case apart, the root included, in the
order of the text, and nothing else. -/
theorem tx_find_all_exact (n : ℕ) (hn : n ≤ Rs.loopFuel) (t : Node ℝ) (ht : Within n t) (kw : String) :
    (find_all (α := ℝ) t kw).toList = (nodes n t).filter fun x => Rs.eqIgnoreCase x.keyword kw := by
  have := collect_deep n (Rs.loopFuel + 1) (by omega) t kw #[] ht
  exact this.trans (by simp)

/-- `has_keyword` says yes exactly when a node of the tree has the keyword, case apart, at any level. -/
theorem tx_has_keyword_iff (n : ℕ) (hn : n ≤ Rs.loopFuel) (t : Node ℝ) (ht : Within n t) (kw : String) :
    has_keyword (α := ℝ) t kw = true ↔ ∃ x ∈ nodes n t, Rs.eqIgnoreCase x.keyword kw = true := by
  have := has_deep n (Rs.loopFuel + 1) (by omega) t kw ht
  rw [show has_keyword (α := ℝ) t kw = _ from this, List.any_eq_true]

/-- The two searches agree. -/
theorem tx_has_keyword_find_all (n : ℕ) (hn : n ≤ Rs.loopFuel) (t : Node ℝ) (ht : Within n t) (kw : String) :
    has_keyword (α := ℝ) t kw = true ↔ find_all (α := ℝ) t kw ≠ #[] := by
  rw [tx_has_keyword_iff n hn t ht, Ne, ← Array.toList_eq_nil_iff, tx_find_all_exact n hn t ht, List.filter_eq_nil_iff]
  push Not
  rfl

/-! ## The first ellipsoid of a PROJJSON value -/

/-- What an object says of an ellipsoid by its own keys. -/
noncomputable def ownShape : Value ℝ → Option (Shape ℝ)
  | .Object o => ((Object.get (α := ℝ) o "semi_major_axis").bind (Value.as_f64 (α := ℝ))).bind fun axis =>
      Shape.new (α := ℝ) axis ((Object.get (α := ℝ) o "inverse_flattening").bind (Value.as_f64 (α := ℝ)))
        ((Object.get (α := ℝ) o "semi_minor_axis").bind (Value.as_f64 (α := ℝ)))
  | _ => none

def under : Value ℝ → List (Value ℝ)
  | .Object o => o.f0.toList.map (·.2)
  | .Array a => a.toList
  | _ => []

def Shallow : ℕ → Value ℝ → Prop
  | 0, _ => False
  | n + 1, v => ∀ c ∈ under v, Shallow n c

/-- The value, then what it holds, in the order of the text. -/
def parts : ℕ → Value ℝ → List (Value ℝ)
  | 0, _ => []
  | n + 1, v => v :: (under v).flatMap (parts n)

theorem walk_found (r) (v : Value ℝ) (s : Shape ℝ) : walk_ellipsoid.once (α := ℝ) r v (some s) = some s := by
  unfold walk_ellipsoid.once; rfl

theorem walk_deep (n : ℕ) : ∀ m, n ≤ m → ∀ (v : Value ℝ) (found : Option (Shape ℝ)), Shallow n v →
    walk_ellipsoid.deep (α := ℝ) m v found = found.or ((parts n v).findSome? ownShape) := by
  induction n with
  | zero => intro m _ v _ h; exact h.elim
  | succ n ih =>
    intro m hm v found h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    change walk_ellipsoid.once (α := ℝ) (walk_ellipsoid.deep (α := ℝ) m) v found = _
    cases found with
    | some s => rw [walk_found]; rfl
    | none =>
      have loop : ∀ (l : List (Value ℝ)) (f : Option (Shape ℝ)), (∀ c ∈ l, Shallow n c) →
          Id.run (forIn l f fun c f => pure (ForInStep.yield (walk_ellipsoid.deep (α := ℝ) m c f)))
            = f.or ((l.flatMap (parts n)).findSome? ownShape) := by
        intro l
        induction l with
        | nil => intro f _; simp
        | cons c l il =>
          intro f hl
          rw [List.forIn_cons, pure_bind]
          dsimp only
          rw [il _ (fun c hc => hl c (by simp [hc])), ih m (by omega) c f (hl c (by simp))]
          simp [List.findSome?_append, Option.or_assoc]
      have loop2 : ∀ (l : List (String × Value ℝ)) (f : Option (Shape ℝ)), (∀ c ∈ l.map (·.2), Shallow n c) →
          Id.run (forIn l f fun c f => pure (ForInStep.yield (walk_ellipsoid.deep (α := ℝ) m c.2 f)))
            = f.or (((l.map (·.2)).flatMap (parts n)).findSome? ownShape) := by
        intro l f hl
        rw [← loop (l.map (·.2)) f hl, List.forIn_map]
      rw [Option.none_or, parts, List.findSome?_cons]
      unfold walk_ellipsoid.once
      cases v with
      | Object o =>
        have := loop2 o.f0.toList none (by simpa [Shallow, under] using h)
        simp only [Array.forIn_toList, Option.none_or] at this
        simp only [ownShape, under, Option.isSome_none, Bool.false_eq_true, ite_false, bind_pure]
        generalize (Object.get (α := ℝ) o "semi_major_axis").bind (Value.as_f64 (α := ℝ)) = x
        cases x with
        | none => exact this
        | some axis =>
          simp only [Option.bind_some]
          generalize Shape.new (α := ℝ) axis _ _ = y
          cases y with
          | none => exact this
          | some shape => rfl
      | Array a =>
        have := loop a.toList none (by simpa [Shallow, under] using h)
        simp only [Array.forIn_toList, Option.none_or] at this
        simp only [ownShape, under]
        exact this
      | _ => simp [ownShape, under]

/-- Among the ellipsoids an object of the value can say by its own keys, the walk gives the first in the order of
the text; it finds none only if there is none. -/
theorem tx_walk_first_ellipsoid (n : ℕ) (hn : n ≤ Rs.loopFuel) (v : Value ℝ) (hv : Shallow n v) :
    walk_ellipsoid (α := ℝ) v none = (parts n v).findSome? ownShape :=
  walk_deep n (Rs.loopFuel + 1) (by omega) v none hv

/-! ## The depth of what is read -/

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {r : γ} (h : (x >>= f) = .ok r) :
    ∃ y, x = .ok y ∧ f y = .ok r := by
  cases x with
  | error e => exact nomatch h
  | ok y => exact ⟨y, rfl, h⟩

theorem refused {ε β γ : Type} {c : Prop} [Decidable c] {e : ε} {f : β → Except ε γ} {g : Except ε γ} {p : γ}
    (h : (if c then (throw e : Except ε β) >>= f else g) = .ok p) : ¬ c ∧ g = .ok p := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact nomatch h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

theorem pick {β : Type} {c : Prop} [Decidable c] {a b r : β} (h : (if c then a else b) = r) : a = r ∨ b = r := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact .inl h
  · rw [ite_eq_right hc] at h; exact .inr h

theorem map_ok {β γ σ : Type} {x : Except String (β × σ)} {f : β → γ} {r : γ}
    (h : Except.map f (Except.map (fun x => x.1) x) = .ok r) : ∃ v s, x = .ok (v, s) ∧ f v = r := by
  rcases x with e | ⟨v, s⟩
  · exact nomatch h
  · exact ⟨v, s, rfl, by simpa [Except.map] using h⟩

theorem loop_ok {ε β σ : Type} (P : σ → Prop) (f : β → σ → Except ε (ForInStep σ)) (l : List β)
    (hf : ∀ b, ∀ s, P s → ∀ r, f b s = .ok r → P r.value) :
    ∀ s, P s → ∀ r, forIn l s f = .ok r → P r := by
  induction l with
  | nil => intro s hs r h; cases h; exact hs
  | cons b l ih =>
    intro s hs r h
    rw [List.forIn_cons] at h
    obtain ⟨y, h1, h2⟩ := bind_ok h
    have := hf b s hs y h1
    cases y with
    | done y => cases h2; exact this
    | yield y => exact ih y this r h2

def Gives {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ r, x = .ok r → P r

theorem gives_bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {f : β → Except ε γ} (h : ∀ y, Gives P (f y)) :
    Gives P (x >>= f) := by
  intro r hr
  obtain ⟨y, -, hr⟩ := bind_ok hr
  exact h y r hr

theorem gives_ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h : Gives P x) (k : Gives P y) :
    Gives P (if c then x else y) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h
  · rw [ite_eq_right hc]; exact k

theorem gives_pure {ε β : Type} {P : β → Prop} {x : β} (h : P x) : Gives P (pure x : Except ε β) := by
  intro r hr; cases hr; exact h

theorem number_read (p : JsonParser) : Gives (fun r => ∃ x, r.1 = .Number x) (JsonParser.number (α := ℝ) p) := by
  unfold JsonParser.number
  dsimp only
  repeat' first
    | with_reducible exact gives_pure ⟨_, rfl⟩
    | with_reducible apply gives_ite
    | (with_reducible apply gives_bind; intro _)

theorem fst_ok {β σ : Type} {x : Except String (β × σ)} {v : β} (h : Except.map (fun x => x.1) x = .ok v) :
    ∃ s, x = .ok (v, s) := by
  rcases x with e | ⟨a, b⟩
  · exact nomatch h
  · cases h; exact ⟨_, rfl⟩

macro "through " h:ident : tactic =>
  `(tactic| (
    obtain ⟨_, k, $h⟩ := bind_ok $h
    cases $h:ident
    obtain ⟨_, $h⟩ := fst_ok k))

theorem literal_read (p s : JsonParser) (t : Array Int) (w v : Value ℝ) (h : JsonParser.literal (α := ℝ) p t w = .ok (v, s)) :
    v = w := by
  unfold JsonParser.literal at h
  rcases pick h with h | h
  · cases h; rfl
  · exact nomatch h

theorem flat (v : Value ℝ) (h : under v = []) (n : ℕ) : Shallow (n + 1) v := by
  intro c hc; rw [h] at hc; simp at hc

theorem read_deep (m : ℕ) : ∀ (p s : JsonParser) (d : ℕ) (v : Value ℝ), d ≤ 32 →
    ((JsonParser.array.deep (α := ℝ) m ()).crs_text_JsonParser_array p d = .ok (v, s) → Shallow (33 - d) v)
    ∧ ((JsonParser.array.deep (α := ℝ) m ()).crs_text_JsonParser_object p d = .ok (v, s) → Shallow (33 - d) v)
    ∧ ((JsonParser.array.deep (α := ℝ) m ()).crs_text_JsonParser_value p d = .ok (v, s) → Shallow (33 - d) v) := by
  induction m with
  | zero =>
    intro p s d v _
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> cases h
  | succ m ih =>
    intro p s d v hd
    have next : ∀ p s v, (JsonParser.array.deep (α := ℝ) m ()).crs_text_JsonParser_value p ((d : ℤ) + 1) = .ok (v, s) →
        Shallow (32 - d) v := by
      intro p s v h
      by_cases hd2 : d + 1 ≤ 32
      · have := (ih p s (d + 1) v hd2).2.2 (by push_cast; exact h)
        rwa [show 33 - (d + 1) = 32 - d by omega] at this
      · exfalso
        cases m with
        | zero => exact nomatch h
        | succ m =>
          change JsonParser.value.once (α := ℝ) _ p _ = _ at h
          unfold JsonParser.value.once at h
          exact (refused h).1 (by omega)
    rw [show 33 - d = (32 - d) + 1 by omega]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · clear ih
      change JsonParser.array.once (α := ℝ) _ p _ = _ at h
      unfold JsonParser.array.once at h
      obtain ⟨q, -, h⟩ := bind_ok h
      dsimp only at h
      rcases pick h with h | h
      · cases h; exact flat _ rfl _
      · obtain ⟨r, h1, h⟩ := bind_ok h
        have := loop_ok (fun s : JsonParser × Array (Value ℝ) => ∀ c ∈ s.2.toList, Shallow (32 - d) c) _ _ ?_ _ ?_ _ (by
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1; exact h1)
        · cases h; exact this
        · intro _ s hs t ht
          obtain ⟨⟨w, q2⟩, h3, ht⟩ := bind_ok ht
          have hw := next _ _ _ h3
          have push : ∀ c ∈ (s.2.push w).toList, Shallow (32 - d) c := by
            intro c hc
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hs c hc
            · exact hw
          dsimp only at ht
          split at ht
          · cases ht; exact push
          · cases ht; exact push
          · exact nomatch ht
        · intro c hc; simp at hc
    · clear ih
      change JsonParser.object.once (α := ℝ) _ p _ = _ at h
      unfold JsonParser.object.once at h
      obtain ⟨q, -, h⟩ := bind_ok h
      dsimp only at h
      rcases pick h with h | h
      · cases h; exact flat _ rfl _
      · obtain ⟨r, h1, h⟩ := bind_ok h
        have := loop_ok (fun s : JsonParser × Array (String × Value ℝ) => ∀ c ∈ s.2.toList, Shallow (32 - d) c.2) _ _ ?_ _ ?_ _ (by
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1; exact h1)
        · cases h
          intro c hc
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
          exact this x hx
        · intro _ s hs t ht
          obtain ⟨⟨key, q1⟩, -, ht⟩ := bind_ok ht
          obtain ⟨q2, -, ht⟩ := bind_ok ht
          obtain ⟨⟨w, q3⟩, h3, ht⟩ := bind_ok ht
          have hw := next _ _ _ h3
          have push : ∀ c ∈ (s.2.push (key, w)).toList, Shallow (32 - d) c.2 := by
            intro c hc
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hs c hc
            · exact hw
          dsimp only at ht
          split at ht
          · cases ht; exact push
          · cases ht; exact push
          · exact nomatch ht
        · intro c hc; simp at hc
    · change JsonParser.value.once (α := ℝ) _ p _ = _ at h
      unfold JsonParser.value.once at h
      obtain ⟨-, h⟩ := refused h
      dsimp only at h
      split at h
      · split at h <;> through h <;>
          exact (show 33 - d = (32 - d) + 1 by omega) ▸ (ih _ _ d _ hd).2.1 h
      · split at h <;> through h <;>
          exact (show 33 - d = (32 - d) + 1 by omega) ▸ (ih _ _ d _ hd).1 h
      · obtain ⟨_, -, h⟩ := bind_ok h
        cases h; exact flat _ rfl _
      · split at h <;> through h <;> cases literal_read _ _ _ _ _ h <;> exact flat _ rfl _
      · split at h <;> through h <;> cases literal_read _ _ _ _ _ h <;> exact flat _ rfl _
      · split at h <;> through h <;> cases literal_read _ _ _ _ _ h <;> exact flat _ rfl _
      · rcases pick h with h | h
        · split at h <;> through h <;> obtain ⟨x, rfl⟩ := number_read _ _ h <;> exact flat _ rfl _
        · exact nomatch h
      · exact nomatch h

/-- What `parse_json` accepts has at most 33 levels of values: a deeper text is refused, it does not exhaust the
stack. -/
theorem tx_json_read_depth (text : String) (v : Value ℝ) (h : parse_json (α := ℝ) text = .ok v) : Shallow 33 v := by
  unfold parse_json at h
  obtain ⟨⟨w, s⟩, h1, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨-, h⟩ := refused h
  cases h
  exact (read_deep (Rs.loopFuel + 1) _ _ 0 _ (by omega)).2.2 h1

/-- For every PROJJSON text that is read, the walk finds the first ellipsoid of the text, or none if there is none. -/
theorem tx_read_first_ellipsoid (text : String) (v : Value ℝ) (h : parse_json (α := ℝ) text = .ok v) :
    walk_ellipsoid (α := ℝ) v none = (parts 33 v).findSome? ownShape :=
  tx_walk_first_ellipsoid 33 (by unfold Rs.loopFuel; omega) v (tx_json_read_depth text v h)

end ProjModel.TxCrsTree
