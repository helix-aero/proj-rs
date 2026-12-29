import ProjProofs.Reals
import ProjModel.Gen.projsync

/-! # The bounding box `projsync` takes from the coordinates of a GeoJSON geometry -/

namespace ProjModel.TxSyncBox

open ProjModel Gen.projsync

def IsList : Json ℝ → Prop
  | .Array _ => True
  | _ => False

/-- The value is a position: two numbers. -/
def position : Array (Json ℝ) → Option (ℝ × ℝ)
  | ⟨[.Number x _, .Number y _]⟩ => some (x, y)
  | _ => none

/-- Lists inside lists, at most `n` deep. -/
def Within : ℕ → Json ℝ → Prop
  | 0, _ => False
  | n + 1, .Array items => ∀ c ∈ items.toList, IsList c → Within n c
  | _ + 1, _ => True

/-- The positions of the geometry, in order. -/
def points : ℕ → Json ℝ → List (ℝ × ℝ)
  | 0, _ => []
  | n + 1, .Array items => match position items with
    | some p => [p]
    | none => items.toList.flatMap (points n)
  | _ + 1, _ => []

/-- `b` is the smallest box around `l`: west, south, east, north. No point, no box. -/
def Box (b : Array ℝ) (l : List (ℝ × ℝ)) : Prop :=
  (b = #[] ∧ l = []) ∨ ∃ w s e n, b = #[w, s, e, n]
    ∧ (∀ p ∈ l, w ≤ p.1 ∧ p.1 ≤ e ∧ s ≤ p.2 ∧ p.2 ≤ n)
    ∧ (∃ p ∈ l, p.1 = w) ∧ (∃ p ∈ l, p.2 = s) ∧ (∃ p ∈ l, p.1 = e) ∧ (∃ p ∈ l, p.2 = n)

theorem points_flat (n : ℕ) (c : Json ℝ) (h : ¬ IsList c) : points n c = [] := by
  cases n with
  | zero => rfl
  | succ n => cases c <;> first | rfl | exact (h trivial).elim

theorem box_merge {w s e n w' s' e' n' : ℝ} {l l' : List (ℝ × ℝ)} (h : Box #[w, s, e, n] l) (h' : Box #[w', s', e', n'] l') :
    Box #[min w w', min s s', max e e', max n n'] (l ++ l') := by
  rcases h with ⟨h, _⟩ | ⟨_, _, _, _, h0, h1, h2, h3, h4, h5⟩
  · simp at h
  rcases h' with ⟨h, _⟩ | ⟨_, _, _, _, k0, k1, k2, k3, k4, k5⟩
  · simp at h
  simp only [Array.mk.injEq, List.cons.injEq, and_true] at h0 k0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := k0
  refine .inr ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨a, b, c, d⟩ := h1 p hp
      exact ⟨(min_le_left _ _).trans a, b.trans (le_max_left _ _), (min_le_left _ _).trans c, d.trans (le_max_left _ _)⟩
    · obtain ⟨a, b, c, d⟩ := k1 p hp
      exact ⟨(min_le_right _ _).trans a, b.trans (le_max_right _ _), (min_le_right _ _).trans c, d.trans (le_max_right _ _)⟩
  · obtain ⟨p, hp, rfl⟩ := h2; obtain ⟨q, hq, rfl⟩ := k2
    rcases min_choice p.1 q.1 with h | h <;> rw [h]
    · exact ⟨p, by simp [hp], rfl⟩
    · exact ⟨q, by simp [hq], rfl⟩
  · obtain ⟨p, hp, rfl⟩ := h3; obtain ⟨q, hq, rfl⟩ := k3
    rcases min_choice p.2 q.2 with h | h <;> rw [h]
    · exact ⟨p, by simp [hp], rfl⟩
    · exact ⟨q, by simp [hq], rfl⟩
  · obtain ⟨p, hp, rfl⟩ := h4; obtain ⟨q, hq, rfl⟩ := k4
    rcases max_choice p.1 q.1 with h | h <;> rw [h]
    · exact ⟨p, by simp [hp], rfl⟩
    · exact ⟨q, by simp [hq], rfl⟩
  · obtain ⟨p, hp, rfl⟩ := h5; obtain ⟨q, hq, rfl⟩ := k5
    rcases max_choice p.2 q.2 with h | h <;> rw [h]
    · exact ⟨p, by simp [hp], rfl⟩
    · exact ⟨q, by simp [hq], rfl⟩

noncomputable def step (r : Json ℝ → Array ℝ) (item : Json ℝ) (result : Array ℝ) : Array ℝ :=
  if ¬ ((match item with | Json.Array _ => true | _ => false) = true) then result else
  let sub := r item
  if (Int.ofNat sub.size) ≠ (4 : Int) then result else
  if result.isEmpty = true then sub else
  let a := Rs.setIdx result (0 : Int) (Num.min (Rs.idx result (0 : Int)) (Rs.idx sub (0 : Int)))
  let b := Rs.setIdx a (1 : Int) (Num.min (Rs.idx a (1 : Int)) (Rs.idx sub (1 : Int)))
  let c := Rs.setIdx b (2 : Int) (Num.max (Rs.idx b (2 : Int)) (Rs.idx sub (2 : Int)))
  Rs.setIdx c (3 : Int) (Num.max (Rs.idx c (3 : Int)) (Rs.idx sub (3 : Int)))

theorem box_step (r : Json ℝ → Array ℝ) (item : Json ℝ) (b : Array ℝ) (l l' : List (ℝ × ℝ)) (h : Box b l)
    (h1 : IsList item → Box (r item) l') (h2 : ¬ IsList item → l' = []) : Box (step r item b) (l ++ l') := by
  unfold step
  by_cases hi : IsList item
  · rw [ite_eq_right (by cases item <;> simp_all [IsList])]
    dsimp only
    rcases h1 hi with ⟨e, rfl⟩ | ⟨w', s', e', n', e, k⟩
    · rw [e]; simpa using h
    · have k' : Box #[w', s', e', n'] l' := .inr ⟨_, _, _, _, rfl, k⟩
      rw [e, ite_eq_right (by simp)]
      rcases h with ⟨rfl, rfl⟩ | ⟨w, s, e, n, rfl, h⟩
      · simpa using k'
      · rw [ite_eq_right (by simp)]
        exact box_merge (.inr ⟨_, _, _, _, rfl, h⟩) k'
  · rw [ite_eq_left (by cases item <;> simp_all [IsList]), h2 hi]; simpa using h

theorem box_deep (n : ℕ) : ∀ m, n ≤ m → ∀ json, Within n json → Box (get_bbox.deep (α := ℝ) m json) (points n json) := by
  induction n with
  | zero => intro m _ json h; exact h.elim
  | succ n ih =>
    intro m hm json h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    change Box (get_bbox.once (α := ℝ) (get_bbox.deep (α := ℝ) m) json) _
    cases json with
    | Array items =>
      have loop : ∀ (l : List (Json ℝ)) (b : Array ℝ) (q : List (ℝ × ℝ)), (∀ c ∈ l, IsList c → Within n c) → Box b q →
          Box (l.foldl (fun b c => step (get_bbox.deep (α := ℝ) m) c b) b) (q ++ l.flatMap (points n)) := by
        intro l
        induction l with
        | nil => intro b q _ h; simpa using h
        | cons c l il =>
          intro b q hl hb
          have := il _ (q ++ points n c) (fun d hd => hl d (by simp [hd]))
            (box_step (get_bbox.deep (α := ℝ) m) c b q (points n c) hb (fun hi => ih m (by omega) c (hl c (by simp) hi))
              (points_flat n c))
          simpa using this
      cases hp : position items with
      | some p =>
        have e : ∃ x u y v, items = #[.Number x u, .Number y v] ∧ p = (x, y) := by
          unfold position at hp
          split at hp
          · rename_i x u y v
            exact ⟨x, u, y, v, rfl, by simpa using hp.symm⟩
          · simp at hp
        obtain ⟨x, u, y, v, rfl, rfl⟩ := e
        have e2 : points (n + 1) (.Array #[.Number x u, .Number y v]) = [(x, y)] := rfl
        rw [e2]
        refine .inr ⟨x, y, x, y, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
      | none =>
        have e2 : points (n + 1) (.Array items) = items.toList.flatMap (points n) := by simp only [points, hp]
        rw [e2]
        have := loop items.toList #[] [] h (.inl ⟨rfl, rfl⟩)
        rw [List.nil_append] at this
        refine (congrArg (Box · _) ?_).mpr this
        unfold get_bbox.once
        dsimp only
        rw [ite_eq_right]
        · rw [Array.foldl_toList]
          have key := Array.forIn_pure_yield_eq_foldl (m := Id) (xs := items)
            (f := fun c b => step (get_bbox.deep (α := ℝ) m) c b) (init := #[])
          refine Eq.trans ?_ (congrArg Id.run key)
          rw [bind_pure]
          refine congrArg (fun f : Json ℝ → Array ℝ → Id (ForInStep (Array ℝ)) => Id.run (forIn items #[] f)) ?_
          funext c b
          unfold step
          cases c with
          | Array f =>
            simp only [not_true_eq_false, ite_false]
            split
            · rfl
            · split <;> rfl
          | _ => rfl
        · intro hc
          obtain ⟨h1, h2, h3⟩ := hc
          obtain ⟨a, b, rfl⟩ : ∃ a b, items = #[a, b] := by
            obtain ⟨l⟩ := items
            match l, h1 with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          clear this loop h ih e2
          cases a <;> cases b <;> first
            | (simp [position] at hp; done)
            | (exact Bool.false_ne_true h2)
            | (exact Bool.false_ne_true h3)
    | _ => exact .inl ⟨rfl, rfl⟩

/-- The box of a geometry holds every position of it (a position is two numbers), each side touches one, and there
is no box exactly when there is no position. A position with an altitude counts for nothing. -/
theorem tx_bbox_tight (n : ℕ) (hn : n ≤ Rs.loopFuel) (json : Json ℝ) (h : Within n json) :
    Box (get_bbox (α := ℝ) json) (points n json) := box_deep n (Rs.loopFuel + 1) (by omega) json h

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

theorem number_read (p : Reader) : Gives (fun r => ∃ x u, r.1 = .Number x u) (Reader.number (α := ℝ) p) := by
  unfold Reader.number
  dsimp only
  repeat' first
    | with_reducible exact gives_pure ⟨_, _, rfl⟩
    | with_reducible apply gives_ite
    | (with_reducible apply gives_bind; intro _)

theorem str_ok {x : Except String String} {v : Json ℝ} (h : Except.map Json.Str x = .ok v) : ∃ t, v = .Str t := by
  cases x with
  | error e => exact nomatch h
  | ok t => cases h; exact ⟨t, rfl⟩

theorem literal_read (p s : Reader) (t : String) (w v : Json ℝ) (h : Reader.literal (α := ℝ) p t w = .ok (v, s)) :
    v = w := by
  unfold Reader.literal at h
  rcases pick h with h | h
  · cases h; rfl
  · exact nomatch h

theorem enter_ok (p : Reader) (d : ℤ) (u : Unit) (h : Reader.enter (α := ℝ) p d = .ok u) : d < 128 := by
  unfold Reader.enter at h
  by_cases hd : d ≥ MAX_DEPTH (α := ℝ)
  · rw [ite_eq_left hd] at h; exact nomatch h
  · exact not_le.1 hd

/-- A list at depth `d` holds values read at the same depth. -/
theorem read_deep (m : ℕ) : ∀ (p s : Reader) (d : ℕ) (v : Json ℝ),
    ((Reader.array.deep (α := ℝ) m ()).projsync_Reader_array p d = .ok (v, s) → d < 128 ∧ Within (129 - d) v)
    ∧ ((Reader.array.deep (α := ℝ) m ()).projsync_Reader_object p d = .ok (v, s) → d < 128 ∧ Within (129 - d) v)
    ∧ (d < 128 → (Reader.array.deep (α := ℝ) m ()).projsync_Reader_value p d = .ok (v, s) → Within (128 - d) v) := by
  induction m with
  | zero =>
    intro p s d v
    refine ⟨fun h => ?_, fun h => ?_, fun _ h => ?_⟩ <;> cases h
  | succ m ih =>
    intro p s d v
    refine ⟨fun h => ?_, fun h => ?_, fun hd h => ?_⟩
    · change Reader.array.once (α := ℝ) _ p _ = _ at h
      unfold Reader.array.once at h
      obtain ⟨_, hd, h⟩ := bind_ok h
      have hd : d < 128 := by exact_mod_cast enter_ok _ _ _ hd
      refine ⟨hd, ?_⟩
      rw [show 129 - d = (128 - d) + 1 by omega]
      dsimp only at h
      rcases pick h with h | h
      · cases h; intro c hc; simp at hc
      · obtain ⟨r, h1, h⟩ := bind_ok h
        have := loop_ok (fun s : Option (Json ℝ × Reader) × Reader × Array (Json ℝ) =>
            (∀ c ∈ s.2.2.toList, Within (128 - d) c) ∧ ∀ x, s.1 = some x → Within ((128 - d) + 1) x.1) _ _ ?_ _ ?_ _ (by
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1; exact h1)
        · obtain ⟨o, r⟩ := r
          cases o with
          | none => exact nomatch h
          | some x => cases h; exact this.2 _ rfl
        · intro _ s hs t ht
          obtain ⟨⟨w, q2⟩, h3, ht⟩ := bind_ok ht
          have hw := (ih _ _ d _).2.2 hd h3
          have push : ∀ c ∈ (s.2.2.push w).toList, Within (128 - d) c := by
            intro c hc
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hs.1 c hc
            · exact hw
          dsimp only at ht
          split at ht
          · cases ht; exact ⟨push, by simp⟩
          · cases ht; exact ⟨push, fun x hx => by cases hx; exact fun c hc _ => push c hc⟩
          · exact nomatch ht
        · exact ⟨fun c hc => by simp at hc, by simp⟩
    · change Reader.object.once (α := ℝ) _ p _ = _ at h
      unfold Reader.object.once at h
      obtain ⟨_, hd, h⟩ := bind_ok h
      have hd : d < 128 := by exact_mod_cast enter_ok _ _ _ hd
      refine ⟨hd, ?_⟩
      rw [show 129 - d = (128 - d) + 1 by omega]
      dsimp only at h
      rcases pick h with h | h
      · cases h; trivial
      · obtain ⟨r, h1, h⟩ := bind_ok h
        have := loop_ok (fun s : Option (Json ℝ × Reader) × Reader × Array (String × Json ℝ) =>
            ∀ x, s.1 = some x → Within ((128 - d) + 1) x.1) _ _ ?_ _ ?_ _ (by
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1; exact h1)
        · obtain ⟨o, r⟩ := r
          cases o with
          | none => exact nomatch h
          | some x => cases h; exact this _ rfl
        · intro _ s hs t ht
          obtain ⟨-, ht⟩ := refused ht
          obtain ⟨_, -, ht⟩ := bind_ok ht
          obtain ⟨-, ht⟩ := refused ht
          obtain ⟨_, -, ht⟩ := bind_ok ht
          split at ht
          · cases ht; simp
          · cases ht; intro x hx; cases hx; trivial
          · exact nomatch ht
        · simp
    · change Reader.value.once (α := ℝ) _ p _ = _ at h
      unfold Reader.value.once at h
      rw [show 128 - d = (127 - d) + 1 by omega]
      have step : ∀ v, d + 1 < 128 ∧ Within (129 - (d + 1)) v → Within ((127 - d) + 1) v := by
        intro v h
        rw [show (127 - d) + 1 = 129 - (d + 1) by omega]; exact h.2
      dsimp only at h
      split at h
      · split at h <;> through h <;> exact step _ ((ih _ _ (d + 1) _).2.1 (by push_cast; exact h))
      · split at h <;> through h <;> exact step _ ((ih _ _ (d + 1) _).1 (by push_cast; exact h))
      · split at h <;> (
          obtain ⟨_, k, h⟩ := bind_ok h
          cases h
          obtain ⟨t, rfl⟩ := str_ok k
          trivial)
      · split at h <;> through h <;> cases literal_read _ _ _ _ _ h <;> trivial
      · split at h <;> through h <;> cases literal_read _ _ _ _ _ h <;> trivial
      · split at h <;> through h <;> cases literal_read _ _ _ _ _ h <;> trivial
      · rcases pick h with h | h
        · split at h <;> through h <;> obtain ⟨x, u, rfl⟩ := number_read _ _ h <;> trivial
        · exact nomatch h
      · exact nomatch h

/-- What `Json::parse` accepts has at most 128 levels of lists: a deeper text is refused. -/
theorem tx_sync_read_depth (text : String) (v : Json ℝ) (h : Json.parse (α := ℝ) text = .ok v) : Within 128 v := by
  unfold Json.parse at h
  obtain ⟨⟨w, s⟩, h1, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨-, h⟩ := refused h
  cases h
  exact (read_deep (Rs.loopFuel + 1) _ _ 0 _).2.2 (by omega) h1

/-- For every value that is read, the box is the smallest one around its positions. -/
theorem tx_read_bbox_tight (text : String) (v : Json ℝ) (h : Json.parse (α := ℝ) text = .ok v) :
    Box (get_bbox (α := ℝ) v) (points 128 v) :=
  tx_bbox_tight 128 (by unfold Rs.loopFuel; omega) v (tx_sync_read_depth text v h)

end ProjModel.TxSyncBox
