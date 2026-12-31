import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.public'.s07

/-! # The grids given to callers: a value read is the one of the node asked for, no-data is said -/

namespace ProjModel.Gen.projections.gridshift.public'.GrPublic

open ProjModel ProjModel.Gen.projections.gridshift

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {α : Type} [Num α]

/-- An index that an `i32` holds. -/
def InI32 (x : Int) : Prop := -2 ^ 31 ≤ x ∧ x ≤ 2 ^ 31 - 1

theorem read_samples_eq {T : Type} [Inhabited T] (body : Unit → Option T) :
    tiles.read_samples (α := α) body = body () := by
  cases h : body () <;> simp [tiles.read_samples, tiles.with_tiles, h, Except.toOption]

/-- **`value_at` gives the sample of the node asked for**, or nothing: a value comes from `Node.value` at the very same
column, row and band, never from another node; only the null grid answers zero. -/
theorem value_at_spec (g : Grid α) (x y sample : Int) (v : α) :
    g.value_at x y sample = some v ↔
      (g.node' = none ∧ v = 0.0) ∨ ∃ n, g.node' = some n ∧ InI32 x ∧ InI32 y ∧ n.value sample x y = some v := by
  unfold Grid.value_at InI32
  cases hn : g.node' with
  | none => simp [eq_comm]
  | some n =>
    by_cases hx : -2 ^ 31 ≤ x ∧ x ≤ 2 ^ 31 - 1
    · by_cases hy : -2 ^ 31 ≤ y ∧ y ≤ 2 ^ 31 - 1
      · rw [if_pos hx, if_pos hy]
        simp only [Except.toOption, read_samples_eq, hx, hy]
        simp
      · rw [if_pos hx, if_neg hy]
        simp only [Except.toOption, hx, hy]
        simp
    · rw [if_neg hx]
      simp only [Except.toOption, hx]
      simp

/-- Outside the columns, rows and bands of the grid, `value_at` refuses. -/
theorem value_at_outside (g : Grid α) (n : Node α) (hn : g.node' = some n) (x y sample : Int)
    (h : x < 0 ∨ y < 0 ∨ n.width ≤ x ∨ n.height ≤ y ∨ n.spp ≤ sample) : g.value_at x y sample = none := by
  cases e : g.value_at x y sample with
  | none => rfl
  | some v =>
    rcases (value_at_spec g x y sample v).1 e with ⟨a, _⟩ | ⟨m, a, _, _, b⟩
    · rw [hn] at a; cases a
    · rw [hn] at a; cases a
      unfold Node.value at b
      rw [if_pos (by simp only [ge_iff_le]; tauto)] at b
      simp at b

theorem id_loop {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P : Nat → σ → Prop) (Q : σ → Prop)
    (step : ∀ k (hk : k < l.length) s, P k s →
      (∃ s', f l[k] s = .yield s' ∧ P (k + 1) s') ∨ ∃ s', f l[k] s = .done s' ∧ Q s')
    (init : σ) (h0 : P 0 init) : P l.length (Id.run (forIn l init f)) ∨ Q (Id.run (forIn l init f)) := by
  induction l generalizing init P with
  | nil => exact Or.inl h0
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases step 0 (by simp) init h0 with ⟨s', e, h⟩ | ⟨s', e, h⟩
    · change f a init = _ at e
      rw [e]
      exact ih (fun k s => P (k + 1) s) (fun k hk s p => step (k + 1) (by simpa using hk) s p) s' h
    · change f a init = _ at e
      rw [e]
      exact Or.inr h

theorem rangeI_get (hi : Int) (i : Nat) (h : i < (Rs.rangeI 0 hi).toList.length) :
    (Rs.rangeI 0 hi).toList[i] = i := by simp [Rs.rangeI]

theorem rangeI_len (hi : Int) (h : 0 ≤ hi) : ((Rs.rangeI 0 hi).toList.length : Int) = hi := by simp [Rs.rangeI, h]

theorem id_walk {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P : Nat → σ → Prop) (R Q : σ → Prop)
    (last : ∀ s, P l.length s → R s)
    (step : ∀ k (hk : k < l.length) s, P k s →
      (∃ s', f l[k] s = .yield s' ∧ P (k + 1) s') ∨ ∃ s', f l[k] s = .done s' ∧ Q s')
    (init : σ) (h0 : P 0 init) : R (Id.run (forIn l init f)) ∨ Q (Id.run (forIn l init f)) :=
  (id_loop l f P Q step init h0).imp (last _) id

/-- The place in the answer of sample `s` of pixel `(dx, dy)` of a window `xc` columns wide. -/
def slot (xc ns dy dx s : Int) : Int := (dy * xc + dx) * ns + s

theorem slot_inj {xc ns a b c a' b' c' : Int} (b0 : 0 ≤ b) (b1 : b < xc) (b0' : 0 ≤ b') (b1' : b' < xc)
    (c0 : 0 ≤ c) (c1 : c < ns) (c0' : 0 ≤ c') (c1' : c' < ns) (e : slot xc ns a b c = slot xc ns a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have key : ∀ (m a b i j : Int), 0 ≤ i → i < m → 0 ≤ j → j < m → a * m + i = b * m + j → a = b ∧ i = j := by
    intro m a b i j i0 i1 j0 j1 h
    have q : (a - b) * m = j - i := by linarith [sub_mul a b m]
    have : a - b = 0 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with l | l <;> nlinarith
    constructor
    · omega
    · rw [this] at q; omega
  have h1 := key _ _ _ _ _ c0 c1 c0' c1' e
  have h2 := key _ _ _ _ _ b0 b1 b0' b1' h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

theorem idx_set (a : Array α) (b : α) (i j : Int) (h0 : 0 ≤ i) (h1 : 0 ≤ j) (h : i < a.size) :
    Rs.idx (Rs.setIdx a i b) j = if j = i then b else Rs.idx a j := by
  unfold Rs.idx Rs.setIdx
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases c : j = i
  · subst c; simp [show j.toNat < a.size by omega]
  · rw [if_neg (by omega), if_neg c]

/-- A sample of the window asked for: row `dy`, column `dx`, band number `s` of the list. -/
def InWindow (xc yc ns dy dx s : Int) : Prop := 0 ≤ dy ∧ dy < yc ∧ 0 ≤ dx ∧ dx < xc ∧ 0 ≤ s ∧ s < ns

/-- The answer once the first `m` slots are written. -/
structure Filled (g : Grid α) (n : Node α) (x0 y0 xc yc : Int) (samples : Array Int) (out : Array α) (m : Int)
    (o : Array α) (nd : Nodata) : Prop where
  size : o.size = out.size
  done : ∀ dy dx s, InWindow xc yc samples.size dy dx s → slot xc samples.size dy dx s < m →
    g.value_at (x0 + dx) (y0 + dy) (Rs.idx samples s) = some (Rs.idx o (slot xc samples.size dy dx s))
  rest : ∀ i : Int, m ≤ i → 0 ≤ i → Rs.idx o i = Rs.idx out i
  nodata : nd = Nodata.Found ↔ ∃ dy dx s, InWindow xc yc samples.size dy dx s ∧ slot xc samples.size dy dx s < m ∧
    n.nodata_value (Rs.idx o (slot xc samples.size dy dx s)) = true

/-- What the loops carry: the answer when they stopped early, the slots, whether no-data was read, the next slot. -/
abbrev St (α : Type) := Option (Option Nodata × Array α) × Array α × Nodata × Int

def Going (g : Grid α) (n : Node α) (x0 y0 xc yc : Int) (samples : Array Int) (out : Array α) (m : Int) (st : St α) :
    Prop := st.1 = none ∧ st.2.2.2 = m ∧ Filled g n x0 y0 xc yc samples out m st.2.1 st.2.2.1

/-- A node of the window that `value_at` refuses. -/
def Refused (g : Grid α) (x0 y0 xc yc : Int) (samples : Array Int) : Prop :=
  ∃ dy dx s, InWindow xc yc samples.size dy dx s ∧ g.value_at (x0 + dx) (y0 + dy) (Rs.idx samples s) = none

def Stopped (R : Prop) (st : St α) : Prop := (∃ o, st.1 = some (none, o)) ∧ R

theorem pass_on {P : St α → Prop} {R : Prop} (keep : ∀ st, P st → st.1 = none) (L : Id (St α))
    (F : St α → Id (ForInStep (St α))) (F1 : ∀ r b, F (some r, b) = .done (some r, b))
    (F2 : ∀ b, F (none, b) = .yield (none, b)) (h : P (Id.run L) ∨ Stopped R (Id.run L)) :
    (∃ s', (L >>= F : Id (ForInStep (St α))) = .yield s' ∧ P s') ∨
      ∃ s', (L >>= F : Id (ForInStep (St α))) = .done s' ∧
        Stopped R s' := by
  change P L ∨ Stopped R L at h
  rcases h with h | h
  · have k := keep L h
    left
    refine ⟨L, ?_, h⟩
    obtain ⟨a, b, c, d⟩ := L
    change a = none at k
    subst k; exact F2 _
  · right
    refine ⟨L, ?_, h⟩
    obtain ⟨⟨o, k⟩, _⟩ := h
    obtain ⟨a, b, c, d⟩ := L
    change a = _ at k
    subst k; exact F1 _ _

/-- What `values_at` promises. -/
def Promised (g : Grid α) (n : Node α) (x0 y0 xc yc : Int) (samples : Array Int) (out : Array α)
    (res : Option Nodata × Array α) : Prop :=
  (∀ nd, res.1 = some nd → yc * xc * samples.size ≤ out.size ∧
    Filled g n x0 y0 xc yc samples out (yc * xc * samples.size) res.2 nd) ∧
  (res.1 = none → out.size < yc * xc * samples.size ∨ 2 ^ 64 ≤ yc * xc ∨ 2 ^ 64 ≤ yc * xc * samples.size ∨
    Refused g x0 y0 xc yc samples)

theorem finish (g : Grid α) (n : Node α) (x0 y0 xc yc : Int) (samples : Array Int) (out : Array α)
    (fits : yc * xc * samples.size ≤ out.size) (L : Id (St α))
    (F : St α → Id (Option Nodata × Array α)) (F1 : ∀ r b, F (some r, b) = r)
    (F2 : ∀ b c d, F (none, b, c, d) = (some c, b))
    (h : Going g n x0 y0 xc yc samples out (yc * xc * samples.size) (Id.run L) ∨
      Stopped (Refused g x0 y0 xc yc samples) (Id.run L)) :
    Promised g n x0 y0 xc yc samples out (Id.run (L >>= F)) := by
  change Going _ _ _ _ _ _ _ _ _ L ∨ Stopped _ L at h
  obtain ⟨a, b, c, d⟩ := L
  rcases h with ⟨h, _, f⟩ | ⟨⟨o, h⟩, r⟩
  · change a = none at h
    subst h
    change Promised g n x0 y0 xc yc samples out (F (none, b, c, d))
    rw [F2]
    exact ⟨fun nd e => by cases e; exact ⟨fits, f⟩, fun e => by cases e⟩
  · change a = _ at h
    subst h
    change Promised g n x0 y0 xc yc samples out (F (some (none, o), b, c, d))
    rw [F1]
    exact ⟨fun nd e => (by cases e), fun _ => Or.inr (Or.inr (Or.inr r))⟩

/-- One more value, in the next slot. -/
theorem Filled.push {g : Grid α} {n : Node α} {x0 y0 xc yc : Int} {samples : Array Int} {out o : Array α} {nd : Nodata}
    {dy dx s : Int} {v : α} (fits : yc * xc * samples.size ≤ out.size) (w : InWindow xc yc samples.size dy dx s)
    (h : Filled g n x0 y0 xc yc samples out (slot xc samples.size dy dx s) o nd)
    (e : g.value_at (x0 + dx) (y0 + dy) (Rs.idx samples s) = some v) :
    Filled g n x0 y0 xc yc samples out (slot xc samples.size dy dx s + 1)
      (Rs.setIdx o (slot xc samples.size dy dx s) v) (if n.nodata_value v = true then Nodata.Found else nd) := by
  have nonneg : ∀ dy dx s, InWindow xc yc samples.size dy dx s → 0 ≤ slot xc samples.size dy dx s := by
    intro dy dx s w
    obtain ⟨a, _, b, _, c, _⟩ := w
    unfold slot
    have := mul_nonneg a (show 0 ≤ xc by omega)
    have := mul_nonneg (show 0 ≤ dy * xc + dx by omega) (show (0 : Int) ≤ samples.size by omega)
    omega
  have top : slot xc samples.size dy dx s < o.size := by
    rw [h.size]
    refine lt_of_lt_of_le ?_ fits
    obtain ⟨a, a', b, b', c, c'⟩ := w
    unfold slot
    have h1 : (dy + 1) * xc ≤ yc * xc := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (dy * xc + dx + 1) * samples.size ≤ yc * xc * samples.size :=
      mul_le_mul_of_nonneg_right (by linarith) (by omega)
    linarith
  have p0 := nonneg _ _ _ w
  have old : ∀ dy' dx' s', InWindow xc yc samples.size dy' dx' s' →
      slot xc samples.size dy' dx' s' < slot xc samples.size dy dx s + 1 →
      (dy' = dy ∧ dx' = dx ∧ s' = s) ∨ slot xc samples.size dy' dx' s' < slot xc samples.size dy dx s := by
    intro dy' dx' s' w' l
    by_cases q : slot xc samples.size dy' dx' s' = slot xc samples.size dy dx s
    · exact Or.inl (slot_inj w'.2.2.1 w'.2.2.2.1 w.2.2.1 w.2.2.2.1 w'.2.2.2.2.1 w'.2.2.2.2.2 w.2.2.2.2.1 w.2.2.2.2.2 q)
    · exact Or.inr (by omega)
  have same : ∀ dy' dx' s', InWindow xc yc samples.size dy' dx' s' →
      slot xc samples.size dy' dx' s' < slot xc samples.size dy dx s →
      Rs.idx (Rs.setIdx o (slot xc samples.size dy dx s) v) (slot xc samples.size dy' dx' s') =
        Rs.idx o (slot xc samples.size dy' dx' s') := by
    intro dy' dx' s' w' l
    rw [idx_set _ _ _ _ p0 (nonneg _ _ _ w') top, if_neg (by omega)]
  have now : Rs.idx (Rs.setIdx o (slot xc samples.size dy dx s) v) (slot xc samples.size dy dx s) = v := by
    rw [idx_set _ _ _ _ p0 p0 top, if_pos rfl]
  refine ⟨by simp [Rs.setIdx, h.size], fun dy' dx' s' w' l => ?_, fun i l i0 => ?_, ?_⟩
  · rcases old _ _ _ w' l with ⟨rfl, rfl, rfl⟩ | l'
    · rw [now, e]
    · rw [same _ _ _ w' l']
      exact h.done _ _ _ w' l'
  · rw [idx_set _ _ _ _ p0 i0 top, if_neg (by omega)]
    exact h.rest i (by omega) i0
  · constructor
    · intro q
      by_cases c : n.nodata_value v = true
      · exact ⟨dy, dx, s, w, by omega, by rw [now]; exact c⟩
      · rw [if_neg c] at q
        obtain ⟨a, b, c', w', l, f⟩ := h.nodata.1 q
        exact ⟨a, b, c', w', by omega, by rw [same _ _ _ w' l]; exact f⟩
    · rintro ⟨a, b, c', w', l, f⟩
      split
      · rfl
      · rename_i c
        rcases old _ _ _ w' l with ⟨rfl, rfl, rfl⟩ | l'
        · rw [now] at f; exact absurd f c
        · rw [same _ _ _ w' l'] at f
          exact h.nodata.2 ⟨a, b, c', w', l', f⟩

/-- **`values_at` is `value_at` node by node, and says when no-data was read.** When it answers, the window fits in
`out`, slot `(dy * x_count + dx) * bands + s` holds what `value_at` gives at column `x_start + dx`, row `y_start + dy`,
band `samples[s]`, the slots after the window are untouched, and `Found` is said exactly when one of the values written
is the no-data value or not a number. When it refuses, `out` is too short (or the window too big to count) or
`value_at` refuses a node of the window. -/
theorem values_at_spec (g : Grid α) (n : Node α) (hn : g.node' = some n) (x0 y0 xc yc : Int) (samples : Array Int)
    (out : Array α) (hx : 0 ≤ xc) (hy : 0 ≤ yc) :
    Promised g n x0 y0 xc yc samples out (g.values_at x0 y0 xc yc samples out) := by
  unfold Grid.values_at
  simp only [hn]
  have p0 : 0 ≤ yc * xc := mul_nonneg hy hx
  have p1 : 0 ≤ yc * xc * samples.size := mul_nonneg p0 (by omega)
  rw [mul_comm xc yc]
  by_cases c1 : yc * xc < 2 ^ 64
  swap
  · rw [show Rs.checkedI 0 (2 ^ 64 - 1) (yc * xc) = none by unfold Rs.checkedI; rw [if_neg (by omega)]]
    exact ⟨fun nd h => (by cases h), fun _ => by omega⟩
  rw [show Rs.checkedI 0 (2 ^ 64 - 1) (yc * xc) = some (yc * xc) by unfold Rs.checkedI; rw [if_pos (by omega)]]
  simp only [Int.ofNat_eq_natCast]
  by_cases c2 : yc * xc * samples.size < 2 ^ 64
  swap
  · rw [show Rs.checkedI 0 (2 ^ 64 - 1) (yc * xc * samples.size) = none by
      unfold Rs.checkedI; rw [if_neg (by omega)]]
    exact ⟨fun nd h => (by cases h), fun _ => by omega⟩
  rw [show Rs.checkedI 0 (2 ^ 64 - 1) (yc * xc * samples.size) = some (yc * xc * samples.size) by
    unfold Rs.checkedI; rw [if_pos (by omega)]]
  simp only []
  by_cases c3 : (out.size : Int) < yc * xc * samples.size
  · rw [if_pos c3]
    exact ⟨fun nd h => (by cases h), fun _ => Or.inl c3⟩
  rw [if_neg c3]
  have start : Filled g n x0 y0 xc yc samples out 0 out Nodata.Absent := by
    have none_yet : ∀ dy dx s, InWindow xc yc samples.size dy dx s → ¬ slot xc samples.size dy dx s < 0 := by
      intro dy dx s ⟨a, _, b, _, c, _⟩ h
      unfold slot at h
      have := mul_nonneg a hx
      have := mul_nonneg (show 0 ≤ dy * xc + dx by omega) (show (0 : Int) ≤ samples.size by omega)
      omega
    refine ⟨rfl, fun dy dx s w h => absurd h (none_yet _ _ _ w), fun i _ _ => rfl, ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨dy, dx, s, w, h, _⟩; exact absurd h (none_yet _ _ _ w)
  by_cases c4 : yc * xc * samples.size = 0
  · rw [if_pos c4]
    refine ⟨fun nd h => ?_, fun h => (by cases h)⟩
    cases h
    rw [c4]
    exact ⟨by omega, start⟩
  rw [if_neg c4]
  simp only [← Array.forIn_toList]
  refine finish g n x0 y0 xc yc samples out (by omega) _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) ?_
  refine id_walk (Rs.rangeI 0 yc).toList _
    (fun k st => Going g n x0 y0 xc yc samples out (slot xc samples.size k 0 0) st)
    (Going g n x0 y0 xc yc samples out (yc * xc * samples.size)) (Stopped (Refused g x0 y0 xc yc samples)) ?_ ?_
    (none, out, Nodata.Absent, 0) ?_
  · intro s L
    rw [rangeI_len _ hy, show slot xc samples.size yc 0 0 = yc * xc * samples.size by unfold slot; ring] at L
    exact L
  · intro k hk st p
    have k1 : (k : Int) < yc := by rw [← rangeI_len yc hy]; exact_mod_cast hk
    rw [rangeI_get]
    refine pass_on (P := Going g n x0 y0 xc yc samples out (slot xc samples.size ((k + 1 : Nat) : Int) 0 0))
      (fun st h => h.1) _ _ (fun _ _ => rfl) (fun _ => rfl) ?_
    refine id_walk (Rs.rangeI 0 xc).toList _
      (fun c st => Going g n x0 y0 xc yc samples out (slot xc samples.size k c 0) st)
      (Going g n x0 y0 xc yc samples out (slot xc samples.size ((k + 1 : Nat) : Int) 0 0))
      (Stopped (Refused g x0 y0 xc yc samples)) ?_ ?_ (none, st.2.1, st.2.2.1, st.2.2.2) ⟨rfl, p.2.1, p.2.2⟩
    · intro s L
      rw [rangeI_len _ hx, show slot xc samples.size k xc 0 = slot xc samples.size ((k + 1 : Nat) : Int) 0 0 by
        unfold slot; push_cast; ring] at L
      exact L
    · intro c hc st p
      have c1 : (c : Int) < xc := by rw [← rangeI_len xc hx]; exact_mod_cast hc
      rw [rangeI_get]
      refine pass_on (P := Going g n x0 y0 xc yc samples out (slot xc samples.size k ((c + 1 : Nat) : Int) 0))
        (fun st h => h.1) _ _ (fun _ _ => rfl) (fun _ => rfl) ?_
      refine id_walk samples.toList _
        (fun s st => Going g n x0 y0 xc yc samples out (slot xc samples.size k c s) st)
        (Going g n x0 y0 xc yc samples out (slot xc samples.size k ((c + 1 : Nat) : Int) 0))
        (Stopped (Refused g x0 y0 xc yc samples)) ?_ ?_ (none, st.2.1, st.2.2.1, st.2.2.2) ⟨rfl, p.2.1, p.2.2⟩
      · intro s L
        rw [show slot xc samples.size k c (samples.toList.length : Int) =
          slot xc samples.size k ((c + 1 : Nat) : Int) 0 by unfold slot; push_cast; rw [Array.length_toList]; ring] at L
        exact L
      · intro s hs st p
        rw [Array.length_toList] at hs
        have w : InWindow xc yc samples.size k c s := ⟨by omega, k1, by omega, c1, by omega, by exact_mod_cast hs⟩
        have ix : samples.toList[s] = Rs.idx samples s := by
          unfold Rs.idx
          rw [Array.getD_eq_getD_getElem?]
          simp [hs]
        rw [ix]
        cases hv : g.value_at (x0 + c) (y0 + k) (Rs.idx samples s) with
        | none => exact Or.inr ⟨_, rfl, ⟨_, rfl⟩, k, c, s, w, hv⟩
        | some v =>
          left
          have F := p.2.2.push (by omega) w hv
          have q := p.2.1
          have next : slot xc samples.size k c ((s + 1 : Nat) : Int) = slot xc samples.size k c s + 1 := by
            unfold slot; push_cast; ring
          rw [← q] at F
          by_cases nd : n.nodata_value v = true
          · rw [if_pos nd] at F
            refine ⟨_, if_pos nd, rfl, by rw [next, ← q], ?_⟩
            rw [next, ← q]; exact F
          · rw [if_neg nd] at F
            refine ⟨_, if_neg nd, rfl, by rw [next, ← q], ?_⟩
            rw [next, ← q]; exact F
  · refine ⟨rfl, by simp [slot], ?_⟩
    rw [show slot xc samples.size ((0 : Nat) : Int) 0 0 = 0 by simp [slot]]
    exact start

/-- The null grid fills the whole window with zeros and says no no-data. -/
theorem values_at_null (g : Grid α) (hn : g.node' = none) (x0 y0 xc yc : Int) (samples : Array Int)
    (out : Array α) (nd : Nodata) (h : (g.values_at x0 y0 xc yc samples out).1 = some nd) :
    nd = Nodata.Absent ∧ (g.values_at x0 y0 xc yc samples out).2.size = out.size ∧
      ∀ i : Int, 0 ≤ i → i < out.size →
        Rs.idx (g.values_at x0 y0 xc yc samples out).2 i = if i < xc * yc * samples.size then 0.0 else Rs.idx out i := by
  unfold Grid.values_at at h ⊢
  simp only [hn] at h ⊢
  unfold Rs.checkedI at h ⊢
  by_cases c1 : 0 ≤ xc * yc ∧ xc * yc ≤ 2 ^ 64 - 1
  swap
  · rw [if_neg c1] at h; cases h
  rw [if_pos c1] at h ⊢
  simp only [Int.ofNat_eq_natCast] at h ⊢
  by_cases c2 : 0 ≤ xc * yc * samples.size ∧ xc * yc * samples.size ≤ 2 ^ 64 - 1
  swap
  · rw [if_neg c2] at h; cases h
  rw [if_pos c2] at h ⊢
  simp only [] at h ⊢
  by_cases c3 : (out.size : Int) < xc * yc * samples.size
  · rw [if_pos c3] at h; cases h
  rw [if_neg c3] at h ⊢
  cases h
  generalize xc * yc * samples.size = m at c2 c3 ⊢
  change _ ∧ (Rs.blit out 0 (Array.replicate (Rs.slice out 0 m).size (0.0 : α))).size = _ ∧ ∀ i : Int, _ → _ →
    Rs.idx (Rs.blit out 0 (Array.replicate (Rs.slice out 0 m).size (0.0 : α))) i = _
  have sz : (Rs.slice out 0 m).size = m.toNat := by simp [Rs.slice]; omega
  rw [sz]
  refine ⟨rfl, by simp [Rs.blit]; omega, fun i i0 i1 => ?_⟩
  unfold Rs.idx Rs.blit
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  simp only [Int.toNat_zero, Array.extract_zero, Array.empty_append, zero_add, Array.size_replicate]
  rw [Array.getElem?_append]
  by_cases c : i < m
  · rw [if_pos c, if_pos (by simp; omega)]
    simp [show i.toNat < m.toNat by omega]
  · rw [if_neg c, if_neg (by simp; omega), Array.getElem?_extract, if_pos (by simp; omega)]
    simp only [Array.size_replicate]
    rw [show m.toNat + (i.toNat - m.toNat) = i.toNat by omega]

/-- **The no-data test for callers**: in a `gtx` file a height beyond 1000 after scaling, or the value -88.8888 of that
format; in any other file the value declared as no-data, or not a number. The null grid has none. -/
theorem is_nodata_spec (g : Grid α) (value m : α) : g.is_nodata value m = true ↔
    ∃ n, g.node' = some n ∧
      ((g.set.format = "gtx" ∧ (value * m > (1000.0 : α) ∨ value * m < (-1000.0 : α) ∨
          Num.eq value (-88.88880157470703125 : α))) ∨
        (g.set.format ≠ "gtx" ∧ n.nodata_value value = true)) := by
  unfold Grid.is_nodata
  cases hn : g.node' with
  | none => simp
  | some n =>
    by_cases f : g.set.format = "gtx" <;> simp [f, or_assoc]

/-- The formats which count longitudes to the west. -/
def westward (format : String) : Bool := match format with | "ntv1" | "ntv2" | "ctable2" => true | _ => false

theorem westward_iff (f : String) : westward f = true ↔ f = "ntv1" ∨ f = "ntv2" ∨ f = "ctable2" := by
  unfold westward; split <;> simp_all

/-- **The horizontal shift given to callers** is the one of the node asked for; `Compensated` turns the sign of the
longitude of the formats which count it west, and of these only, and never touches the latitude. -/
theorem horizontal_value_at_spec (g : Grid α) (n : Node α) (hn : g.node' = some n) (x y : Int) (conv : NtConvention)
    (r : α × α) : g.horizontal_value_at x y conv = some r ↔
      InI32 x ∧ InI32 y ∧ ∃ c, h_corner n x y = some c ∧ r.2 = f32_from_f64 c.2 ∧
        r.1 = if conv = NtConvention.Compensated ∧
            (g.set.format = "ntv1" ∨ g.set.format = "ntv2" ∨ g.set.format = "ctable2")
          then -(f32_from_f64 c.1) else f32_from_f64 c.1 := by
  unfold Grid.horizontal_value_at InI32
  simp only [hn]
  by_cases hx : -2 ^ 31 ≤ x ∧ x ≤ 2 ^ 31 - 1
  swap
  · rw [if_neg hx]
    simp only [Except.toOption, hx]
    simp
  by_cases hy : -2 ^ 31 ≤ y ∧ y ≤ 2 ^ 31 - 1
  swap
  · rw [if_pos hx, if_neg hy]
    simp only [Except.toOption, hx, hy]
    simp
  rw [if_pos hx, if_pos hy]
  simp only [Except.toOption, read_samples_eq, hx, hy, true_and]
  cases hc : h_corner n x y with
  | none => simp [hc]
  | some c =>
    obtain ⟨a, b⟩ := c
    obtain ⟨r1, r2⟩ := r
    simp only [hc, Option.some.injEq, exists_eq_left']
    simp only [bind, Option.bind, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    rw [hc]
    change some (if conv = NtConvention.Compensated ∧ westward g.set.format = true then -f32_from_f64 a
      else f32_from_f64 a, f32_from_f64 b) = some (r1, r2) ↔ _
    simp only [westward_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

end ProjModel.Gen.projections.gridshift.public'.GrPublic
