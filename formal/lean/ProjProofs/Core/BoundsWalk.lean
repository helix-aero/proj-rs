import ProjProofs.LemmasC
import ProjModel.Gen.proj.bounds.s02

/-! # The box walk for a projected output holds the image of every densified edge point -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.proj.bounds

open LotC
open ProjModel.Gen.proj (ProjError)
/-- `map_all` sends each point of the three columns through `forward`, in place. -/
theorem BoundsB.map_all_pointwise (f : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (x y z : Array ℝ) (hy : y.size = x.size)
    (hz : z.size = x.size) :
    let r := map_all f x y z
    r.1.size = x.size ∧ r.2.1.size = x.size ∧ r.2.2.size = x.size ∧ ∀ j : Int, 0 ≤ j → j < x.size →
      (Rs.idx r.1 j, Rs.idx r.2.1 j, Rs.idx r.2.2 j) = f (Rs.idx x j) (Rs.idx y j) (Rs.idx z j) := by
  have m : Rs.imin (Rs.imin (Int.ofNat x.size) (Int.ofNat y.size)) (Int.ofNat z.size) = x.size := by
    rw [hy, hz]; simp [Rs.imin]
  unfold map_all
  simp only [m, id_run, Prod.mk.eta, bind_pure]
  refine range_inv 0 x.size (Int.natCast_nonneg _) _ _
    (fun k (s : Array ℝ × Array ℝ × Array ℝ) => s.1.size = x.size ∧ s.2.1.size = x.size ∧ s.2.2.size = x.size ∧
      ∀ j : Int, 0 ≤ j → j < x.size →
        (j < k → (Rs.idx s.1 j, Rs.idx s.2.1 j, Rs.idx s.2.2 j) = f (Rs.idx x j) (Rs.idx y j) (Rs.idx z j)) ∧
        (k ≤ j → Rs.idx s.1 j = Rs.idx x j ∧ Rs.idx s.2.1 j = Rs.idx y j ∧ Rs.idx s.2.2 j = Rs.idx z j))
    (fun (s : Array ℝ × Array ℝ × Array ℝ) => s.1.size = x.size ∧ s.2.1.size = x.size ∧ s.2.2.size = x.size ∧
      ∀ j : Int, 0 ≤ j → j < x.size →
        (Rs.idx s.1 j, Rs.idx s.2.1 j, Rs.idx s.2.2 j) = f (Rs.idx x j) (Rs.idx y j) (Rs.idx z j)) ?_ ?_ ?_
  · exact ⟨rfl, hy, hz, fun j h0 _ => ⟨fun h => by omega, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  · rintro s ⟨h1, h2, h3, h⟩
    exact ⟨h1, h2, h3, fun j j0 j1 => (h j j0 j1).1 j1⟩
  · rintro i ⟨xs, ys, zs⟩ i0 i1 ⟨h1, h2, h3, h⟩
    dsimp only at h1 h2 h3 h
    have a : i.toNat < xs.size := by omega
    have b : i.toNat < ys.size := by omega
    have c : i.toNat < zs.size := by omega
    obtain ⟨e1, e2, e3⟩ := (h i i0 i1).2 le_rfl
    refine Or.inr ⟨(Rs.setIdx xs i (f (Rs.idx xs i) (Rs.idx ys i) (Rs.idx zs i)).1,
      Rs.setIdx ys i (f (Rs.idx xs i) (Rs.idx ys i) (Rs.idx zs i)).2.1,
      Rs.setIdx zs i (f (Rs.idx xs i) (Rs.idx ys i) (Rs.idx zs i)).2.2), rfl,
      by simpa using h1, by simpa using h2, by simpa using h3, fun j j0 j1 => ?_⟩
    dsimp only
    rw [idx_setIdx xs i j _ i0 j0 a, idx_setIdx ys i j _ i0 j0 b, idx_setIdx zs i j _ i0 j0 c]
    by_cases e : i = j
    · subst e
      simp only [if_true]
      exact ⟨fun _ => by rw [e1, e2, e3], fun c => by omega⟩
    · simp only [e, if_false]
      exact ⟨fun hj => (h j j0 j1).1 (by omega), fun hj => (h j j0 j1).2 (by omega)⟩
/-- A loop that cannot fail and keeps `P`, followed by the rest of the function. -/
theorem BoundsW.loop_bind {σ γ : Type} {P : σ → Prop} {Q : γ → Prop} {l : Array ℤ} {s : σ}
    {f : ℤ → σ → Except ProjError (ForInStep σ)} {k : σ → Except ProjError γ}
    (h0 : P s) (step : ∀ i s, P s → ∃ s', f i s = .ok (.yield s') ∧ P s')
    (hk : ∀ r, P r → ∃ v, k r = .ok v ∧ Q v) : ∃ v, (forIn l s f >>= k) = .ok v ∧ Q v := by
  obtain ⟨r, h1, h2⟩ := array_ok l s f (fun _ s => P s) h0 (fun i hi s hs => step _ s hs)
  obtain ⟨v, h3, h4⟩ := hk r h2
  exact ⟨v, by rw [h1]; exact h3, h4⟩
theorem BoundsW.cmin_le (a b : ℝ) : cmin a b ≤ a := by
  show (if b < a then b else a) ≤ a
  split_ifs with h
  · exact h.le
  · exact le_rfl
theorem BoundsW.le_cmax (a b : ℝ) : a ≤ cmax a b := by
  show a ≤ (if a < b then b else a)
  split_ifs with h
  · exact h.le
  · exact le_rfl
/-- The same when the rest of the function is the next round of an outer loop. -/
theorem BoundsW.loop_yield {σ : Type} {P : σ → Prop} {l : Array ℤ} {s : σ}
    {f : ℤ → σ → Except ProjError (ForInStep σ)}
    (h0 : P s) (step : ∀ i s, P s → ∃ s', f i s = .ok (.yield s') ∧ P s') :
    ∃ s', (forIn l s f >>= fun t => (.ok (.yield t) : Except ProjError (ForInStep σ))) = .ok (.yield s') ∧ P s' := by
  obtain ⟨r, h1, h2⟩ := array_ok l s f (fun _ s => P s) h0 (fun i hi s hs => step _ s hs)
  exact ⟨r, by rw [h1]; rfl, h2⟩
/-- The box `(lo, hi)` covers the point `q`: below it on both axes, above it where `q` is not `HUGE`. -/
def BoundsW.Holds (s : Array ℝ × Array ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  Rs.idx s.1 0 ≤ q.1 ∧ Rs.idx s.1 1 ≤ q.2.1 ∧
    (q.1 ≠ (HUGE : ℝ) → q.1 ≤ Rs.idx s.2 0) ∧ (q.2.1 ≠ (HUGE : ℝ) → q.2.1 ≤ Rs.idx s.2 1)
def BoundsW.Sized (s : Array ℝ × Array ℝ) : Prop := s.1.size = 3 ∧ s.2.size = 3
/-- One more value on one axis of the box never loses a point already covered. -/
theorem BoundsW.widen (lo hi : Array ℝ) (k : ℤ) (hk : 0 ≤ k) (a b : ℝ) (q : ℝ × ℝ × ℝ)
    (hs : BoundsW.Sized (lo, hi)) (k3 : k < 3) (h : BoundsW.Holds (lo, hi) q) :
    BoundsW.Holds (Rs.setIdx lo k (cmin (Rs.idx lo k) a), Rs.setIdx hi k (cmax (Rs.idx hi k) b)) q ∧
      BoundsW.Sized (Rs.setIdx lo k (cmin (Rs.idx lo k) a), Rs.setIdx hi k (cmax (Rs.idx hi k) b)) := by
  obtain ⟨s1, s2⟩ := hs
  dsimp only at s1 s2
  have a1 : k.toNat < lo.size := by omega
  have a2 : k.toNat < hi.size := by omega
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have lw : ∀ j : ℤ, 0 ≤ j → Rs.idx (Rs.setIdx lo k (cmin (Rs.idx lo k) a)) j ≤ Rs.idx lo j := by
    intro j j0
    rw [idx_setIdx lo k j _ hk j0 a1]
    split_ifs with e
    · rw [e]; exact BoundsW.cmin_le _ _
    · exact le_rfl
  have hw : ∀ j : ℤ, 0 ≤ j → Rs.idx hi j ≤ Rs.idx (Rs.setIdx hi k (cmax (Rs.idx hi k) b)) j := by
    intro j j0
    rw [idx_setIdx hi k j _ hk j0 a2]
    split_ifs with e
    · rw [e]; exact BoundsW.le_cmax _ _
    · exact le_rfl
  refine ⟨⟨(lw 0 le_rfl).trans h1, (lw 1 (by omega)).trans h2, fun n => (h3 n).trans (hw 0 le_rfl),
    fun n => (h4 n).trans (hw 1 (by omega))⟩, by simpa using s1, by simpa using s2⟩
/-- The six updates of one interior point. -/
theorem BoundsW.widen3 (s : Array ℝ × Array ℝ) (u v w : ℝ) (P : ℝ × ℝ × ℝ → Prop)
    (h : BoundsW.Sized s ∧ ∀ q, P q → BoundsW.Holds s q) :
    let lo0 := Rs.setIdx s.1 0 (cmin (Rs.idx s.1 0) u)
    let hi0 := Rs.setIdx s.2 0 (cmax (Rs.idx s.2 0) u)
    let lo1 := Rs.setIdx lo0 1 (cmin (Rs.idx lo0 1) v)
    let hi1 := Rs.setIdx hi0 1 (cmax (Rs.idx hi0 1) v)
    let t := (Rs.setIdx lo1 2 (cmin (Rs.idx lo1 2) w), Rs.setIdx hi1 2 (cmax (Rs.idx hi1 2) w))
    BoundsW.Sized t ∧ ∀ q, P q → BoundsW.Holds t q := by
  intro lo0 hi0 lo1 hi1 t
  have one : ∀ (s : Array ℝ × Array ℝ) (k : ℤ) (a b : ℝ), 0 ≤ k → k < 3 →
      (BoundsW.Sized s ∧ ∀ q, P q → BoundsW.Holds s q) →
      BoundsW.Sized (Rs.setIdx s.1 k (cmin (Rs.idx s.1 k) a), Rs.setIdx s.2 k (cmax (Rs.idx s.2 k) b)) ∧
        ∀ q, P q → BoundsW.Holds (Rs.setIdx s.1 k (cmin (Rs.idx s.1 k) a), Rs.setIdx s.2 k (cmax (Rs.idx s.2 k) b)) q := by
    rintro ⟨lo, hi⟩ k a b k0 k3 ⟨sz, h⟩
    refine ⟨?_, fun q hq => (BoundsW.widen lo hi k k0 a b q sz k3 (h q hq)).1⟩
    exact ⟨by simpa using sz.1, by simpa using sz.2⟩
  exact one (lo1, hi1) 2 w w (by omega) (by omega) (one (lo0, hi0) 1 v v (by omega) (by omega)
    (one s 0 u u (by omega) (by omega) h))
/-- The four edges as the walk lays them out, `side` points each. -/
def BoundsW.edge (x0 y0 x1 y1 dx dy : ℝ) (k : ℕ) (i : ℤ) : ℝ × ℝ :=
  match k with
  | 0 => (x0, y1 - (i : ℝ) * dy)
  | 1 => (x0 + (i : ℝ) * dx, y0)
  | 2 => (x1, y0 + (i : ℝ) * dy)
  | _ => (x1 - (i : ℝ) * dx, y1)
/-- A loop over the elements after the first, seen as the places `1, 2, ...` of the array. -/
theorem BoundsB.tail_inv (data : Array ℝ) (h : 0 < data.size) (f : ℝ → ℝ → Id (ForInStep ℝ))
    (P : Nat → ℝ → Prop) (h0 : P 1 (Rs.idx data 0))
    (step : ∀ i (hi : i < data.size) s, 1 ≤ i → P i s → ∃ s', f data[i] s = .yield s' ∧ P (i + 1) s') :
    P data.size (Id.run (forIn (Rs.slice data 1 (Int.ofNat data.size)) (Rs.idx data 0) f)) := by
  have sz : (Rs.slice data 1 (Int.ofNat data.size)).size = data.size - 1 := by
    simp [Rs.slice]
  refine array_inv _ _ _ (fun i s => P (i + 1) s) (fun s => P data.size s) h0 ?_ ?_
  · intro s hs
    rw [sz] at hs
    rwa [show data.size - 1 + 1 = data.size by omega] at hs
  · intro i hi s hs
    rw [sz] at hi
    have e : (Rs.slice data 1 (Int.ofNat data.size))[i]'(by rw [sz]; exact hi) = data[i + 1]'(by omega) := by
      simp [Rs.slice, Nat.add_comm]
    obtain ⟨s', a, b⟩ := step (i + 1) (by omega) s (by omega) hs
    exact Or.inr ⟨s', by rw [e]; exact a, b⟩
theorem BoundsB.idx_nat (data : Array ℝ) (k : Nat) (h : k < data.size) : Rs.idx data (k : Int) = data[k] := by
  rw [idx_eq data k (by simpa using h)]
  simp
/-- `simple_min` is the minimum: one of the values, below all of them. -/
theorem BoundsB.simple_min_spec (data : Array ℝ) (h : 0 < data.size) :
    simple_min data ∈ data ∧ ∀ x ∈ data, simple_min data ≤ x := by
  have key : ∀ r, r = simple_min data →
      r ∈ data ∧ ∀ k (hk : k < data.size), k < data.size → r ≤ data[k] := by
    intro r hr
    unfold simple_min at hr
    simp only [id_run, id_pure, bind_pure] at hr
    rw [hr]
    refine BoundsB.tail_inv data h _ (fun i s => s ∈ data ∧ ∀ k (hk : k < data.size), k < i → s ≤ data[k]) ?_ ?_
    · have e : Rs.idx data 0 = data[0] := BoundsB.idx_nat data 0 h
      refine ⟨e ▸ Array.getElem_mem h, fun k hk k1 => ?_⟩
      have : k = 0 := by omega
      subst this
      exact le_of_eq e
    · rintro i hi s - ⟨m, le⟩
      by_cases c : data[i] < s
      · refine ⟨data[i], by rw [if_pos (by simpa using c)], Array.getElem_mem hi, fun k hk k1 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp k1 with k1 | rfl
        · exact c.le.trans (le k hk k1)
        · exact le_rfl
      · refine ⟨s, by rw [if_neg (by simpa using c)], m, fun k hk k1 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp k1 with k1 | rfl
        · exact le k hk k1
        · exact not_lt.mp c
  obtain ⟨m, le⟩ := key _ rfl
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact le k hk hk
/-- `simple_max` skips `HUGE` (a point without image): when some value is not `HUGE`, the answer is one of the
values, is not `HUGE`, and is above every value that is not `HUGE`. -/
theorem BoundsB.simple_max_spec (data : Array ℝ) (h : 0 < data.size) :
    simple_max data ∈ data ∧ ∀ x ∈ data, x ≠ (HUGE : ℝ) → simple_max data ≠ (HUGE : ℝ) ∧ x ≤ simple_max data := by
  have key : ∀ r, r = simple_max data → r ∈ data ∧
      ∀ k (hk : k < data.size), k < data.size → data[k] ≠ (HUGE : ℝ) → r ≠ (HUGE : ℝ) ∧ data[k] ≤ r := by
    intro r hr
    unfold simple_max at hr
    simp only [id_run, id_pure, bind_pure] at hr
    rw [hr]
    refine BoundsB.tail_inv data h _ (fun i s => s ∈ data ∧
      ∀ k (hk : k < data.size), k < i → data[k] ≠ (HUGE : ℝ) → s ≠ (HUGE : ℝ) ∧ data[k] ≤ s) ?_ ?_
    · have e : Rs.idx data 0 = data[0] := BoundsB.idx_nat data 0 h
      refine ⟨e ▸ Array.getElem_mem h, fun k hk k1 n => ?_⟩
      have : k = 0 := by omega
      subst this
      exact ⟨e ▸ n, le_of_eq e.symm⟩
    · rintro i hi s - ⟨m, le⟩
      by_cases c : (s < data[i] ∨ s = (HUGE : ℝ)) ∧ data[i] ≠ (HUGE : ℝ)
      · refine ⟨data[i], by rw [if_pos (show (data[i] > s ∨ Num.eq s (HUGE : ℝ)) ∧ ¬ Num.eq data[i] (HUGE : ℝ) from c)],
          Array.getElem_mem hi, fun k hk k1 n => ⟨c.2, ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp k1 with k1 | rfl
        · obtain ⟨a, b⟩ := le k hk k1 n
          exact b.trans (c.1.resolve_right a).le
        · exact le_rfl
      · refine ⟨s, by rw [if_neg (show ¬ ((data[i] > s ∨ Num.eq s (HUGE : ℝ)) ∧ ¬ Num.eq data[i] (HUGE : ℝ)) from c)],
          m, fun k hk k1 n => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp k1 with k1 | rfl
        · exact le k hk k1 n
        · have d : ¬ (s < data[k] ∨ s = (HUGE : ℝ)) := fun d => c ⟨d, n⟩
          rw [not_or, not_lt] at d
          exact ⟨d.2, d.1⟩
  obtain ⟨m, le⟩ := key _ rfl
  refine ⟨m, fun x hx n => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact le k hk hk n
/-- The first two updates of the walk, on empty boxes: every sampled point is covered. -/
theorem BoundsW.first_holds (a b : ℝ) (mx my mz : Array ℝ) (h1 : my.size = mx.size) (h2 : mz.size = mx.size)
    (k : ℕ) (hk : k < mx.size) :
    BoundsW.Holds (#[cmin a (simple_min mx), cmin a (simple_min my), cmin a (simple_min mz)],
      #[cmax b (simple_max mx), cmax b (simple_max my), cmax b (simple_max mz)])
      (Rs.idx mx k, Rs.idx my k, Rs.idx mz k) := by
  have cl : ∀ u v : ℝ, cmin u v ≤ v := by
    intro u v
    show (if v < u then v else u) ≤ v
    split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h
  have cr : ∀ u v : ℝ, v ≤ cmax u v := by
    intro u v
    show v ≤ (if u < v then v else u)
    split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h
  have lo : ∀ d : Array ℝ, d.size = mx.size → cmin a (simple_min d) ≤ Rs.idx d k := by
    intro d hd
    have kd : k < d.size := by omega
    rw [BoundsB.idx_nat d k kd]
    exact (cl _ _).trans ((BoundsB.simple_min_spec d (by omega)).2 _ (Array.getElem_mem kd))
  have hi : ∀ d : Array ℝ, d.size = mx.size → Rs.idx d k ≠ (HUGE : ℝ) → Rs.idx d k ≤ cmax b (simple_max d) := by
    intro d hd ne
    have kd : k < d.size := by omega
    rw [BoundsB.idx_nat d k kd] at ne ⊢
    exact ((BoundsB.simple_max_spec d (by omega)).2 _ (Array.getElem_mem kd) ne).2.trans (cr _ _)
  exact ⟨lo mx rfl, lo my h1, hi mx rfl, hi my h1⟩
/-- A `for` over `0..n` that cannot fail, with its invariant, followed by the rest of the function. -/
theorem BoundsW.range_bind {σ γ : Type} {Q : γ → Prop} {n : ℤ} {s : σ}
    {f : ℤ → σ → Except ProjError (ForInStep σ)} {k : σ → Except ProjError γ} (P : ℤ → σ → Prop)
    (hn : 0 ≤ n) (h0 : P 0 s)
    (step : ∀ i s, 0 ≤ i → i < n → P i s → ∃ s', f i s = .ok (.yield s') ∧ P (i + 1) s')
    (hk : ∀ r, P n r → ∃ v, k r = .ok v ∧ Q v) : ∃ v, (forIn (Rs.rangeI 0 n) s f >>= k) = .ok v ∧ Q v := by
  obtain ⟨r, h1, h2⟩ := range_ok 0 n hn s f P h0 step
  obtain ⟨v, h3, h4⟩ := hk r h2
  exact ⟨v, by rw [h1]; exact h3, h4⟩
/-- What the four writes of round `i` leave in a column. -/
def BoundsW.Filled (side k : ℤ) (g : ℕ → ℤ → ℝ) (a : Array ℝ) : Prop :=
  a.size = (4 * side).toNat ∧ ∀ q : ℕ, q < 4 → ∀ i : ℤ, 0 ≤ i → i < k → Rs.idx a (i + (q : ℤ) * side) = g q i

theorem BoundsW.fill_step (side k : ℤ) (g : ℕ → ℤ → ℝ) (a : Array ℝ) (h0 : 0 ≤ k) (h1 : k < side)
    (h : BoundsW.Filled side k g a) :
    BoundsW.Filled side (k + 1) g (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx a k (g 0 k)) (k + side) (g 1 k))
      (k + 2 * side) (g 2 k)) (k + 3 * side) (g 3 k)) := by
  obtain ⟨sz, f⟩ := h
  refine ⟨by simpa using sz, fun q hq i i0 i1 => ?_⟩
  have p : 0 ≤ (q : ℤ) * side := mul_nonneg (Int.natCast_nonneg _) (by omega)
  rw [idx_setIdx _ (k + 3 * side) _ _ (by omega) (by omega) (by simp; omega),
    idx_setIdx _ (k + 2 * side) _ _ (by omega) (by omega) (by simp; omega),
    idx_setIdx _ (k + side) _ _ (by omega) (by omega) (by simp; omega),
    idx_setIdx _ k _ _ (by omega) (by omega) (by omega)]
  have cases4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  by_cases e : i = k
  · subst e
    rcases cases4 with r | r | r | r <;> subst r <;> push_cast <;> (try simp only [zero_mul, one_mul, add_zero]) <;>
      split_ifs <;> first | rfl | omega
  · have old := f q hq i i0 (by omega)
    rcases cases4 with r | r | r | r <;> subst r <;> push_cast at old ⊢ <;>
      (try simp only [zero_mul, one_mul, add_zero] at old ⊢) <;> split_ifs <;> first | exact old | omega

/-- Projected output, box in two dimensions: the walk answers, and the answered box holds the image of each of the
`4 (densify + 1)` edge points, corners included. -/
theorem BoundsW.walk_projected_holds_edges (f b : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (io oo : Order)
    (x0 y0 z0 x1 y1 z1 : ℝ) (n : ℤ) (hn : 0 ≤ n) :
    ∃ r, walk f b ⟨false, false, io, oo, false⟩ #[x0, y0, z0] #[x1, y1, z1] n Dims.Two = .ok r ∧
      r.1.size = 3 ∧ r.2.size = 3 ∧ ∀ k < 4, ∀ i : ℤ, 0 ≤ i → i < n + 1 →
        let p := BoundsW.edge x0 y0 x1 y1 ((x1 - x0) / ((n + 1 : ℤ) : ℝ)) ((y1 - y0) / ((n + 1 : ℤ) : ℝ)) k i
        BoundsW.Holds r (f p.1 p.2 0) := by
  set dx := (x1 - x0) / ((n + 1 : ℤ) : ℝ) with hdx
  set dy := (y1 - y0) / ((n + 1 : ℤ) : ℝ) with hdy
  let Q : ℝ × ℝ × ℝ → Prop := fun q => ∃ k < 4, ∃ i : ℤ, 0 ≤ i ∧ i < n + 1 ∧
    q = f (BoundsW.edge x0 y0 x1 y1 dx dy k i).1 (BoundsW.edge x0 y0 x1 y1 dx dy k i).2 0
  let Good : Array ℝ × Array ℝ → Prop := fun s => BoundsW.Sized s ∧ ∀ q, Q q → BoundsW.Holds s q
  have main : ∃ r, walk f b ⟨false, false, io, oo, false⟩ #[x0, y0, z0] #[x1, y1, z1] n Dims.Two = .ok r ∧ Good r := by
    have zero : (0.0 : ℝ) = 0 := by norm_num
    unfold walk
    simp only [idx0, idx1, idx2, Bool.false_eq_true, false_and, if_false, Bool.false_and, not_false_eq_true,
      if_true, index_f64, pure_bind, zero]
    have e : (#[(0 : ℝ)] : Array ℝ) = ⟨[0]⟩ := rfl
    rw [e, ← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc]
    have ofI : ∀ m : ℤ, (Num.ofInt m : ℝ) = (m : ℝ) := fun _ => rfl
    simp only [ofI, num_sub, num_add, num_mul, num_div, ← hdx, ← hdy]
    refine BoundsW.range_bind (fun k (s : Array ℝ × Array ℝ) =>
      BoundsW.Filled (n + 1) k (fun q i => (BoundsW.edge x0 y0 x1 y1 dx dy q i).1) s.1 ∧
      BoundsW.Filled (n + 1) k (fun q i => (BoundsW.edge x0 y0 x1 y1 dx dy q i).2) s.2) (by omega)
      ⟨⟨by simp, fun _ _ i a b => by omega⟩, ⟨by simp, fun _ _ i a b => by omega⟩⟩ ?_ ?_
    case refine_1 =>
      intro i s i0 i1 h
      exact ⟨_, rfl, BoundsW.fill_step (n + 1) i _ s.1 i0 i1 h.1, BoundsW.fill_step (n + 1) i _ s.2 i0 i1 h.2⟩
    intro r h
    obtain ⟨⟨sx, fx⟩, ⟨sy, fy⟩⟩ := h
    have mp := BoundsB.map_all_pointwise f r.1 r.2 (Array.replicate (4 * (n + 1)).toNat 0) (by omega)
      (by simp; omega)
    obtain ⟨m1, m2, m3, mv⟩ := mp
    have good : Good (#[cmin HUGE (simple_min (map_all f r.1 r.2 (Array.replicate (4 * (n + 1)).toNat 0)).1),
        cmin HUGE (simple_min (map_all f r.1 r.2 (Array.replicate (4 * (n + 1)).toNat 0)).2.1),
        cmin HUGE (simple_min (map_all f r.1 r.2 (Array.replicate (4 * (n + 1)).toNat 0)).2.2)],
      #[cmax (-HUGE) (simple_max (map_all f r.1 r.2 (Array.replicate (4 * (n + 1)).toNat 0)).1),
        cmax (-HUGE) (simple_max (map_all f r.1 r.2 (Array.replicate (4 * (n + 1)).toNat 0)).2.1),
        cmax (-HUGE) (simple_max (map_all f r.1 r.2 (Array.replicate (4 * (n + 1)).toNat 0)).2.2)]) := by
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      rintro q ⟨k, hk, i, i0, i1, rfl⟩
      set j : ℕ := (i + (k : ℤ) * (n + 1)).toNat with hj
      have p : 0 ≤ (k : ℤ) * (n + 1) := mul_nonneg (Int.natCast_nonneg _) (by omega)
      have jz : (j : ℤ) = i + (k : ℤ) * (n + 1) := by omega
      have jl : (j : ℤ) < (r.1.size : ℤ) := by
        have : (k : ℤ) * (n + 1) ≤ 3 * (n + 1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have v := mv j (Int.natCast_nonneg _) jl
      have ex := fx k hk i i0 i1
      have ey := fy k hk i i0 i1
      have z : Rs.idx (Array.replicate (4 * (n + 1)).toNat (0 : ℝ)) j = 0 := by
        rw [BoundsB.idx_nat _ j (by simp; omega)]
        simp
      rw [z, jz, ex, ey] at v
      rw [← v, ← jz]
      exact BoundsW.first_holds _ _ _ _ _ (by omega) (by omega) j (by omega)
    refine BoundsW.loop_bind (P := Good) good ?_ (fun r hr => ⟨r, rfl, hr⟩)
    intro jj s hs
    refine BoundsW.loop_yield (P := Good) hs ?_
    intro i t ht
    split
    · exact ⟨_, rfl, BoundsW.widen3 t _ _ _ Q ht⟩
    · exact ⟨_, rfl, ht⟩
  obtain ⟨r, h1, h2, h3⟩ := main
  refine ⟨r, h1, h2.1, h2.2, fun k hk i i0 i1 => h3 _ ⟨k, hk, i, i0, i1, rfl⟩⟩

end ProjModel.Gen.proj.bounds
