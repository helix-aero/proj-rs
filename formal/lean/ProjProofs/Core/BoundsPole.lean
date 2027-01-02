import ProjProofs.LemmasC
import ProjModel.Gen.proj.bounds.s02

/-! # A box that holds a pole of a geographic output takes every longitude and reaches that pole -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.proj.bounds

open LotC
open ProjModel.Gen.proj (ProjError)

theorem BoundsN.loop_bind {σ γ : Type} {P : σ → Prop} {Q : γ → Prop} {l : Array ℤ} {s : σ}
    {f : ℤ → σ → Except ProjError (ForInStep σ)} {k : σ → Except ProjError γ}
    (h0 : P s) (step : ∀ i s, P s → ∃ s', f i s = .ok (.yield s') ∧ P s')
    (hk : ∀ r, P r → ∃ v, k r = .ok v ∧ Q v) : ∃ v, (forIn l s f >>= k) = .ok v ∧ Q v := by
  obtain ⟨r, h1, h2⟩ := array_ok l s f (fun _ s => P s) h0 (fun i hi s hs => step _ s hs)
  obtain ⟨v, h3, h4⟩ := hk r h2
  exact ⟨v, by rw [h1]; exact h3, h4⟩

theorem BoundsN.loop_yield {σ : Type} {P : σ → Prop} {l : Array ℤ} {s : σ}
    {f : ℤ → σ → Except ProjError (ForInStep σ)}
    (h0 : P s) (step : ∀ i s, P s → ∃ s', f i s = .ok (.yield s') ∧ P s') :
    ∃ s', (forIn l s f >>= fun t => (.ok (.yield t) : Except ProjError (ForInStep σ))) = .ok (.yield s') ∧ P s' := by
  obtain ⟨r, h1, h2⟩ := array_ok l s f (fun _ s => P s) h0 (fun i hi s hs => step _ s hs)
  exact ⟨r, by rw [h1]; rfl, h2⟩

/-- `map_all` sends each point of the three columns through `forward`, in place. -/
theorem BoundsN.map_all_pointwise (f : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (x y z : Array ℝ) (hy : y.size = x.size)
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
theorem BoundsP.loop_bind {σ γ : Type} {P : σ → Prop} {Q : γ → Prop} {l : Array ℤ} {s : σ}
    {f : ℤ → σ → Except ProjError (ForInStep σ)} {k : σ → Except ProjError γ}
    (h0 : P s) (step : ∀ i s, P s → ∃ s', f i s = .ok (.yield s') ∧ P s')
    (hk : ∀ r, P r → ∃ v, k r = .ok v ∧ Q v) : ∃ v, (forIn l s f >>= k) = .ok v ∧ Q v := by
  obtain ⟨r, h1, h2⟩ := array_ok l s f (fun _ s => P s) h0 (fun i hi s hs => step _ s hs)
  obtain ⟨v, h3, h4⟩ := hk r h2
  exact ⟨v, by rw [h1]; exact h3, h4⟩
theorem BoundsP.cmin_le (a b : ℝ) : cmin a b ≤ a := by
  show (if b < a then b else a) ≤ a
  split_ifs with h
  · exact h.le
  · exact le_rfl
theorem BoundsP.le_cmax (a b : ℝ) : a ≤ cmax a b := by
  show a ≤ (if a < b then b else a)
  split_ifs with h
  · exact h.le
  · exact le_rfl
/-- The same when the rest of the function is the next round of an outer loop. -/
theorem BoundsP.loop_yield {σ : Type} {P : σ → Prop} {l : Array ℤ} {s : σ}
    {f : ℤ → σ → Except ProjError (ForInStep σ)}
    (h0 : P s) (step : ∀ i s, P s → ∃ s', f i s = .ok (.yield s') ∧ P s') :
    ∃ s', (forIn l s f >>= fun t => (.ok (.yield t) : Except ProjError (ForInStep σ))) = .ok (.yield s') ∧ P s' := by
  obtain ⟨r, h1, h2⟩ := array_ok l s f (fun _ s => P s) h0 (fun i hi s hs => step _ s hs)
  exact ⟨r, by rw [h1]; rfl, h2⟩
/-- The box `(lo, hi)` covers the point `q`: below it on both axes, above it where `q` is not `HUGE`. -/
def BoundsP.Holds (s : Array ℝ × Array ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  Rs.idx s.1 0 ≤ q.1 ∧ Rs.idx s.1 1 ≤ q.2.1 ∧
    (q.1 ≠ (HUGE : ℝ) → q.1 ≤ Rs.idx s.2 0) ∧ (q.2.1 ≠ (HUGE : ℝ) → q.2.1 ≤ Rs.idx s.2 1)
def BoundsP.Sized (s : Array ℝ × Array ℝ) : Prop := s.1.size = 3 ∧ s.2.size = 3
/-- One more value on one axis of the box never loses a point already covered. -/
theorem BoundsP.widen (lo hi : Array ℝ) (k : ℤ) (hk : 0 ≤ k) (a b : ℝ) (q : ℝ × ℝ × ℝ)
    (hs : BoundsP.Sized (lo, hi)) (k3 : k < 3) (h : BoundsP.Holds (lo, hi) q) :
    BoundsP.Holds (Rs.setIdx lo k (cmin (Rs.idx lo k) a), Rs.setIdx hi k (cmax (Rs.idx hi k) b)) q ∧
      BoundsP.Sized (Rs.setIdx lo k (cmin (Rs.idx lo k) a), Rs.setIdx hi k (cmax (Rs.idx hi k) b)) := by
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
    · rw [e]; exact BoundsP.cmin_le _ _
    · exact le_rfl
  have hw : ∀ j : ℤ, 0 ≤ j → Rs.idx hi j ≤ Rs.idx (Rs.setIdx hi k (cmax (Rs.idx hi k) b)) j := by
    intro j j0
    rw [idx_setIdx hi k j _ hk j0 a2]
    split_ifs with e
    · rw [e]; exact BoundsP.le_cmax _ _
    · exact le_rfl
  refine ⟨⟨(lw 0 le_rfl).trans h1, (lw 1 (by omega)).trans h2, fun n => (h3 n).trans (hw 0 le_rfl),
    fun n => (h4 n).trans (hw 1 (by omega))⟩, by simpa using s1, by simpa using s2⟩
/-- The six updates of one interior point. -/
theorem BoundsP.widen3 (s : Array ℝ × Array ℝ) (u v w : ℝ) (P : ℝ × ℝ × ℝ → Prop)
    (h : BoundsP.Sized s ∧ ∀ q, P q → BoundsP.Holds s q) :
    let lo0 := Rs.setIdx s.1 0 (cmin (Rs.idx s.1 0) u)
    let hi0 := Rs.setIdx s.2 0 (cmax (Rs.idx s.2 0) u)
    let lo1 := Rs.setIdx lo0 1 (cmin (Rs.idx lo0 1) v)
    let hi1 := Rs.setIdx hi0 1 (cmax (Rs.idx hi0 1) v)
    let t := (Rs.setIdx lo1 2 (cmin (Rs.idx lo1 2) w), Rs.setIdx hi1 2 (cmax (Rs.idx hi1 2) w))
    BoundsP.Sized t ∧ ∀ q, P q → BoundsP.Holds t q := by
  intro lo0 hi0 lo1 hi1 t
  have one : ∀ (s : Array ℝ × Array ℝ) (k : ℤ) (a b : ℝ), 0 ≤ k → k < 3 →
      (BoundsP.Sized s ∧ ∀ q, P q → BoundsP.Holds s q) →
      BoundsP.Sized (Rs.setIdx s.1 k (cmin (Rs.idx s.1 k) a), Rs.setIdx s.2 k (cmax (Rs.idx s.2 k) b)) ∧
        ∀ q, P q → BoundsP.Holds (Rs.setIdx s.1 k (cmin (Rs.idx s.1 k) a), Rs.setIdx s.2 k (cmax (Rs.idx s.2 k) b)) q := by
    rintro ⟨lo, hi⟩ k a b k0 k3 ⟨sz, h⟩
    refine ⟨?_, fun q hq => (BoundsP.widen lo hi k k0 a b q sz k3 (h q hq)).1⟩
    exact ⟨by simpa using sz.1, by simpa using sz.2⟩
  exact one (lo1, hi1) 2 w w (by omega) (by omega) (one (lo0, hi0) 1 v v (by omega) (by omega)
    (one s 0 u u (by omega) (by omega) h))
/-- The four edges as the walk lays them out, `side` points each. -/
def BoundsP.edge (x0 y0 x1 y1 dx dy : ℝ) (k : ℕ) (i : ℤ) : ℝ × ℝ :=
  match k with
  | 0 => (x0, y1 - (i : ℝ) * dy)
  | 1 => (x0 + (i : ℝ) * dx, y0)
  | 2 => (x1, y0 + (i : ℝ) * dy)
  | _ => (x1 - (i : ℝ) * dx, y1)
/-- The images of the columns of one interior row stay geographic when `f` only answers geographic points. -/
theorem BoundsN.row_in_range (f : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (x y z : Array ℝ) (hy : y.size = x.size)
    (hz : z.size = x.size) (i : ℤ) (rg : ∀ x y z, |(f x y z).1| ≤ 180 ∧ |(f x y z).2.1| ≤ 90) :
    |Rs.idx (map_all f x y z).1 i| ≤ 180 ∧ |Rs.idx (map_all f x y z).2.1 i| ≤ 90 := by
  obtain ⟨s1, s2, s3, v⟩ := BoundsN.map_all_pointwise f x y z hy hz
  have cast : ∀ a : Array ℝ, Rs.idx a i = Rs.idx a (i.toNat : ℤ) := by
    intro a
    unfold Rs.idx
    rw [Int.toNat_natCast]
  rw [cast (map_all f x y z).1, cast (map_all f x y z).2.1]
  by_cases h : i.toNat < x.size
  · have e := v i.toNat (Int.natCast_nonneg _) (by omega)
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    dsimp only at e1 e2
    rw [e1, e2]
    exact rg _ _ _
  · have out : ∀ a : Array ℝ, a.size = x.size → Rs.idx a (i.toNat : ℤ) = 0 := by
      intro a ha
      unfold Rs.idx
      rw [Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      rfl
    rw [out _ s1, out _ s2]
    norm_num

/-- Longitude from -180 to 180 and the pole's latitude reached; exactly these when every image is a geographic
point. `side = 1` is the north pole, `side = -1` the south pole. -/
def BoundsN.Capped (f : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (north : Bool) (s : Array ℝ × Array ℝ) : Prop :=
  s.1.size = 3 ∧ s.2.size = 3 ∧ Rs.idx s.1 0 ≤ -180 ∧ 180 ≤ Rs.idx s.2 0 ∧
    (if north then 90 ≤ Rs.idx s.2 1 else Rs.idx s.1 1 ≤ -90) ∧
    ((∀ x y z, |(f x y z).1| ≤ 180 ∧ |(f x y z).2.1| ≤ 90) →
      Rs.idx s.1 0 = -180 ∧ Rs.idx s.2 0 = 180 ∧ (if north then Rs.idx s.2 1 = 90 else Rs.idx s.1 1 = -90))

/-- One interior point keeps the cap. -/
theorem BoundsN.keeps (f : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (north : Bool) (l0 l1 l2 h0 h1 h2 u v w : ℝ)
    (hu : (∀ x y z, |(f x y z).1| ≤ 180 ∧ |(f x y z).2.1| ≤ 90) → |u| ≤ 180 ∧ |v| ≤ 90)
    (h : BoundsN.Capped f north (#[l0, l1, l2], #[h0, h1, h2])) :
    BoundsN.Capped f north (#[cmin l0 u, cmin l1 v, cmin l2 w], #[cmax h0 u, cmax h1 v, cmax h2 w]) := by
  have mn : ∀ a b : ℝ, cmin a b = min a b := by
    intro a b
    show (if b < a then b else a) = min a b
    split_ifs with c
    · rw [min_eq_right c.le]
    · rw [min_eq_left (not_lt.mp c)]
  have mx : ∀ a b : ℝ, cmax a b = max a b := by
    intro a b
    show (if a < b then b else a) = max a b
    split_ifs with c
    · rw [max_eq_right c.le]
    · rw [max_eq_left (not_lt.mp c)]
  obtain ⟨-, -, a, b, c, d⟩ := h
  refine ⟨rfl, rfl, ?_, ?_, ?_, fun r => ?_⟩
  · show cmin l0 u ≤ -180
    rw [mn]; exact (min_le_left _ _).trans a
  · show 180 ≤ cmax h0 u
    rw [mx]; exact b.trans (le_max_left _ _)
  · cases north
    · show cmin l1 v ≤ -90
      rw [mn]; exact (min_le_left _ _).trans c
    · show 90 ≤ cmax h1 v
      rw [mx]; exact le_trans c (le_max_left _ _)
  · obtain ⟨e1, e2, e3⟩ := d r
    obtain ⟨bu, bv⟩ := hu r
    rw [abs_le] at bu bv
    have e1' : l0 = -180 := e1
    have e2' : h0 = 180 := e2
    refine ⟨?_, ?_, ?_⟩
    · show cmin l0 u = -180
      rw [mn, e1']; exact min_eq_left bu.1
    · show cmax h0 u = 180
      rw [mx, e2']; exact max_eq_left bu.2
    · cases north
      · have e3' : l1 = -90 := e3
        show cmin l1 v = -90
        rw [mn, e3']; exact min_eq_left bv.1
      · have e3' : h1 = 90 := e3
        show cmax h1 v = 90
        rw [mx, e3']; exact max_eq_left bv.2

theorem BoundsN.three (a : Array ℝ) (h : a.size = 3) : ∃ x y z, a = #[x, y, z] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩

/-- Geographic output, longitude first, projected input, 2D box: when the back transform puts a pole strictly
inside the box, the walk answers with every longitude and with that pole. -/
theorem BoundsN.walk_pole (f b : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (io : Order) (x0 y0 z0 x1 y1 z1 : ℝ) (n : ℤ)
    (north : Bool) (hn : pole_in_box b Order.LonLat 90 #[x0, y0, x1, y1] = north)
    (hs : north = false → pole_in_box b Order.LonLat (-90) #[x0, y0, x1, y1] = true) :
    ∃ r, walk f b ⟨false, true, io, Order.LonLat, false⟩ #[x0, y0, z0] #[x1, y1, z1] n Dims.Two = .ok r ∧
      BoundsN.Capped f north r := by
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have p90 : (90.0 : ℝ) = 90 := by norm_num
  have m90 : (-90.0 : ℝ) = -90 := by norm_num
  have p180 : (180.0 : ℝ) = 180 := by norm_num
  have m180 : (-180.0 : ℝ) = -180 := by norm_num
  have ne : ¬ Order.LonLat = Order.LatLon := by decide
  unfold walk
  simp only [idx0, idx1, idx2, Bool.false_eq_true, false_and, if_false, Bool.true_and, not_true, if_true,
    index_f64, pure_bind, zero, p90, m90, p180, m180, hn, ne, and_false, not_false_eq_true]
  have e : (#[(0 : ℝ)] : Array ℝ) = ⟨[0]⟩ := rfl
  rw [e, ← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc]
  refine BoundsN.loop_bind (P := fun _ => True) trivial (fun i s _ => ⟨_, rfl, trivial⟩) ?_
  intro r _
  cases north with
  | true =>
    simp only [if_true, pure_bind, not_false_eq_true, bind_assoc]
    refine BoundsN.loop_bind (P := BoundsN.Capped f true) ?_ ?_ (fun t ht => ⟨t, rfl, ht⟩)
    · exact ⟨rfl, rfl, le_of_eq (rfl : (-180 : ℝ) = -180), le_of_eq (rfl : (180 : ℝ) = 180),
        le_of_eq (rfl : (90 : ℝ) = 90), fun _ => ⟨rfl, rfl, rfl⟩⟩
    · intro jj s hs'
      refine BoundsN.loop_yield (P := BoundsN.Capped f true) hs' ?_
      intro i t ht
      split
      · obtain ⟨l0, l1, l2, el⟩ := BoundsN.three t.1 ht.1
        obtain ⟨h0, h1, h2, eh⟩ := BoundsN.three t.2 ht.2.1
        have ht' : BoundsN.Capped f true (#[l0, l1, l2], #[h0, h1, h2]) := by
          rw [← el, ← eh]; exact ht
        rw [el, eh]
        refine ⟨_, rfl, BoundsN.keeps f true l0 l1 l2 h0 h1 h2 _ _ _ ?_ ht'⟩
        intro rg
        exact BoundsN.row_in_range f _ _ _ (by simp) (by simp) i rg
      · exact ⟨_, rfl, ht⟩
  | false =>
    simp only [Bool.false_eq_true, if_false, hs rfl, if_true, pure_bind, not_false_eq_true, bind_assoc]
    refine BoundsN.loop_bind (P := BoundsN.Capped f false) ?_ ?_ (fun t ht => ⟨t, rfl, ht⟩)
    · exact ⟨rfl, rfl, le_of_eq (rfl : (-180 : ℝ) = -180), le_of_eq (rfl : (180 : ℝ) = 180),
        le_of_eq (rfl : (-90 : ℝ) = -90), fun _ => ⟨rfl, rfl, rfl⟩⟩
    · intro jj s hs'
      refine BoundsN.loop_yield (P := BoundsN.Capped f false) hs' ?_
      intro i t ht
      split
      · obtain ⟨l0, l1, l2, el⟩ := BoundsN.three t.1 ht.1
        obtain ⟨h0, h1, h2, eh⟩ := BoundsN.three t.2 ht.2.1
        have ht' : BoundsN.Capped f false (#[l0, l1, l2], #[h0, h1, h2]) := by
          rw [← el, ← eh]; exact ht
        rw [el, eh]
        refine ⟨_, rfl, BoundsN.keeps f false l0 l1 l2 h0 h1 h2 _ _ _ ?_ ht'⟩
        intro rg
        exact BoundsN.row_in_range f _ _ _ (by simp) (by simp) i rg
      · exact ⟨_, rfl, ht⟩

end ProjModel.Gen.proj.bounds
