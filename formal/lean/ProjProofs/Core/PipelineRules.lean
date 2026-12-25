import ProjProofs.Core.Pipeline
import ProjModel.Gen.iso19111.pipeline.s01

/-! # `iso19111::pipeline`: every rule on two adjacent steps, the loop over them, and the inverse of a chain -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC

/-- Only `xy` and `z` units: no time, nothing else. -/
def plainUnits (ps : Array Param) : Prop :=
  ∃ i o zi zo, ps = #[⟨"xy_in", i⟩, ⟨"xy_out", o⟩] ∨ ps = #[⟨"z_in", zi⟩, ⟨"z_out", zo⟩] ∨
    ps = #[⟨"xy_in", i⟩, ⟨"z_in", zi⟩, ⟨"xy_out", o⟩, ⟨"z_out", zo⟩]

theorem plain_xy (i o : String) : plainUnits #[⟨"xy_in", i⟩, ⟨"xy_out", o⟩] := ⟨i, o, i, o, Or.inl rfl⟩
theorem plain_z (i o : String) : plainUnits #[⟨"z_in", i⟩, ⟨"z_out", o⟩] := ⟨i, o, i, o, Or.inr (Or.inl rfl)⟩
theorem plain_xyz (i zi o zo : String) : plainUnits #[⟨"xy_in", i⟩, ⟨"z_in", zi⟩, ⟨"xy_out", o⟩, ⟨"z_out", zo⟩] :=
  ⟨i, o, zi, zo, Or.inr (Or.inr rfl)⟩

/-- What the `unitconvert` rules answer on a pair: nothing done, the pair gone, or one step that does the work of both. -/
def UnitRule (pre post : List Step) (a b : Step) (r : Option ℤ × Array Step) : Prop :=
  r = (none, (pre ++ a :: b :: post).toArray) ∨
  (((a.name = "unitconvert" ∧ b.name = "unitconvert") ∧ a.inverted = false ∧ b.inverted = false) ∧
    plainUnits a.params ∧ plainUnits b.params ∧
    ((r = (some (back_up (α := ℝ) (pre.length : ℤ)), (pre ++ post).toArray) ∧
        ∀ u : String → ℝ, (∀ n, u n ≠ 0) → ∀ q, convert u b.params (convert u a.params q) = q) ∨
      ∃ m, r = (some (back_up (α := ℝ) (pre.length : ℤ)), (pre ++ { b with params := m } :: post).toArray) ∧ plainUnits m ∧
        ∀ u : String → ℝ, (∀ n, u n ≠ 0) → ∀ q, convert u m q = convert u b.params (convert u a.params q)))

theorem delete_pair_all (pre post : List Step) (a b : Step) :
    delete_pair (α := ℝ) (pre ++ a :: b :: post).toArray (pre.length : ℤ) = (back_up (α := ℝ) (pre.length : ℤ), (pre ++ post).toArray) :=
  Prod.ext rfl (delete_pair_eq pre post a b)

theorem merge_into_cur_all (pre post : List Step) (a b : Step) (m : Array Param) :
    merge_into_cur (α := ℝ) (pre ++ a :: b :: post).toArray (pre.length : ℤ) m =
      (back_up (α := ℝ) (pre.length : ℤ), (pre ++ { b with params := m } :: post).toArray) :=
  Prod.ext rfl (merge_into_cur_eq pre post a b m)

theorem keep_z_only_all (pre post : List Step) (a b : Step) (i o : String) :
    keep_z_only (α := ℝ) (pre ++ a :: b :: post).toArray (pre.length : ℤ) i o =
      (back_up (α := ℝ) (pre.length : ℤ), if i = o then (pre ++ post).toArray else
        (pre ++ { b with params := #[⟨"z_in", i⟩, ⟨"z_out", o⟩] } :: post).toArray) := by
  refine Prod.ext ?_ (keep_z_only_eq pre post a b i o)
  unfold keep_z_only
  simp only [id_run, id_pure]
  split_ifs <;> rfl

theorem at0 (pre post : List Step) (a : Step) : Rs.idx (pre ++ a :: post).toArray (pre.length : ℤ) = a := by
  rw [idx_eq _ _ (by simp)]; simp [List.getElem_append]
theorem at1 (pre post : List Step) (a b : Step) : Rs.idx (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1) = b := by
  have e1 : ((pre.length : ℤ) + 1).toNat = pre.length + 1 := rfl
  rw [idx_eq _ _ (by simp [e1])]; simp [e1, List.getElem_append]

theorem unitconvert_rewrite_shape (pre post : List Step) (a b : Step) :
    UnitRule pre post a b (unitconvert_rewrite (α := ℝ) (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1)) := by
  unfold unitconvert_rewrite
  simp only [add_sub_cancel_right, at0, at1]
  by_cases c0 : ((a.name ≠ "unitconvert" ∨ b.name ≠ "unitconvert") ∨ a.inverted = true) ∨ b.inverted = true
  · rw [ite_eq_left c0]; exact Or.inl rfl
  rw [ite_eq_right c0]
  push Not at c0
  obtain ⟨⟨⟨na, nb⟩, ia⟩, ib⟩ := c0
  have names : (a.name = "unitconvert" ∧ b.name = "unitconvert") ∧ a.inverted = false ∧ b.inverted = false :=
    ⟨⟨na, nb⟩, by simpa using ia, by simpa using ib⟩
  obtain ⟨an, ai, ap⟩ := a
  obtain ⟨bn, bi, bp⟩ := b
  simp only at names na nb ia ib ⊢
  by_cases c1 : xy_pair_cancels (α := ℝ) ⟨an, ai, ap⟩ ⟨bn, bi, bp⟩ "xy_in" "xy_out" = true ∨
      xy_pair_cancels (α := ℝ) ⟨an, ai, ap⟩ ⟨bn, bi, bp⟩ "z_in" "z_out" = true
  · rw [ite_eq_left c1]
    simp only [id_run, id_pure, delete_pair_all]
    simp only [xy_pair_cancels, Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at c1
    rcases c1 with ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, k1⟩, k2⟩, k3⟩, k4⟩, v1⟩, v2⟩ | ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, k1⟩, k2⟩, k3⟩, k4⟩, v1⟩, v2⟩ <;>
    · obtain ⟨⟨q1, w1⟩, ⟨q2, w2⟩, rfl⟩ := two ap s1
      obtain ⟨⟨q3, w3⟩, ⟨q4, w4⟩, rfl⟩ := two bp s2
      simp only [idx0, idx1] at k1 k2 k3 k4 v1 v2
      subst k1 k2 k3 k4 v1 v2
      refine Or.inr ⟨names, by first | exact plain_xy _ _ | exact plain_z _ _, by first | exact plain_xy _ _ | exact plain_z _ _,
        Or.inl ⟨rfl, fun u hu q => ?_⟩⟩
      have h3 := hu w3
      have h4 := hu w4
      simp only [convert_xy, convert_z]
      ext <;> simp only <;> field_simp
  rw [ite_eq_right c1]
  by_cases c2 : (Int.ofNat ap.size = 4 ∧ Int.ofNat bp.size = 4) ∧ xyz_pair_cancels (α := ℝ) ⟨an, ai, ap⟩ ⟨bn, bi, bp⟩ = true
  · rw [ite_eq_left c2]
    simp only [id_run, id_pure, delete_pair_all]
    simp only [xyz_pair_cancels, Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at c2
    obtain ⟨⟨s1, s2⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, v1⟩, v2⟩, v3⟩, v4⟩⟩ := c2
    obtain ⟨⟨q1, w1⟩, ⟨q2, w2⟩, ⟨q3, w3⟩, ⟨q4, w4⟩, rfl⟩ := four ap s1
    obtain ⟨⟨r1, x1⟩, ⟨r2, x2⟩, ⟨r3, x3⟩, ⟨r4, x4⟩, rfl⟩ := four bp s2
    simp only [idx0, idx1, idx2, idx3] at k1 k2 k3 k4 k5 k6 k7 k8 v1 v2 v3 v4
    subst k1 k2 k3 k4 k5 k6 k7 k8 v1 v2 v3 v4
    refine Or.inr ⟨names, plain_xyz _ _ _ _, plain_xyz _ _ _ _, Or.inl ⟨rfl, fun u hu q => ?_⟩⟩
    have h1 := hu x1
    have h2 := hu x2
    have h3 := hu x3
    have h4 := hu x4
    simp only [convert_xyz]
    ext <;> simp only <;> field_simp
  rw [ite_eq_right c2]
  clear c1 c2
  unfold unitconvert_merge
  simp only [add_sub_cancel_right, at0, at1]
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 c9
  · obtain ⟨i, o, rfl⟩ := pair_shape _ _ _ c1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c1.2
    simp only [id_run, id_pure, merge_into_cur_all, idx0, idx1]
    refine Or.inr ⟨names, plain_xy _ _, plain_z _ _, Or.inr ⟨_, rfl, plain_xyz _ _ _ _, fun u hu q => ?_⟩⟩
    simp only [convert_xy, convert_z, convert_xyz]
  · obtain ⟨i, o, rfl⟩ := pair_shape _ _ _ c2.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c2.2
    simp only [id_run, id_pure, merge_into_cur_all, idx0, idx1]
    refine Or.inr ⟨names, plain_z _ _, plain_xy _ _, Or.inr ⟨_, rfl, plain_xyz _ _ _ _, fun u hu q => ?_⟩⟩
    simp only [convert_xy, convert_z, convert_xyz]
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c3.1.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c3.1.1.2
    have v1 := c3.1.2
    have v2 := c3.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    simp only [id_run, id_pure, keep_z_only_all, idx0, idx1, idx2, idx3]
    split_ifs with z
    · subst z
      refine Or.inr ⟨names, plain_xy _ _, plain_xyz _ _ _ _, Or.inl ⟨rfl, fun u hu q => ?_⟩⟩
      have h1 := hu i
      have h2 := hu o
      have h3 := hu zi
      simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
    · refine Or.inr ⟨names, plain_xy _ _, plain_xyz _ _ _ _, Or.inr ⟨_, rfl, plain_z _ _, fun u hu q => ?_⟩⟩
      have h1 := hu i
      have h2 := hu o
      simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c4.1.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c4.1.1.2
    have v1 := c4.1.2
    have v2 := c4.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    simp only [id_run, id_pure, keep_z_only_all, idx0, idx1, idx2, idx3]
    split_ifs with z
    · subst z
      refine Or.inr ⟨names, plain_xyz _ _ _ _, plain_xy _ _, Or.inl ⟨rfl, fun u hu q => ?_⟩⟩
      have h1 := hu i
      have h2 := hu o
      have h3 := hu zi
      simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
    · refine Or.inr ⟨names, plain_xyz _ _ _ _, plain_xy _ _, Or.inr ⟨_, rfl, plain_z _ _, fun u hu q => ?_⟩⟩
      have h1 := hu i
      have h2 := hu o
      simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c5.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c5.1.2
    have v1 := c5.2
    simp only [idx0, idx1, idx2, idx3] at v1
    subst v1
    simp only [id_run, id_pure, merge_into_cur_all, idx0, idx1, idx2, idx3]
    refine Or.inr ⟨names, plain_xyz _ _ _ _, plain_z _ _, Or.inr ⟨_, rfl, plain_xyz _ _ _ _, fun u hu q => ?_⟩⟩
    have h1 := hu zo
    simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c6.1.1
    obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c6.1.2
    have v1 := c6.2
    simp only [idx0, idx1, idx2, idx3] at v1
    subst v1
    simp only [id_run, id_pure, merge_into_cur_all, idx0, idx1, idx2, idx3]
    refine Or.inr ⟨names, plain_z _ _, plain_xyz _ _ _ _, Or.inr ⟨_, rfl, plain_xyz _ _ _ _, fun u hu q => ?_⟩⟩
    have h1 := hu o'
    simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c7.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c7.1.2
    have v1 := c7.2
    simp only [idx0, idx1, idx2, idx3] at v1
    subst v1
    simp only [id_run, id_pure, merge_into_cur_all, idx0, idx1, idx2, idx3]
    refine Or.inr ⟨names, plain_xyz _ _ _ _, plain_xy _ _, Or.inr ⟨_, rfl, plain_xyz _ _ _ _, fun u hu q => ?_⟩⟩
    have h1 := hu o
    simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c8.1.1.1
    obtain ⟨i', zi', o', zo', rfl⟩ := xyz_shape _ c8.1.1.2
    have v1 := c8.1.2
    have v2 := c8.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    simp only [id_run, id_pure, merge_into_cur_all, idx0, idx1, idx2, idx3]
    refine Or.inr ⟨names, plain_xyz _ _ _ _, plain_xyz _ _ _ _, Or.inr ⟨_, rfl, plain_xyz _ _ _ _, fun u hu q => ?_⟩⟩
    have h1 := hu o
    have h2 := hu zi'
    simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c9.1.1.1
    obtain ⟨i', zi', o', zo', rfl⟩ := xyz_shape _ c9.1.1.2
    have v1 := c9.1.2
    have v2 := c9.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    simp only [id_run, id_pure, merge_into_cur_all, idx0, idx1, idx2, idx3]
    refine Or.inr ⟨names, plain_xyz _ _ _ _, plain_xyz _ _ _ _, Or.inr ⟨_, rfl, plain_xyz _ _ _ _, fun u hu q => ?_⟩⟩
    have h1 := hu i'
    have h2 := hu zi
    simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · exact Or.inl rfl

/-! ## What the steps do -/

/-- A point of a pipeline: `x, y, z`, the time, and one stack for each key of `push`. -/
abbrev Pt := (ℝ × ℝ × ℝ) × ℝ × (String → List ℝ)

def getAxis (k : String) (q : Pt) : ℝ :=
  if k = "v_1" then q.1.1 else if k = "v_2" then q.1.2.1 else if k = "v_3" then q.1.2.2 else if k = "v_4" then q.2.1 else 0
def putAxis (k : String) (v : ℝ) (q : Pt) : Pt :=
  if k = "v_1" then ((v, q.1.2), q.2) else if k = "v_2" then ((q.1.1, v, q.1.2.2), q.2) else
    if k = "v_3" then ((q.1.1, q.1.2.1, v), q.2) else if k = "v_4" then (q.1, v, q.2.2) else q
def pushOne (k : String) (q : Pt) : Pt := (q.1, q.2.1, Function.update q.2.2 k (getAxis k q :: q.2.2 k))
def popOne (k : String) (q : Pt) : Pt :=
  match q.2.2 k with
  | [] => q
  | v :: s => putAxis k v (q.1, q.2.1, Function.update q.2.2 k s)

theorem pop_push_one (k : String) (q : Pt) : popOne k (pushOne k q) = q := by
  unfold popOne pushOne
  simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  unfold putAxis getAxis
  split_ifs <;> rfl

/-- `+order=` of `axisswap`, forward and backward, for the orders that the rules know. -/
def axis (o : String) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if o = "2,1" then (p.2.1, p.1, p.2.2) else if o = "2,-1" then (p.2.1, -p.1, p.2.2) else
    if o = "-2,1" then (-p.2.1, p.1, p.2.2) else if o = "1,-2" then (p.1, -p.2.1, p.2.2) else (-p.2.1, -p.1, p.2.2)
def axisBack (o : String) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if o = "2,-1" then axis "-2,1" p else if o = "-2,1" then axis "2,-1" p else axis o p
def knownOrder (o : String) : Prop := o = "2,1" ∨ o = "2,-1" ∨ o = "-2,1" ∨ o = "1,-2" ∨ o = "-2,-1"

theorem axisBack_axis (o : String) (p : ℝ × ℝ × ℝ) : axisBack o (axis o p) = p := by
  unfold axisBack axis
  split_ifs <;> simp_all

/-- What the steps that the rules look at do to a point: `u` gives the unit of a name, `e` the epoch of a text. Every other
step is free, but for `undo`. -/
structure Meaning (u e : String → ℝ) (act : Step → Pt → Pt) : Prop where
  units : ∀ s, s.name = "unitconvert" → s.inverted = false → plainUnits s.params → ∀ q, act s q = (convert u s.params q.1, q.2)
  units_xy : ∀ s, s.name = "unitconvert" → ∀ q : Pt, act s (axis "2,1" q.1, q.2) = (axis "2,1" (act s q).1, (act s q).2)
  axes : ∀ s o, s.name = "axisswap" → s.params = #[⟨"order", o⟩] → knownOrder o →
    ∀ q, act s q = ((if s.inverted = true then axisBack o else axis o) q.1, q.2)
  push : ∀ s k v, s.name = "push" → s.inverted = false → s.params = #[⟨k, v⟩] → ∀ q, act s q = pushOne k q
  pop : ∀ s k v, s.name = "pop" → s.inverted = false → s.params = #[⟨k, v⟩] → ∀ q, act s q = popOne k q
  longlat : ∀ s v, s.name = "longlat" → s.params = #[⟨"ellps", v⟩] → ∀ q, act s q = q
  epoch : ∀ s v, s.name = "set" → s.inverted = false → s.params = #[⟨"v_4", v⟩] ∨ s.params = #[⟨"v_4", v⟩, ⟨"omit_inv", ""⟩] →
    ∀ q, act s q = (q.1, e v, q.2.2)
  no_epoch : ∀ s v, s.name = "set" → s.inverted = false → s.params = #[⟨"v_4", v⟩, ⟨"omit_fwd", ""⟩] → ∀ q, act s q = q
  undo : ∀ a b, a.name = b.name → a.params = b.params → b.inverted ≠ a.inverted →
    a.name ≠ "push" → a.name ≠ "pop" → a.name ≠ "set" → ∀ q, act b (act a q) = q

/-- The three rules that change the numbers, in PROJ too: `pop` then `push`, `cart` from GRS80 to WGS84, two Helmert steps.
And a `push`, `pop` or `set` with `+inv`, that `drop_noops` and `normalize_inverses` take away first. -/
structure Exact (a b : Step) : Prop where
  stack : ¬ (a.name = "pop" ∧ b.name = "push")
  cart : ¬ (a.name = "cart" ∧ b.name = "cart" ∧ a.params ≠ b.params)
  helmert : ¬ (a.name = "helmert" ∧ b.name = "helmert")
  left : a.name = "push" ∨ a.name = "pop" ∨ a.name = "set" → a.inverted = false
  right : b.name = "push" ∨ b.name = "pop" ∨ b.name = "set" → b.inverted = false

def Sub (l l' : List Step) : Prop :=
  ∀ s ∈ l, ∃ s' ∈ l', s.name = s'.name ∧ (s.inverted = true → s'.inverted = true) ∧ (s.name = "set" → s.params = s'.params)
theorem Sub.of_subset {l l' : List Step} (h : l ⊆ l') : Sub l l' := fun s hs => ⟨s, h hs, rfl, id, fun _ => rfl⟩

/-- A step that `omit_inv_then_epoch` may look at. -/
def lateEpoch (s : Step) : Prop := s.name = "set" ∧ s.params.size = 2

/-- What a rule must do at the pair after `pre`: keep the meaning, bring no new kind of step, and move on or shorten. -/
def Fine (act : Step → Pt → Pt) (pre rest : List Step) (r : Option ℤ × Array Step) : Prop :=
  r = (none, (pre ++ rest).toArray) ∨ ∃ n mid, r = (some n, (pre ++ mid).toArray) ∧
    (∀ q, mid.foldl (fun p s => act s p) q = rest.foldl (fun p s => act s p) q) ∧ Sub mid rest ∧
    (1 ≤ n ∨ n = pre.length ∧ ∃ s ∈ rest, lateEpoch s) ∧ 3 * (mid.length : ℤ) - n < 3 * (rest.length : ℤ) - (pre.length + 1)

theorem back_up_bounds {n : ℕ} (h : n < 2 ^ 64) : (1 : ℤ) ≤ back_up (α := ℝ) (n : ℤ) ∧ (n : ℤ) - 1 ≤ back_up (α := ℝ) (n : ℤ) := by
  unfold back_up Rs.imax Rs.imin
  constructor <;> omega

section arrays
variable (pre l : List Step) (a b c v : Step)
theorem er0 : (pre ++ a :: l).toArray.eraseIdxIfInBounds (pre.length : ℤ).toNat = (pre ++ l).toArray := by
  apply Array.toList_inj.mp; simp [List.eraseIdx_append]
theorem er1 : (pre ++ a :: b :: l).toArray.eraseIdxIfInBounds ((pre.length : ℤ) + 1).toNat = (pre ++ a :: l).toArray := by
  have e1 : ((pre.length : ℤ) + 1).toNat = pre.length + 1 := rfl
  apply Array.toList_inj.mp; simp [e1, List.eraseIdx_append]
theorem er2 : (pre ++ a :: b :: c :: l).toArray.eraseIdxIfInBounds ((pre.length : ℤ) + 1 + 1).toNat = (pre ++ a :: b :: l).toArray := by
  have e1 : ((pre.length : ℤ) + 1 + 1).toNat = pre.length + 2 := rfl
  apply Array.toList_inj.mp; simp [e1, List.eraseIdx_append]
theorem set0 : Rs.setIdx (pre ++ a :: l).toArray (pre.length : ℤ) v = (pre ++ v :: l).toArray := by
  unfold Rs.setIdx; apply Array.toList_inj.mp; simp [List.set_append]
theorem set1 : Rs.setIdx (pre ++ a :: b :: l).toArray ((pre.length : ℤ) + 1) v = (pre ++ a :: v :: l).toArray := by
  have e1 : ((pre.length : ℤ) + 1).toNat = pre.length + 1 := rfl
  unfold Rs.setIdx; apply Array.toList_inj.mp; simp [e1, List.set_append]
theorem at2 : Rs.idx (pre ++ a :: b :: c :: l).toArray ((pre.length : ℤ) + 1 + 1) = c := by
  have e1 : ((pre.length : ℤ) + 1 + 1).toNat = pre.length + 2 := rfl
  rw [idx_eq _ _ (by simp [e1])]; simp [e1, List.getElem_append]
end arrays

theorem one {β : Type} (x : Array β) (h : Int.ofNat x.size = 1) : ∃ a, x = #[a] := by
  obtain ⟨l⟩ := x
  have h : l.length = 1 := Int.ofNat.inj h
  match l, h with
  | [a], _ => exact ⟨a, rfl⟩

theorem not_last (pre post : List Step) (a b : Step)
    (h : ¬ (decide ((pre.length : ℤ) + 1 + 1 = Int.ofNat (pre ++ a :: b :: post).toArray.size) = true)) : ∃ c t, post = c :: t := by
  cases post with
  | nil => exact absurd (by simp; omega) h
  | cons c t => exact ⟨c, t, rfl⟩

theorem order_shape (s : Step) (o : String) (h1 : Int.ofNat s.params.size = 1)
    (h2 : Param.is (α := ℝ) (Rs.idx s.params 0) "order" o = true) : s.params = #[⟨"order", o⟩] := by
  obtain ⟨⟨k, v⟩, e⟩ := one _ h1
  rw [e] at h2 ⊢
  simp only [Param.is, idx0, Bool.and_eq_true, decide_eq_true_eq] at h2
  rw [of_decide_eq_true h2.1, of_decide_eq_true h2.2]

end ProjModel.Gen.iso19111.pipeline.rules
