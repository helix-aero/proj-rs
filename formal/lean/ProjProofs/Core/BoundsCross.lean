import ProjProofs.LemmasC
import ProjModel.Gen.proj.bounds.s02

/-! # The western bound of a ring that crosses the antimeridian -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.proj.bounds

open LotC

/-- `v` is the smallest value of the ring over the places `S`. -/
def BoundsC.MinOn (data : Array ℝ) (S : ℤ → Prop) (v : ℝ) : Prop :=
  (∃ j : ℤ, S j ∧ v = Rs.idx data j) ∧ ∀ j : ℤ, S j → v ≤ Rs.idx data j

theorem BoundsC.minOn_single (data : Array ℝ) (S : ℤ → Prop) (i : ℤ) (hS : ∀ j, S j ↔ j = i) :
    BoundsC.MinOn data S (Rs.idx data i) :=
  ⟨⟨i, (hS i).2 rfl, rfl⟩, fun j h => by rw [(hS j).1 h]⟩

theorem BoundsC.minOn_add (data : Array ℝ) (S T : ℤ → Prop) (i : ℤ) (m : ℝ) (hT : ∀ j, T j ↔ S j ∨ j = i)
    (h : BoundsC.MinOn data S m) : BoundsC.MinOn data T (if Rs.idx data i < m then Rs.idx data i else m) := by
  obtain ⟨⟨k, k0, ke⟩, le⟩ := h
  split_ifs with c
  · refine ⟨⟨i, (hT i).2 (Or.inr rfl), rfl⟩, fun j hj => ?_⟩
    rcases (hT j).1 hj with s | e
    · exact c.le.trans (le j s)
    · rw [e]
  · refine ⟨⟨k, (hT k).2 (Or.inl k0), ke⟩, fun j hj => ?_⟩
    rcases (hT j).1 hj with s | e
    · exact le j s
    · rw [e]; exact not_lt.mp c

theorem BoundsC.minOn_congr (data : Array ℝ) (S T : ℤ → Prop) (m : ℝ) (hT : ∀ j, T j ↔ S j)
    (h : BoundsC.MinOn data S m) : BoundsC.MinOn data T m := by
  have : S = T := funext fun j => propext (hT j).symm
  exact this ▸ h

theorem BoundsC.previous (data : Array ℝ) (i : ℤ) (i0 : 0 ≤ i) (i1 : i < data.size)
    (h : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j ≠ (HUGE : ℝ)) :
    find_previous_index i data = if i = 0 then (data.size : ℤ) - 1 else i - 1 := by
  have q0 : 0 ≤ (if i = 0 then (data.size : ℤ) - 1 else i - 1) := by split_ifs <;> omega
  have q1 : (if i = 0 then (data.size : ℤ) - 1 else i - 1) < data.size := by split_ifs <;> omega
  unfold find_previous_index
  simp only [id_run, id_pure, bind_pure, Int.ofNat_eq_natCast]
  refine while_inv Rs.loopFuel _ _ (fun p : Int => p = if i = 0 then (data.size : Int) - 1 else i - 1)
    (fun p : Int => p = if i = 0 then (data.size : Int) - 1 else i - 1) (fun _ => 0) rfl
    (by show 0 < 1000000; omega) ?_
  rintro k p rfl
  have c : ¬ (Num.eq (Rs.idx data (if i = 0 then (data.size : Int) - 1 else i - 1)) (HUGE : ℝ) ∧
      (if i = 0 then (data.size : Int) - 1 else i - 1) ≠ i) := fun c => h _ q0 q1 c.1
  exact Or.inl ⟨_, by rw [if_pos c], rfl⟩

theorem BoundsC.range_bind {σ γ : Type} {Q : γ → Prop} {n : ℤ} {s : σ} {f : ℤ → σ → Id (ForInStep σ)}
    {k : σ → Id γ} (P : ℤ → σ → Prop) (hn : 0 ≤ n) (h0 : P 0 s) (hk : ∀ r, P n r → Q (k r))
    (step : ∀ i s, 0 ≤ i → i < n → P i s →
      (∃ s', f i s = .done s' ∧ Q (k s')) ∨ (∃ s', f i s = .yield s' ∧ P (i + 1) s')) :
    Q (forIn (Rs.rangeI 0 n) s f >>= k) :=
  range_inv 0 n hn s f P (fun r => Q (k r)) h0 hk step

/-- A ring that starts on the eastern side, has its places `p .. q-1` on the western side (200 degrees or more
below every eastern value) and ends on the eastern side: the western bound is the smallest eastern value. -/
theorem BoundsC.antimeridian_min_crossing (data : Array ℝ) (p q : ℤ) (p0 : 0 < p) (pq : p < q) (qn : q < data.size)
    (fin : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j < (HUGE : ℝ))
    (diff : ∀ j k : ℤ, 0 ≤ j → j < data.size → 0 ≤ k → k < data.size → Rs.idx data j - Rs.idx data k < (HUGE : ℝ))
    (same : ∀ j k : ℤ, 0 ≤ j → j < data.size → 0 ≤ k → k < data.size →
      ((p ≤ j ∧ j < q) ↔ (p ≤ k ∧ k < q)) → |Rs.idx data j - Rs.idx data k| < 200)
    (jump : ∀ e w : ℤ, 0 ≤ e → e < data.size → (e < p ∨ q ≤ e) → p ≤ w → w < q →
      200 ≤ Rs.idx data e - Rs.idx data w) :
    BoundsC.MinOn data (fun j => 0 ≤ j ∧ j < data.size ∧ (j < p ∨ q ≤ j)) (antimeridian_min data) := by
  have nh : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j ≠ (HUGE : ℝ) := fun j a b => (fin j a b).ne
  have z200 : (200.0 : ℝ) = 200 := by norm_num
  have m200 : (-200.0 : ℝ) = -200 := by norm_num
  unfold antimeridian_min
  simp only [id_run, bind_pure, Int.ofNat_eq_natCast]
  refine BoundsC.range_bind (n := data.size)
    (fun k (s : ℝ × ℝ × ℤ × Bool) =>
      (k ≤ p → s.2.2.1 = 0 ∧ s.2.2.2 = false ∧
        ((k = 0 ∧ s.2.1 = (HUGE : ℝ)) ∨ BoundsC.MinOn data (fun j => 0 ≤ j ∧ j < k) s.2.1)) ∧
      (p < k → k ≤ q → s.2.2.1 = 1 ∧ s.2.2.2 = false ∧ BoundsC.MinOn data (fun j => 0 ≤ j ∧ j < p) s.1) ∧
      (q < k → s.2.2.1 = 2 ∧ s.2.2.2 = true ∧
        BoundsC.MinOn data (fun j => 0 ≤ j ∧ j < k ∧ (j < p ∨ q ≤ j)) s.1))
    (Int.natCast_nonneg _) ?_ ?_ ?_
  · exact ⟨fun _ => ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, fun h => by omega, fun h => by omega⟩
  · rintro ⟨pm, mv, cr, pos⟩ ⟨-, -, h3⟩
    obtain ⟨c, -, m⟩ := h3 qn
    dsimp only at c m
    subst c
    simp only [if_true, id_pure]
    exact m
  · rintro i ⟨pm, mv, cr, pos⟩ i0 i1 ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hp := BoundsC.previous data i i0 i1 nh
    set v : ℤ := if i = 0 then (data.size : ℤ) - 1 else i - 1 with hv
    have v0 : 0 ≤ v := by rw [hv]; split_ifs <;> omega
    have v1 : v < data.size := by rw [hv]; split_ifs <;> omega
    have c0 : ¬ Num.eq (Rs.idx data i) (HUGE : ℝ) := nh i i0 i1
    have dh : ¬ Num.eq (Rs.idx data v - Rs.idx data i) (HUGE : ℝ) := (diff v i v0 v1 i0 i1).ne
    -- no jump: the previous place is on the same side
    have calm : ((p ≤ v ∧ v < q) ↔ (p ≤ i ∧ i < q)) →
        ¬ ((200 : ℝ) ≤ Rs.idx data v - Rs.idx data i) ∧ ¬ (Rs.idx data v - Rs.idx data i ≤ (-200 : ℝ)) := by
      intro s
      have d := abs_lt.mp (same v i v0 v1 i0 i1 s)
      exact ⟨by linarith [d.2], by linarith [d.1]⟩
    refine Or.inr ?_
    by_cases a : i = p
    · have ve : v = p - 1 := by rw [hv, if_neg (by omega), a]
      have up : (200 : ℝ) ≤ Rs.idx data v - Rs.idx data i :=
        jump v i v0 v1 (Or.inl (by omega)) (by omega) (by omega)
      obtain ⟨c, f, m⟩ := h1 (by omega)
      subst c f
      have m' : BoundsC.MinOn data (fun j => 0 ≤ j ∧ j < p) mv := by
        rcases m with ⟨c, _⟩ | m
        · omega
        · exact BoundsC.minOn_congr _ _ _ _ (fun j => by omega) m
      refine ⟨(mv, if Rs.idx data i < mv then Rs.idx data i else mv, 1, false), ?_, fun h => by omega,
        fun _ _ => ⟨rfl, rfl, m'⟩, fun h => by omega⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, z200, m200, up, dh, not_false_eq_true, and_self,
        if_true, Bool.false_eq_true, false_and, if_false, num_lt]
      split_ifs <;> rfl
    by_cases b : i = q
    · have ve : v = q - 1 := by rw [hv, if_neg (by omega), b]
      have dn : Rs.idx data v - Rs.idx data i ≤ (-200 : ℝ) := by
        have := jump i v i0 i1 (Or.inr (by omega)) (by omega) (by omega)
        linarith
      have nup : ¬ ((200 : ℝ) ≤ Rs.idx data v - Rs.idx data i) := by linarith
      obtain ⟨c, f, m⟩ := h2 (by omega) (by omega)
      subst c f
      have c10 : ¬ (1 : ℤ) = 0 := by decide
      have m' := BoundsC.minOn_add data _ (fun j => 0 ≤ j ∧ j < i + 1 ∧ (j < p ∨ q ≤ j)) i pm
        (fun j => by omega) m
      refine ⟨(if Rs.idx data i < pm then Rs.idx data i else pm,
          if Rs.idx data i < mv then Rs.idx data i else mv, 2, true), ?_, fun h => by omega,
        fun _ h => by omega, fun _ => ⟨rfl, rfl, m'⟩⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, z200, m200, nup, dn, dh, not_false_eq_true, and_self,
        if_true, false_and, if_false, num_lt, if_neg c10, true_and]
      split_ifs <;> rfl
    have side : (p ≤ v ∧ v < q) ↔ (p ≤ i ∧ i < q) := by
      rw [hv]; split_ifs <;> omega
    obtain ⟨nup, ndn⟩ := calm side
    rcases lt_trichotomy i p with ip | ip | ip
    · obtain ⟨c, f, m⟩ := h1 (by omega)
      subst c f
      have m' : BoundsC.MinOn data (fun j => 0 ≤ j ∧ j < i + 1) (if Rs.idx data i < mv then Rs.idx data i else mv) := by
        rcases m with ⟨c, e⟩ | m
        · rw [e, if_pos (fin i i0 i1)]
          exact BoundsC.minOn_single _ _ _ (fun j => by omega)
        · exact BoundsC.minOn_add data _ _ i mv (fun j => by omega) m
      refine ⟨(pm, if Rs.idx data i < mv then Rs.idx data i else mv, 0, false), ?_,
        fun _ => ⟨rfl, rfl, Or.inr m'⟩, fun h => by omega, fun h => by omega⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, z200, m200, nup, ndn, false_and, if_false,
        Bool.false_eq_true, num_lt]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all
    · exact absurd ip a
    rcases lt_trichotomy i q with iq | iq | iq
    · obtain ⟨c, f, m⟩ := h2 ip (by omega)
      subst c f
      refine ⟨(pm, if Rs.idx data i < mv then Rs.idx data i else mv, 1, false), ?_, fun h => by omega,
        fun _ _ => ⟨rfl, rfl, m⟩, fun h => by omega⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, z200, m200, nup, ndn, false_and, if_false,
        Bool.false_eq_true, num_lt]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all
    · exact absurd iq b
    · obtain ⟨c, f, m⟩ := h3 iq
      subst c f
      have m' := BoundsC.minOn_add data _ (fun j => 0 ≤ j ∧ j < i + 1 ∧ (j < p ∨ q ≤ j)) i pm
        (fun j => by omega) m
      refine ⟨(if Rs.idx data i < pm then Rs.idx data i else pm,
          if Rs.idx data i < mv then Rs.idx data i else mv, 2, true), ?_, fun h => by omega,
        fun _ h => by omega, fun _ => ⟨rfl, rfl, m'⟩⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, z200, m200, nup, ndn, false_and, if_false,
        true_and, num_lt]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all

/-- `v` is the largest value of the ring over the places `S`. -/
def BoundsC.MaxOn (data : Array ℝ) (S : ℤ → Prop) (v : ℝ) : Prop :=
  (∃ j : ℤ, S j ∧ v = Rs.idx data j) ∧ ∀ j : ℤ, S j → Rs.idx data j ≤ v

/-- For the same ring the eastern bound is the largest western value. -/
theorem BoundsC.antimeridian_max_crossing (data : Array ℝ) (p q : ℤ) (p0 : 0 < p) (pq : p < q) (qn : q < data.size)
    (fin : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j < (HUGE : ℝ))
    (diff : ∀ j k : ℤ, 0 ≤ j → j < data.size → 0 ≤ k → k < data.size → Rs.idx data j - Rs.idx data k < (HUGE : ℝ))
    (same : ∀ j k : ℤ, 0 ≤ j → j < data.size → 0 ≤ k → k < data.size →
      ((p ≤ j ∧ j < q) ↔ (p ≤ k ∧ k < q)) → |Rs.idx data j - Rs.idx data k| < 200)
    (jump : ∀ e w : ℤ, 0 ≤ e → e < data.size → (e < p ∨ q ≤ e) → p ≤ w → w < q →
      200 ≤ Rs.idx data e - Rs.idx data w) :
    BoundsC.MaxOn data (fun j => p ≤ j ∧ j < q) (antimeridian_max data) := by
  have nh : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j ≠ (HUGE : ℝ) := fun j a b => (fin j a b).ne
  have z200 : (200.0 : ℝ) = 200 := by norm_num
  have m200 : (-200.0 : ℝ) = -200 := by norm_num
  unfold antimeridian_max
  simp only [id_run, bind_pure, Int.ofNat_eq_natCast]
  refine BoundsC.range_bind (n := data.size)
    (fun k (s : ℝ × ℝ × Bool × ℤ) =>
      (k ≤ p → s.2.2.2 = 0 ∧ s.2.2.1 = false) ∧
      (p < k → k ≤ q → s.2.2.2 = 1 ∧ s.2.2.1 = true ∧ BoundsC.MaxOn data (fun j => p ≤ j ∧ j < k) s.1) ∧
      (q < k → s.2.2.2 = 2 ∧ s.2.2.1 = false ∧ BoundsC.MaxOn data (fun j => p ≤ j ∧ j < q) s.1))
    (Int.natCast_nonneg _) ?_ ?_ ?_
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
  · rintro ⟨nm, mv, neg, cr⟩ ⟨-, -, h3⟩
    obtain ⟨c, -, m⟩ := h3 qn
    dsimp only at c m
    subst c
    simp only [if_true, id_pure]
    exact m
  · rintro i ⟨nm, mv, neg, cr⟩ i0 i1 ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hp := BoundsC.previous data i i0 i1 nh
    set v : ℤ := if i = 0 then (data.size : ℤ) - 1 else i - 1 with hv
    have v0 : 0 ≤ v := by rw [hv]; split_ifs <;> omega
    have v1 : v < data.size := by rw [hv]; split_ifs <;> omega
    have c0 : ¬ Num.eq (Rs.idx data i) (HUGE : ℝ) := nh i i0 i1
    have dh : ¬ Num.eq (Rs.idx data v - Rs.idx data i) (HUGE : ℝ) := (diff v i v0 v1 i0 i1).ne
    have calm : ((p ≤ v ∧ v < q) ↔ (p ≤ i ∧ i < q)) →
        ¬ ((200 : ℝ) ≤ Rs.idx data v - Rs.idx data i) ∧ ¬ (Rs.idx data v - Rs.idx data i ≤ (-200 : ℝ)) := by
      intro s
      have d := abs_lt.mp (same v i v0 v1 i0 i1 s)
      exact ⟨by linarith [d.2], by linarith [d.1]⟩
    refine Or.inr ?_
    by_cases a : i = p
    · have ve : v = p - 1 := by rw [hv, if_neg (by omega), a]
      have up : (200 : ℝ) ≤ Rs.idx data v - Rs.idx data i :=
        jump v i v0 v1 (Or.inl (by omega)) (by omega) (by omega)
      obtain ⟨c, f⟩ := h1 (by omega)
      subst c f
      have m' : BoundsC.MaxOn data (fun j => p ≤ j ∧ j < i + 1) (Rs.idx data i) :=
        ⟨⟨i, by omega, rfl⟩, fun j h => by rw [show j = i by omega]⟩
      refine ⟨(Rs.idx data i, if (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)
          then Rs.idx data i else mv, true, 1), ?_, fun h => by omega,
        fun _ _ => ⟨rfl, rfl, m'⟩, fun h => by omega⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, up, dh, not_false_eq_true, and_self,
        if_true, num_lt, lt_irrefl, false_or, true_and, and_true, c0]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all
    by_cases b : i = q
    · have ve : v = q - 1 := by rw [hv, if_neg (by omega), b]
      have dn : Rs.idx data v - Rs.idx data i ≤ (-200 : ℝ) := by
        have := jump i v i0 i1 (Or.inr (by omega)) (by omega) (by omega)
        linarith
      have nup : ¬ ((200 : ℝ) ≤ Rs.idx data v - Rs.idx data i) := by linarith
      obtain ⟨c, f, m⟩ := h2 (by omega) (by omega)
      subst c f
      have c10 : ¬ (1 : ℤ) = 0 := by decide
      have m' : BoundsC.MaxOn data (fun j => p ≤ j ∧ j < q) nm := by
        have : (fun j : ℤ => p ≤ j ∧ j < i) = (fun j => p ≤ j ∧ j < q) := by rw [b]
        exact this ▸ m
      refine ⟨(nm, if (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)
          then Rs.idx data i else mv, false, 2), ?_, fun h => by omega,
        fun _ h => by omega, fun _ => ⟨rfl, rfl, m'⟩⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, nup, dn, dh, not_false_eq_true,
        and_self, if_true, false_and, if_false, num_lt, if_neg c10, true_and, Bool.false_eq_true]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all
    have side : (p ≤ v ∧ v < q) ↔ (p ≤ i ∧ i < q) := by
      rw [hv]; split_ifs <;> omega
    obtain ⟨nup, ndn⟩ := calm side
    have quiet : ∀ (nm' : ℝ) (cr' : ℤ), ∃ mv' : ℝ, mv' = (if (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧
        ¬ Num.eq (Rs.idx data i) (HUGE : ℝ) then Rs.idx data i else mv) := fun _ _ => ⟨_, rfl⟩
    rcases lt_trichotomy i p with ip | ip | ip
    · obtain ⟨c, f⟩ := h1 (by omega)
      subst c f
      refine ⟨(nm, if (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)
          then Rs.idx data i else mv, false, 0), ?_, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, nup, ndn, false_and, if_false,
        Bool.false_eq_true, num_lt]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all
    · exact absurd ip a
    rcases lt_trichotomy i q with iq | iq | iq
    · obtain ⟨c, f, m⟩ := h2 ip (by omega)
      subst c f
      obtain ⟨⟨k, k0, ke⟩, le⟩ := m
      have nmh : ¬ Num.eq nm (HUGE : ℝ) := by
        show nm ≠ HUGE
        rw [ke]; exact nh k (by omega) (by omega)
      by_cases g : nm < Rs.idx data i
      · have m' : BoundsC.MaxOn data (fun j => p ≤ j ∧ j < i + 1) (Rs.idx data i) := by
          refine ⟨⟨i, by omega, rfl⟩, fun j h => ?_⟩
          by_cases e : j = i
          · rw [e]
          · exact (le j (by omega)).trans g.le
        have cnd : (nm < Rs.idx data i ∨ Num.eq nm (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ) :=
          ⟨Or.inl g, c0⟩
        refine ⟨(Rs.idx data i, if (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)
            then Rs.idx data i else mv, true, 1), ?_, fun h => by omega,
          fun _ _ => ⟨rfl, rfl, m'⟩, fun h => by omega⟩
        simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, nup, ndn, false_and, if_false,
          num_lt, true_and, and_assoc, cnd]
        try simp only [not_false_eq_true, if_true, and_true]
        split_ifs <;> first | rfl | (exfalso; omega) | simp_all
      · have m' : BoundsC.MaxOn data (fun j => p ≤ j ∧ j < i + 1) nm := by
          refine ⟨⟨k, by omega, ke⟩, fun j h => ?_⟩
          by_cases e : j = i
          · rw [e]; exact not_lt.mp g
          · exact le j (by omega)
        have cnd : ¬ ((nm < Rs.idx data i ∨ Num.eq nm (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)) :=
          fun c => c.1.elim g nmh
        refine ⟨(nm, if (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)
            then Rs.idx data i else mv, true, 1), ?_, fun h => by omega,
          fun _ _ => ⟨rfl, rfl, m'⟩, fun h => by omega⟩
        simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, nup, ndn, false_and, if_false,
          num_lt, true_and, and_assoc]
        try simp only [g, nmh, or_self, false_and, if_false, not_false_eq_true, if_true, and_true]
        split_ifs <;> first | rfl | (exfalso; omega) | simp_all
    · exact absurd iq b
    · obtain ⟨c, f, m⟩ := h3 iq
      subst c f
      refine ⟨(nm, if (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)
          then Rs.idx data i else mv, false, 2), ?_, fun h => by omega,
        fun _ h => by omega, fun _ => ⟨rfl, rfl, m⟩⟩
      simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, nup, ndn, false_and, if_false,
        Bool.false_eq_true, num_lt]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all

end ProjModel.Gen.proj.bounds
