import ProjProofs.Core.T3Math

namespace ProjModel

open Gen.outside

section
variable {α : Type} [Num α] (i n : Nat)

/-! ## Functions that look at every lane before they choose a formula -/

omit [Num α] in
theorem t3_cut_ite_id {β : Prop} [Decidable β] (p q : Packet α) :
    t3Cut i n (@ite (Id (Packet α)) β _ p q) = if β then t3Cut i n p else t3Cut i n q := by split <;> rfl

/-- Are all lanes below `limit` in absolute value? The test by which `atan`, `asinh` and `atanh` choose their formula. -/
def t3AllBelow (limit : α) (p : Packet α) : Bool :=
  PacketMask.all (α := α) (p.abs.lt (p.splat_like limit))

/-- Lanes `i..i+n` of `atan p` are fixed by the same lanes of `p` and by the answer of the test of the whole packet. -/
theorem t3_cut_atan_of (j : Nat) (p q : Packet α) (h : t3Cut i n p = t3Cut j n q)
    (hb : t3AllBelow Gen.simd.math.ATAN_SMALL p = t3AllBelow Gen.simd.math.ATAN_SMALL q) :
    t3Cut i n p.atan = t3Cut j n q.atan := by
  unfold t3AllBelow at hb
  unfold Packet.atan
  simp only [Id.run, bind, pure]
  rw [hb]
  t3_cuts [t3_cut_atan_rational, h, t3_cut_ite_id]

/-- Lanes `i..i+n` of `asinh p` are fixed by the same lanes of `p` and by the answer of the test of the whole packet. -/
theorem t3_cut_asinh_of (j : Nat) (p q : Packet α) (h : t3Cut i n p = t3Cut j n q)
    (hb : t3AllBelow Gen.simd.math.SERIES_LIMIT p = t3AllBelow Gen.simd.math.SERIES_LIMIT q) :
    t3Cut i n p.asinh = t3Cut j n q.asinh := by
  unfold t3AllBelow at hb
  unfold Packet.asinh
  simp only [Id.run, bind, pure]
  rw [hb]
  t3_cuts [t3_cut_horner, t3_cut_log1p_from, t3_cut_log, t3_cut_add_one, h, t3_cut_ite_id]

/-- Lanes `i..i+n` of `atanh p` are fixed by the same lanes of `p` and by the answer of the test of the whole packet. -/
theorem t3_cut_atanh_of (j : Nat) (p q : Packet α) (h : t3Cut i n p = t3Cut j n q)
    (hb : t3AllBelow Gen.simd.math.SERIES_LIMIT p = t3AllBelow Gen.simd.math.SERIES_LIMIT q) :
    t3Cut i n p.atanh = t3Cut j n q.atanh := by
  unfold t3AllBelow at hb
  unfold Packet.atanh
  simp only [Id.run, bind, pure]
  rw [hb]
  t3_cuts [t3_cut_horner, t3_cut_log1p_from, t3_cut_log, h, t3_cut_ite_id]

omit [Num α] in
theorem t3_cut_cut (p : Packet α) : t3Cut 0 n (t3Cut i n p) = t3Cut i n p := by
  unfold t3Cut; congr 1
  rw [Array.extract_extract]; congr 1 <;> omega

omit [Num α] in
theorem t3_cut_full (p : Packet α) (h : p.lanes.size ≤ n) : t3Cut 0 n p = p := by
  unfold t3Cut
  have : p.lanes.extract 0 (0 + n) = p.lanes := by
    apply Array.ext
    · simp; omega
    · intro k h1 h2; simp
  rw [this]

theorem t3_size_atan (p : Packet α) : p.atan.lanes.size = p.lanes.size := by
  unfold Packet.atan
  simp only [Id.run, bind, pure]
  split
  · exact t3_size_atan_rational p
  · t3_sizes [t3_size_atan_rational]
theorem t3_size_asinh (p : Packet α) : p.asinh.lanes.size = p.lanes.size := by
  unfold Packet.asinh
  simp only [Id.run, bind, pure]
  split
  · rw [t3_size_fma, t3_size_horner _ _ _ _ (by t3_sizes []) (by t3_sizes [])]
    t3_sizes []
  · t3_sizes [t3_size_log1p_from, t3_size_log, t3_size_add_one]
theorem t3_size_atanh (p : Packet α) : p.atanh.lanes.size = p.lanes.size := by
  unfold Packet.atanh
  simp only [Id.run, bind, pure]
  split
  · rw [t3_size_fma, t3_size_horner _ _ _ _ (by t3_sizes []) (by t3_sizes [])]
    t3_sizes []
  · t3_sizes [t3_size_log1p_from, t3_size_log, t3_size_add_one]

/-- `atan` on a window alone gives the lanes of the window, when the test of the window has the answer of the whole. -/
theorem t3_cut_atan (p : Packet α)
    (hb : t3AllBelow Gen.simd.math.ATAN_SMALL (t3Cut i n p) = t3AllBelow Gen.simd.math.ATAN_SMALL p) :
    t3Cut i n p.atan = (t3Cut i n p).atan := by
  rw [t3_cut_atan_of i n 0 p (t3Cut i n p) (t3_cut_cut i n p).symm hb.symm]
  exact t3_cut_full n _ (by rw [t3_size_atan, t3_size_cut]; omega)
theorem t3_cut_asinh (p : Packet α)
    (hb : t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Cut i n p) = t3AllBelow Gen.simd.math.SERIES_LIMIT p) :
    t3Cut i n p.asinh = (t3Cut i n p).asinh := by
  rw [t3_cut_asinh_of i n 0 p (t3Cut i n p) (t3_cut_cut i n p).symm hb.symm]
  exact t3_cut_full n _ (by rw [t3_size_asinh, t3_size_cut]; omega)
theorem t3_cut_atanh (p : Packet α)
    (hb : t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Cut i n p) = t3AllBelow Gen.simd.math.SERIES_LIMIT p) :
    t3Cut i n p.atanh = (t3Cut i n p).atanh := by
  rw [t3_cut_atanh_of i n 0 p (t3Cut i n p) (t3_cut_cut i n p).symm hb.symm]
  exact t3_cut_full n _ (by rw [t3_size_atanh, t3_size_cut]; omega)

theorem t3_all_get (m : PacketMask) (h : PacketMask.all (α := α) m = true) (k : Nat) (hk : k < m.lanes.size) :
    m.lanes[k] = true := by
  unfold PacketMask.all at h; rw [Array.all_eq_true] at h; exact h k hk
theorem t3_any_get (m : PacketMask) (h : ¬ PacketMask.any (α := α) m = true) (k : Nat) (hk : k < m.lanes.size) :
    m.lanes[k] = false := by
  unfold PacketMask.any at h; rw [Array.any_eq_true] at h
  by_contra hc; exact h ⟨k, hk, by simpa using hc⟩

theorem t3_select_all (m : PacketMask) (p q : Packet α) (h : PacketMask.all (α := α) m = true)
    (h1 : m.lanes.size = p.lanes.size) (h2 : q.lanes.size = p.lanes.size) : Packet.select m p q = p := by
  unfold Packet.select
  dsimp only
  cases p with | mk l =>
  congr 1
  apply Array.ext
  · simp at h1 h2 ⊢; omega
  · intro k a b
    simp [Array.getElem_zip, t3_all_get (α := α) m h k (by simp at h1; omega)]
theorem t3_select_none (m : PacketMask) (p q : Packet α) (h : ¬ PacketMask.any (α := α) m = true)
    (h1 : m.lanes.size = q.lanes.size) (h2 : p.lanes.size = q.lanes.size) : Packet.select m p q = q := by
  unfold Packet.select
  dsimp only
  cases q with | mk l =>
  congr 1
  apply Array.ext
  · simp at h1 h2 ⊢; omega
  · intro k a b
    simp [Array.getElem_zip, t3_any_get (α := α) m h k (by simp at h1; omega)]

/-- `sinh` picks the series or the exponential formula lane by lane, whatever branch the whole packet takes. -/
theorem t3_sinh_eq (p : Packet α) : p.sinh =
    let a := Packet.select (p.abs.lt (p.splat_like 700.0)) p.abs (p.splat_like 1.0)
    Gen.simd.math.patch p ((Packet.select (a.lt (p.splat_like 0.5)) (Gen.simd.math.sinh_series a)
      (Gen.simd.math.sinh_exponential a)).copysign p) (PacketMask.not (α := α) (p.abs.lt (p.splat_like 700.0)))
      (fun x => Num.sinh x) := by
  unfold Packet.sinh
  dsimp only
  split
  · rename_i h
    rw [t3_select_all _ _ _ h]
    · t3_sizes [t3_size_sinh_series]
    · t3_sizes [t3_size_sinh_series, t3_size_sinh_exponential]
  · split
    · rename_i h
      rw [t3_select_none _ _ _ h]
      · t3_sizes [t3_size_sinh_exponential]
      · t3_sizes [t3_size_sinh_series, t3_size_sinh_exponential]
    · rfl

theorem t3_cut_sinh (p : Packet α) : t3Cut i n p.sinh = (t3Cut i n p).sinh := by
  rw [t3_sinh_eq, t3_sinh_eq]
  t3_cuts [t3_cut_sinh_series, t3_cut_sinh_exponential]
theorem t3_size_sinh (p : Packet α) : p.sinh.lanes.size = p.lanes.size := by
  rw [t3_sinh_eq]
  t3_sizes [t3_size_sinh_series, t3_size_sinh_exponential]

end
end ProjModel
