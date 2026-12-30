import ProjProofs.Projections.T3TmercFwd
import ProjProofs.Projections.T3Merc

/-! # The packets whose lanes do not all make the same choice in `asinh` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel

open Gen.outside

section
variable {α : Type} [Num α] {w : Nat}

/-- The packet of two lanes made of the lanes `i` and `j` of a packet. -/
def u8Pair (i j : Nat) (p : Packet α) : Packet α := ⟨(t3Cut i 1 p).lanes ++ (t3Cut j 1 p).lanes⟩

omit [Num α] in
private theorem u8_pair_size (i j : Nat) (p : Packet α) (hi : i < p.lanes.size) (hj : j < p.lanes.size) : (u8Pair i j p).lanes.size = 2 := by
  unfold u8Pair
  rw [t3_cut_one i p hi, t3_cut_one j p hj]; rfl

omit [Num α] in
private theorem u8_pair_cut (i j : Nat) (p : Packet α) (hi : i < p.lanes.size) (hj : j < p.lanes.size) :
    t3Cut 0 1 (u8Pair i j p) = t3Cut i 1 p ∧ t3Cut 1 1 (u8Pair i j p) = t3Cut j 1 p := by
  unfold u8Pair
  rw [t3_cut_one i p hi, t3_cut_one j p hj]
  exact ⟨rfl, rfl⟩

/-- Every lane is below the limit exactly when each one alone is. -/
private theorem u8_all_below (limit : α) (p : Packet α) (hp : p.lanes.size = w) :
    t3AllBelow limit p = true ↔ ∀ i < w, t3AllBelow limit (t3Cut i 1 p) = true := by
  have e : ∀ i, t3CutM i 1 (p.abs.lt (p.splat_like limit)) = (t3Cut i 1 p).abs.lt ((t3Cut i 1 p).splat_like limit) := by
    intro i; t3_cuts []
  unfold t3AllBelow
  rw [t3_all_lanes (w := w) _ (by t3_sizes [hp])]
  simp only [e]

private theorem u8_guard (m : PacketMask) (r : Packet α × Packet α) :
    (if ¬ (PacketMask.all (α := α) m = true) then none else some r) = none ↔ ¬ (PacketMask.all (α := α) m = true) := by
  split
  · next h => exact iff_of_true rfl h
  · next h => exact iff_of_false (by simp) h

/-- A lane of the forward `tmerc`, in packets of any widths: when two packets hold the same point in one lane and their `asinh` makes the same
choice, both give the same result for this point. So a result depends on its own point, and on one answer about its neighbours. -/
private theorem u8_tmerc_lane (t : Gen.tmerc.Tmerc α) {w' : Nat} (x y x' y' u v u' v' : Packet α) (i j : Nat) (hi : i < w) (hj : j < w')
    (hx : t3Cut i 1 x = t3Cut j 1 x') (hy : t3Cut i 1 y = t3Cut j 1 y')
    (hb : t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t w x y) = t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t w' x' y'))
    (h : Gen.tmerc.batch.vector.forward_rad t ⟨(w : Int)⟩ x y = some (u, v))
    (h' : Gen.tmerc.batch.vector.forward_rad t ⟨(w' : Int)⟩ x' y' = some (u', v')) :
    t3Cut i 1 u = t3Cut j 1 u' ∧ t3Cut i 1 v = t3Cut j 1 v' := by
  have hi : i + 1 ≤ w := hi
  have hj : j + 1 ≤ w' := hj
  have tan : t3Cut i 1 (t3TmercTan t w x y) = t3Cut j 1 (t3TmercTan t w' x' y') := by
    unfold t3TmercTan
    dsimp only
    t3_kcuts [hi, t3_cut_gatg _ _ hi]
    t3_kcuts [hj, t3_cut_gatg _ _ hj, hx, hy]
  have ha := t3_cut_asinh_of i 1 j _ _ tan hb
  unfold t3TmercTan at ha
  unfold Gen.tmerc.batch.vector.forward_rad at h h'
  simp only [Id.run, bind, pure] at h h'
  split at h
  · cases h
  split at h'
  · cases h'
  have h := Option.some.inj h
  have h' := Option.some.inj h'
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  have e3 := congrArg Prod.fst h'
  have e4 := congrArg Prod.snd h'
  dsimp only at e1 e2 e3 e4
  rw [← e1, ← e2, ← e3, ← e4]
  constructor <;>
  · t3_kcuts [hi, ha, t3_cut_gatg _ _ hi, t3_cut_clenshaw1 _ _ hi, t3_cut_clenshaw2 _ _ hi]
    t3_kcuts [hj, hx, hy, t3_cut_gatg _ _ hj, t3_cut_clenshaw1 _ _ hj, t3_cut_clenshaw2 _ _ hj]

/-- A packet of the forward `tmerc` is refused exactly when one of its points alone is. -/
private theorem u8_tmerc_refuses (t : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    Gen.tmerc.batch.vector.forward_rad t ⟨(w : Int)⟩ x y = none ↔
      ∃ i < w, Gen.tmerc.batch.vector.forward_rad t ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y) = none := by
  unfold Gen.tmerc.batch.vector.forward_rad
  simp only [Id.run, bind, pure]
  rw [u8_guard, t3_all_lanes (w := w) _ (by t3_ksizes [hx, hy])]
  push Not
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hi : i + 1 ≤ w := hi
  rw [← not_iff_not, not_not]
  rw [u8_guard, not_not]
  t3_kcuts [hi,]

private theorem u8_tmerc_size (t : Gen.tmerc.Tmerc α) (x y u v : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w)
    (h : Gen.tmerc.batch.vector.forward_rad t ⟨(w : Int)⟩ x y = some (u, v)) : u.lanes.size = w ∧ v.lanes.size = w := by
  unfold Gen.tmerc.batch.vector.forward_rad at h
  simp only [Id.run, bind, pure] at h
  split at h
  · cases h
  have h := Option.some.inj h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  dsimp only at e1 e2
  rw [← e1, ← e2]
  constructor <;> t3_deep [hx, hy]

/-- Is the number whose `asinh` the forward `tmerc` takes below 0.15 for lane `i` alone? -/
def u8TmercSmall (t : Gen.tmerc.Tmerc α) (i : Nat) (x y : Packet α) : Bool :=
  t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t 1 (t3Cut i 1 x) (t3Cut i 1 y))

private theorem u8_tmerc_tan_size (t : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    (t3TmercTan t w x y).lanes.size = w := by
  unfold t3TmercTan
  dsimp only
  t3_deep [hx, hy]

private theorem u8_tmerc_small (t : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t w x y) = true ↔ ∀ i < w, u8TmercSmall t i x y = true := by
  rw [u8_all_below _ _ (u8_tmerc_tan_size t x y hx hy)]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hi : i + 1 ≤ w := hi
  have : t3Cut i 1 (t3TmercTan t w x y) = t3TmercTan t 1 (t3Cut i 1 x) (t3Cut i 1 y) := by
    unfold t3TmercTan
    dsimp only
    t3_kcuts [hi, t3_cut_gatg _ _ hi]
  rw [this]; rfl

/-- What a kernel gives for a packet of `w` lanes, whatever the choices of its lanes. `small i` is the choice of the lane `i` alone, `one i` what the
kernel gives for this lane alone, `two i j` what it gives for the packet of the two lanes `i` and `j`. The packet is refused exactly when a lane alone
is. Else the results have `w` lanes; when all the lanes make one choice, or when the lane `i` does not serve the series itself, its result is the one
it has alone; and when a lane `j` does not serve the series, the lane `i` has the result it has beside `j` alone. -/
def u8AnyPacket (w : Nat) (small : Nat → Bool) (o : Option (Packet α × Packet α)) (one : Nat → Option (Packet α × Packet α))
    (two : Nat → Nat → Option (Packet α × Packet α)) : Prop :=
  (o = none ↔ ∃ i < w, one i = none) ∧ ∀ u v, o = some (u, v) → u.lanes.size = w ∧ v.lanes.size = w ∧ ∀ i < w,
    ((∀ j < w, small j = true) ∨ small i = false → one i = some (t3Cut i 1 u, t3Cut i 1 v)) ∧
    ∀ j < w, small j = false → ∃ u' v', two i j = some (u', v') ∧ t3Cut 0 1 u' = t3Cut i 1 u ∧ t3Cut 0 1 v' = t3Cut i 1 v

/-- `u8AnyPacket` from what its two packets share: the lanes, and the answer about all of them. -/
private theorem u8_any_packet (F : Nat → Packet α → Packet α → Option (Packet α × Packet α)) (all : Nat → Packet α → Packet α → Bool)
    (small : Packet α → Packet α → Bool)
    (refuses : ∀ (w : Nat) (x y : Packet α), x.lanes.size = w → y.lanes.size = w →
      (F w x y = none ↔ ∃ i < w, F 1 (t3Cut i 1 x) (t3Cut i 1 y) = none))
    (sizes : ∀ (w : Nat) (x y u v : Packet α), x.lanes.size = w → y.lanes.size = w → F w x y = some (u, v) → u.lanes.size = w ∧ v.lanes.size = w)
    (alls : ∀ (w : Nat) (x y : Packet α), x.lanes.size = w → y.lanes.size = w →
      (all w x y = true ↔ ∀ i < w, small (t3Cut i 1 x) (t3Cut i 1 y) = true))
    (lane : ∀ (w w' : Nat) (x y x' y' u v u' v' : Packet α) (i j : Nat), i < w → j < w' → t3Cut i 1 x = t3Cut j 1 x' → t3Cut i 1 y = t3Cut j 1 y' →
      all w x y = all w' x' y' → F w x y = some (u, v) → F w' x' y' = some (u', v') → t3Cut i 1 u = t3Cut j 1 u' ∧ t3Cut i 1 v = t3Cut j 1 v')
    (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    u8AnyPacket w (fun i => small (t3Cut i 1 x) (t3Cut i 1 y)) (F w x y) (fun i => F 1 (t3Cut i 1 x) (t3Cut i 1 y))
      (fun i j => F 2 (u8Pair i j x) (u8Pair i j y)) := by
  refine ⟨refuses w x y hx hy, fun u v h => ⟨(sizes w x y u v hx hy h).1, (sizes w x y u v hx hy h).2, fun i hi => ?_⟩⟩
  have some_one : ∀ k < w, ∃ r, F 1 (t3Cut k 1 x) (t3Cut k 1 y) = some r := by
    intro k hk
    cases e : F 1 (t3Cut k 1 x) (t3Cut k 1 y) with
    | some r => exact ⟨r, rfl⟩
    | none =>
      have := (refuses w x y hx hy).2 ⟨k, hk, e⟩
      rw [h] at this; cases this
  have cs : ∀ (p : Packet α) (k : Nat), k < p.lanes.size → (t3Cut k 1 p).lanes.size = 1 := by
    intro p k hk; rw [t3_cut_one k p hk]; rfl
  constructor
  · intro c
    obtain ⟨⟨u1, v1⟩, h1⟩ := some_one i hi
    have sx := cs x i (by omega)
    have sy := cs y i (by omega)
    obtain ⟨s1, s2⟩ := sizes 1 _ _ u1 v1 sx sy h1
    have same : all w x y = all 1 (t3Cut i 1 x) (t3Cut i 1 y) := by
      have a1 := alls w x y hx hy
      have a2 := alls 1 _ _ sx sy
      rw [Bool.eq_iff_iff, a1, a2]
      constructor
      · intro k l hl
        obtain rfl : l = 0 := by omega
        rw [t3_cut_cut, t3_cut_cut]
        exact k i hi
      · intro k
        have k := k 0 (by omega)
        rw [t3_cut_cut, t3_cut_cut] at k
        rcases c with c | c
        · exact c
        · dsimp only at c; rw [k] at c; cases c
    obtain ⟨g1, g2⟩ := lane w 1 x y _ _ u v u1 v1 i 0 hi (by omega) (t3_cut_cut i 1 x).symm (t3_cut_cut i 1 y).symm same h h1
    dsimp only
    rw [h1, g1, g2, t3_cut_full 1 u1 (by omega), t3_cut_full 1 v1 (by omega)]
  · intro j hj c
    have px := u8_pair_cut i j x (by omega) (by omega)
    have py := u8_pair_cut i j y (by omega) (by omega)
    have sx := u8_pair_size i j x (by omega) (by omega)
    have sy := u8_pair_size i j y (by omega) (by omega)
    cases h2 : F 2 (u8Pair i j x) (u8Pair i j y) with
    | none =>
      obtain ⟨k, hk, e⟩ := (refuses 2 _ _ sx sy).1 h2
      exfalso
      have : ∀ l < w, F 1 (t3Cut l 1 x) (t3Cut l 1 y) ≠ none := by
        intro l hl; obtain ⟨r, e⟩ := some_one l hl; rw [e]; exact fun k => by cases k
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [px.1, py.1] at e; exact this i hi e
      · rw [px.2, py.2] at e; exact this j hj e
    | some r =>
      obtain ⟨u2, v2⟩ := r
      have same : all w x y = all 2 (u8Pair i j x) (u8Pair i j y) := by
        have a1 : ¬ all w x y = true := fun k => by
          have := (alls w x y hx hy).1 k j hj
          dsimp only at c; rw [this] at c; cases c
        have a2 : ¬ all 2 (u8Pair i j x) (u8Pair i j y) = true := fun k => by
          have := (alls 2 _ _ sx sy).1 k 1 (by omega)
          rw [px.2, py.2] at this
          dsimp only at c; rw [this] at c; cases c
        rw [Bool.eq_false_iff.2 a1, Bool.eq_false_iff.2 a2]
      obtain ⟨g1, g2⟩ := lane w 2 x y _ _ u v u2 v2 i 0 hi (by omega) px.1.symm py.1.symm same h h2
      exact ⟨u2, v2, h2, g1.symm, g2.symm⟩

/-- The forward `tmerc` on any packet, mixed or not, for any numbers: no hypothesis on the points. -/
theorem u8_tmerc_forward_rad (t : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    u8AnyPacket w (fun i => u8TmercSmall t i x y) (Gen.tmerc.batch.vector.forward_rad t ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.vector.forward_rad t ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y))
      (fun i j => Gen.tmerc.batch.vector.forward_rad t ⟨((2 : Nat) : Int)⟩ (u8Pair i j x) (u8Pair i j y)) :=
  u8_any_packet (fun w x y => Gen.tmerc.batch.vector.forward_rad t ⟨(w : Int)⟩ x y)
    (fun w x y => t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t w x y))
    (fun x y => t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t 1 x y))
    (fun _ x y hx hy => u8_tmerc_refuses t x y hx hy) (fun _ x y u v hx hy h => u8_tmerc_size t x y u v hx hy h)
    (fun _ x y hx hy => u8_tmerc_small t x y hx hy)
    (fun _ _ x y x' y' u v u' v' i j hi hj h1 h2 h3 h4 h5 => u8_tmerc_lane t x y x' y' u v u' v' i j hi hj h1 h2 h3 h4 h5) x y hx hy

private theorem u8_pair_mul (i j : Nat) (p : Packet α) (hi : i < w) (hj : j < w) (hp : p.lanes.size = w) (v : α) :
    u8Pair i j (p.mul (Packet.splat ⟨(w : Int)⟩ v)) = (u8Pair i j p).mul (Packet.splat ⟨((2 : Nat) : Int)⟩ v) := by
  unfold u8Pair
  rw [t3_cut_mul, t3_cut_mul, t3_cut_splat i 1 hi, t3_cut_splat j 1 hj, t3_cut_one i p (by omega), t3_cut_one j p (by omega)]
  simp [Packet.mul, Packet.with', Packet.splat, Array.replicate_succ]

/-- The forward `tmerc` in degrees, and the two kernels a batch is run with, in degrees and in radians: on any packet, mixed or not. -/
theorem u8_tmerc_lanes (t : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    let r := fun (w : Nat) (p : Packet α) => p.mul (Packet.splat ⟨(w : Int)⟩ (Gen.simd.kernels.DEG_TO_RAD (α := α)))
    u8AnyPacket w (fun i => u8TmercSmall t i (r w x) (r w y)) (Gen.tmerc.batch.vector.forward t ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.vector.forward t ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y))
      (fun i j => Gen.tmerc.batch.vector.forward t ⟨((2 : Nat) : Int)⟩ (u8Pair i j x) (u8Pair i j y)) ∧
    (Gen.tmerc.batch.Forward.mk t).lanes ⟨(w : Int)⟩ x y = Gen.tmerc.batch.vector.forward t ⟨(w : Int)⟩ x y ∧
    (Gen.tmerc.batch.ForwardRad.mk t).lanes ⟨(w : Int)⟩ x y = Gen.tmerc.batch.vector.forward_rad t ⟨(w : Int)⟩ x y := by
  intro r
  refine ⟨?_, rfl, rfl⟩
  have sr : ∀ p : Packet α, p.lanes.size = w → (r w p).lanes.size = w := fun p hp => by dsimp only [r]; t3_sizes [hp]
  obtain ⟨h1, h2⟩ := u8_tmerc_forward_rad t (r w x) (r w y) (sr x hx) (sr y hy)
  have one : ∀ i < w, Gen.tmerc.batch.vector.forward t ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y) =
      Gen.tmerc.batch.vector.forward_rad t ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 (r w x)) (t3Cut i 1 (r w y)) := by
    intro i hi
    dsimp only [r]
    rw [t3_cut_mul, t3_cut_mul, t3_cut_splat i 1 hi]; rfl
  refine ⟨h1.trans (exists_congr fun i => and_congr_right fun hi => by dsimp only; rw [one i hi]), fun u v h => ?_⟩
  obtain ⟨s1, s2, h3⟩ := h2 u v h
  refine ⟨s1, s2, fun i hi => ⟨fun c => (one i hi).trans ((h3 i hi).1 c), fun j hj c => ?_⟩⟩
  obtain ⟨u', v', h4, h5⟩ := (h3 i hi).2 j hj c
  refine ⟨u', v', ?_, h5⟩
  rw [← h4]
  dsimp only [r]
  rw [u8_pair_mul i j x hi hj hx, u8_pair_mul i j y hi hj hy]; rfl

end

section
variable {w : Nat}

/-- The clamped tangent of the latitude, whose `asinh` the spherical forward `merc` takes. -/
noncomputable def u8MercTan (w : Nat) (y : Packet ℝ) : Packet ℝ :=
  ((y.max' (Packet.splat ⟨(w : Int)⟩ (-Rs.fracPi2))).min' (Packet.splat ⟨(w : Int)⟩ Rs.fracPi2)).tan

/-- The forward `merc` on the sphere, over `ℝ`, on any packet, mixed or not: no hypothesis on the points. -/
theorem u8_merc_forward_sphere (l : Gen.merc.Mercator ℝ) (hm : l.model = .Sphere) (x y : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    u8AnyPacket w (fun i => t3AllBelow Gen.simd.math.SERIES_LIMIT (u8MercTan 1 (t3Cut i 1 y)))
      (Gen.merc.batch.vector.forward_rad l ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.vector.forward_rad l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y))
      (fun i j => Gen.merc.batch.vector.forward_rad l ⟨((2 : Nat) : Int)⟩ (u8Pair i j x) (u8Pair i j y)) := by
  refine u8_any_packet (fun w x y => Gen.merc.batch.vector.forward_rad l ⟨(w : Int)⟩ x y)
    (fun w _ y => t3AllBelow Gen.simd.math.SERIES_LIMIT (u8MercTan w y))
    (fun _ y => t3AllBelow Gen.simd.math.SERIES_LIMIT (u8MercTan 1 y)) ?_ ?_ ?_ ?_ x y hx hy
  · intro w x y hx hy
    unfold Gen.merc.batch.vector.forward_rad
    simp only [Id.run, bind, pure, hm]
    rw [u8_guard, t3_all_lanes (w := w) _ (by t3_ksizes [hx, hy])]
    push Not
    refine exists_congr fun i => and_congr_right fun hi => ?_
    have hi : i + 1 ≤ w := hi
    rw [← not_iff_not, not_not]
    rw [u8_guard, not_not]
    t3_kcuts [hi,]
  · intro w x y u v hx hy h
    replace h : Gen.merc.batch.vector.forward_rad l ⟨(w : Int)⟩ x y = some (u, v) := h
    unfold Gen.merc.batch.vector.forward_rad at h
    simp only [Id.run, bind, pure, hm] at h
    split at h
    · cases h
    have h := Option.some.inj h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    rw [← e1, ← e2]
    constructor <;> t3_ksizes [hx, hy]
  · intro w x y hx hy
    rw [u8_all_below (w := w) _ _ (by unfold u8MercTan; t3_ksizes [hy])]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hi : i + 1 ≤ w := hi
    have : t3Cut i 1 (u8MercTan w y) = u8MercTan 1 (t3Cut i 1 y) := by
      unfold u8MercTan
      t3_kcuts [hi,]
    rw [this]
  · intro w w' x y x' y' u v u' v' i j hi hj h1 h2 hb h h'
    have hi : i + 1 ≤ w := hi
    have hj : j + 1 ≤ w' := hj
    have tan : t3Cut i 1 (u8MercTan w y) = t3Cut j 1 (u8MercTan w' y') := by
      unfold u8MercTan
      t3_kcuts [hi,]
      t3_kcuts [hj, h2]
    have ha := t3_cut_asinh_of i 1 j _ _ tan hb
    unfold u8MercTan at ha
    unfold Gen.merc.batch.vector.forward_rad at h h'
    simp only [Id.run, bind, pure, hm] at h h'
    split at h
    · cases h
    split at h'
    · cases h'
    have h := Option.some.inj h
    have h' := Option.some.inj h'
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    have e3 := congrArg Prod.fst h'
    have e4 := congrArg Prod.snd h'
    dsimp only at e1 e2 e3 e4
    rw [← e1, ← e2, ← e3, ← e4]
    constructor <;>
    · t3_kcuts [hi, ha]
      t3_kcuts [hj, h1, h2]

end
end ProjModel
