import ProjProofs.Core.T3Kernels
import ProjModel.Gen.tmerc.batch.s06

namespace ProjModel

open Gen.outside

section
variable {α : Type} [Num α] {w : Nat} (i n : Nat)

/-- One round of `clenshaw_complex`: `(hr1, hi1, hi, hr)`. -/
def t3ClenStep (w : Nat) (a : Array α) (s c sh ch : Packet α) (idx : Int)
    (r : Packet α × Packet α × Packet α × Packet α) : Packet α × Packet α × Packet α × Packet α :=
  let re := ((Packet.splat ⟨(w : Int)⟩ 2.0).mul c).mul ch
  let im := ((Packet.splat ⟨(w : Int)⟩ (-2.0)).mul s).mul sh
  (r.2.2.2, r.2.2.1, re.mul_add r.2.2.1 (im.mul_add r.2.2.2 r.2.1.neg),
    im.neg.mul_add r.2.2.1 (re.mul_add r.2.2.2 ((Packet.splat ⟨(w : Int)⟩ (Rs.idx a idx)).sub r.1)))

/-- The loop of `clenshaw_complex`. -/
def t3ClenLoop (w : Nat) (a : Array α) (s c sh ch : Packet α) : Packet α × Packet α × Packet α × Packet α :=
  forIn (m := Id) (Rs.rangeI 0 (Gen.tmerc.ORDER (α := α) - 1)).reverse
    (Packet.zero ⟨(w : Int)⟩, Packet.zero ⟨(w : Int)⟩, Packet.zero ⟨(w : Int)⟩,
      Packet.splat ⟨(w : Int)⟩ (Rs.idx a (Gen.tmerc.ORDER (α := α) - 1)))
    fun idx r => ForInStep.yield (t3ClenStep w a s c sh ch idx r)

theorem t3_clen_shape (a : Array α) (s c sh ch : Packet α) :
    Gen.tmerc.batch.vector.clenshaw_complex ⟨(w : Int)⟩ a s c sh ch =
      ((c.mul sh).neg.mul_add (t3ClenLoop w a s c sh ch).2.2.1 ((s.mul ch).mul (t3ClenLoop w a s c sh ch).2.2.2),
        (s.mul ch).mul_add (t3ClenLoop w a s c sh ch).2.2.1 ((c.mul sh).mul (t3ClenLoop w a s c sh ch).2.2.2)) := rfl

/-- The Clenshaw sum of a complex sine series, lane by lane: the loop over the coefficients is the same for a window. -/
theorem t3_cut_clenshaw (h : i + n ≤ w) (a : Array α) (s c sh ch : Packet α) :
    (t3Cut i n (Gen.tmerc.batch.vector.clenshaw_complex ⟨(w : Int)⟩ a s c sh ch).1,
      t3Cut i n (Gen.tmerc.batch.vector.clenshaw_complex ⟨(w : Int)⟩ a s c sh ch).2)
      = Gen.tmerc.batch.vector.clenshaw_complex ⟨(n : Int)⟩ a (t3Cut i n s) (t3Cut i n c) (t3Cut i n sh) (t3Cut i n ch) := by
  have key : (fun r : Packet α × Packet α × Packet α × Packet α =>
      (t3Cut i n r.1, t3Cut i n r.2.1, t3Cut i n r.2.2.1, t3Cut i n r.2.2.2)) (t3ClenLoop w a s c sh ch)
      = t3ClenLoop n a (t3Cut i n s) (t3Cut i n c) (t3Cut i n sh) (t3Cut i n ch) := by
    refine t3_for_hom' (fun r : Packet α × Packet α × Packet α × Packet α =>
      (t3Cut i n r.1, t3Cut i n r.2.1, t3Cut i n r.2.2.1, t3Cut i n r.2.2.2)) (t3ClenStep w a s c sh ch)
      (t3ClenStep n a (t3Cut i n s) (t3Cut i n c) (t3Cut i n sh) (t3Cut i n ch)) _ _ _ ?_ ?_
    · simp only [t3_cut_zero i n h, t3_cut_splat i n h]
    · intro x r; unfold t3ClenStep; t3_cuts [t3_cut_splat i n h]
  rw [t3_clen_shape, t3_clen_shape, ← key]
  t3_cuts []

theorem t3_cut_clenshaw1 (h : i + n ≤ w) (a : Array α) (s c sh ch : Packet α) :
    t3Cut i n (Gen.tmerc.batch.vector.clenshaw_complex ⟨(w : Int)⟩ a s c sh ch).1 = (Gen.tmerc.batch.vector.clenshaw_complex
      ⟨(n : Int)⟩ a (t3Cut i n s) (t3Cut i n c) (t3Cut i n sh) (t3Cut i n ch)).1 :=
  congrArg Prod.fst (t3_cut_clenshaw i n h a s c sh ch)
theorem t3_cut_clenshaw2 (h : i + n ≤ w) (a : Array α) (s c sh ch : Packet α) :
    t3Cut i n (Gen.tmerc.batch.vector.clenshaw_complex ⟨(w : Int)⟩ a s c sh ch).2 = (Gen.tmerc.batch.vector.clenshaw_complex
      ⟨(n : Int)⟩ a (t3Cut i n s) (t3Cut i n c) (t3Cut i n sh) (t3Cut i n ch)).2 :=
  congrArg Prod.snd (t3_cut_clenshaw i n h a s c sh ch)

theorem t3_size_clenshaw (a : Array α) (s c sh ch : Packet α) (hs : s.lanes.size = w) (hc : c.lanes.size = w)
    (hsh : sh.lanes.size = w) (hch : ch.lanes.size = w) :
    (Gen.tmerc.batch.vector.clenshaw_complex ⟨(w : Int)⟩ a s c sh ch).1.lanes.size = w ∧
    (Gen.tmerc.batch.vector.clenshaw_complex ⟨(w : Int)⟩ a s c sh ch).2.lanes.size = w := by
  have key : (fun r : Packet α × Packet α × Packet α × Packet α => r.1.lanes.size = w ∧ r.2.1.lanes.size = w ∧
      r.2.2.1.lanes.size = w ∧ r.2.2.2.lanes.size = w) (t3ClenLoop w a s c sh ch) := by
    refine t3_for_inv (fun r : Packet α × Packet α × Packet α × Packet α => r.1.lanes.size = w ∧ r.2.1.lanes.size = w ∧
      r.2.2.1.lanes.size = w ∧ r.2.2.2.lanes.size = w) (t3ClenStep w a s c sh ch) _ _ ?_ ?_
    · simp only [t3_size_zero, t3_size_splat]; trivial
    · intro x r hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      unfold t3ClenStep
      t3_sizes [hs, hc, hsh, hch, h1, h2, h3, h4]
      trivial
  obtain ⟨h1, h2, h3, h4⟩ := key
  rw [t3_clen_shape]
  constructor <;> t3_sizes [hs, hc, hsh, hch, h3, h4]

/-- The Clenshaw sum of `gatg`, lane by lane. -/
theorem t3_cut_gatg (h : i + n ≤ w) (a : Array α) (b c s : Packet α) :
    t3Cut i n (Gen.tmerc.batch.vector.gatg ⟨(w : Int)⟩ a b c s)
      = Gen.tmerc.batch.vector.gatg ⟨(n : Int)⟩ a (t3Cut i n b) (t3Cut i n c) (t3Cut i n s) := by
  unfold Gen.tmerc.batch.vector.gatg
  simp only [Id.run, bind, pure]
  t3_cuts []
  congr 1
  have := t3_for_hom' (fun r : Packet α × Packet α × Packet α => (t3Cut i n r.1, t3Cut i n r.2.1, t3Cut i n r.2.2))
    (fun idx r => (r.2.1, ((Packet.splat ⟨(w : Int)⟩ 2.0).mul c).mul_add r.2.1 ((Packet.splat ⟨(w : Int)⟩ (Rs.idx a idx)).sub r.1),
      ((Packet.splat ⟨(w : Int)⟩ 2.0).mul c).mul_add r.2.1 ((Packet.splat ⟨(w : Int)⟩ (Rs.idx a idx)).sub r.1)))
    (fun idx r => (r.2.1, ((Packet.splat ⟨(n : Int)⟩ 2.0).mul (t3Cut i n c)).mul_add r.2.1 ((Packet.splat ⟨(n : Int)⟩ (Rs.idx a idx)).sub r.1),
      ((Packet.splat ⟨(n : Int)⟩ 2.0).mul (t3Cut i n c)).mul_add r.2.1 ((Packet.splat ⟨(n : Int)⟩ (Rs.idx a idx)).sub r.1)))
    (Rs.rangeI 0 (Gen.tmerc.ORDER (α := α) - 1)).reverse
    (Packet.zero ⟨(w : Int)⟩, Packet.splat ⟨(w : Int)⟩ (Rs.idx a (Gen.tmerc.ORDER (α := α) - 1)), Packet.zero ⟨(w : Int)⟩)
    (Packet.zero ⟨(n : Int)⟩, Packet.splat ⟨(n : Int)⟩ (Rs.idx a (Gen.tmerc.ORDER (α := α) - 1)), Packet.zero ⟨(n : Int)⟩)
    (by simp only [t3_cut_zero i n h, t3_cut_splat i n h])
    (by intro x r; t3_cuts [t3_cut_splat i n h])
  exact congrArg (fun r => r.2.2) this

theorem t3_size_gatg (a : Array α) (b c s : Packet α) (hb : b.lanes.size = w) (hc : c.lanes.size = w)
    (hs : s.lanes.size = w) : (Gen.tmerc.batch.vector.gatg ⟨(w : Int)⟩ a b c s).lanes.size = w := by
  unfold Gen.tmerc.batch.vector.gatg
  simp only [Id.run, bind, pure]
  have := t3_for_inv (fun r : Packet α × Packet α × Packet α => r.1.lanes.size = w ∧ r.2.1.lanes.size = w ∧ r.2.2.lanes.size = w)
    (fun idx r => (r.2.1, ((Packet.splat ⟨(w : Int)⟩ 2.0).mul c).mul_add r.2.1 ((Packet.splat ⟨(w : Int)⟩ (Rs.idx a idx)).sub r.1),
      ((Packet.splat ⟨(w : Int)⟩ 2.0).mul c).mul_add r.2.1 ((Packet.splat ⟨(w : Int)⟩ (Rs.idx a idx)).sub r.1)))
    (Rs.rangeI 0 (Gen.tmerc.ORDER (α := α) - 1)).reverse
    (Packet.zero ⟨(w : Int)⟩, Packet.splat ⟨(w : Int)⟩ (Rs.idx a (Gen.tmerc.ORDER (α := α) - 1)), Packet.zero ⟨(w : Int)⟩)
    (by simp only [t3_size_zero, t3_size_splat]; trivial)
    (by rintro x r ⟨h1, h2, h3⟩; t3_sizes [hc, h1, h2, h3]; trivial)
  t3_sizes [hb, hs, this.2.2]

/-- The packet kernel of the inverse `tmerc` is its one-lane kernel, lane by lane; it refuses the packet when it refuses a lane. -/
theorem t3_tmerc_inverse (l : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.tmerc.batch.vector.inverse l ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.vector.inverse l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.tmerc.batch.vector.inverse
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  generalize he : ((x.sub (Packet.splat ⟨(w : Int)⟩ l.x0)).mul (Packet.splat ⟨(w : Int)⟩ l.ra)).div (Packet.splat ⟨(w : Int)⟩ l.qn) = ce
  generalize hn : ((((y.sub (Packet.splat ⟨(w : Int)⟩ l.y0)).mul (Packet.splat ⟨(w : Int)⟩ l.ra)).sub
    (Packet.splat ⟨(w : Int)⟩ l.zb)).div (Packet.splat ⟨(w : Int)⟩ l.qn)) = cn
  have h1 : ce.lanes.size = w := by rw [← he]; t3_ksizes [hx]
  have h2 : cn.lanes.size = w := by rw [← hn]; t3_ksizes [hy]
  have h3 := t3_size_clenshaw (w := w) l.utg (cn.add cn).sin_cos.1 (cn.add cn).sin_cos.2
    ((Packet.splat ⟨(w : Int)⟩ 0.5).mul_add (ce.add ce).exp ((Packet.splat ⟨(w : Int)⟩ 0.5).div (ce.add ce).exp).neg)
    ((Packet.splat ⟨(w : Int)⟩ 0.5).mul_add (ce.add ce).exp ((Packet.splat ⟨(w : Int)⟩ 0.5).div (ce.add ce).exp))
    (by t3_ksizes [h2]) (by t3_ksizes [h2]) (by t3_ksizes [h1]) (by t3_ksizes [h1])
  refine t3_wise_some _ _ _ _ (by t3_ksizes [h1, h2, h3]) ?_ (fun i hi => ⟨?_, ?_⟩)
  · t3_sizes []
    rw [t3_size_gatg] <;> t3_ksizes [h1, h2, h3]
  · subst he hn; t3_kcuts [(hw i hi), t3_cut_clenshaw1 _ _ (hw i hi), t3_cut_clenshaw2 _ _ (hw i hi)]
  · subst he hn; t3_kcuts [(hw i hi), t3_cut_clenshaw1 _ _ (hw i hi), t3_cut_clenshaw2 _ _ (hw i hi), t3_cut_gatg _ _ (hw i hi)]

end
end ProjModel
