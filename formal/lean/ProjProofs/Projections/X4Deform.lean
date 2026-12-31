import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s01

/-! # `defmodel`: the way back always answers, and finds the point -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Deform

open Gen.projections.models.defmodel LotC

/-- What a deformation is, near a point `p` of the plane and at a date: in the disc that the move `h p` makes (greatest of the two axes), the
evaluation in the way back adds `h` to the place and `up` to the height, `h` changes by at most `K < 1` times the distance and `up` by at most `M` times. -/
structure X4Smooth (e : Evaluator ℝ) (t : ℝ) (p : ℝ × ℝ) (h : ℝ × ℝ → ℝ × ℝ) (up : ℝ × ℝ → ℝ) (K M : ℝ) : Prop where
  read : ∀ w z, ‖w - p‖ ≤ ‖h p‖ → e.forward w.1 w.2 z t .Inverse = some #[w.1 + (h w).1, w.2 + (h w).2, z + up w]
  slow : ∀ w, ‖w - p‖ ≤ ‖h p‖ → ‖h w - h p‖ ≤ K * ‖w - p‖
  climb : ∀ w, ‖w - p‖ ≤ ‖h p‖ → |up w - up p| ≤ M * ‖w - p‖
  k0 : 0 ≤ K
  k1 : K < 1
  m0 : 0 ≤ M

theorem x4_nearer (e : Evaluator ℝ) (t : ℝ) (p : ℝ × ℝ) (h : ℝ × ℝ → ℝ × ℝ) (up : ℝ × ℝ → ℝ) (K M : ℝ) (S : X4Smooth e t p h up K M) (w : ℝ × ℝ) (hw : ‖w - p‖ ≤ ‖h p‖) :
    ‖(p + h p - h w) - p‖ ≤ K * ‖w - p‖ := by
  refine le_of_eq_of_le ?_ (S.slow w hw)
  rw [show p + h p - h w - p = -(h w - h p) by abel, norm_neg]

theorem x4_loop (e : Evaluator ℝ) (t : ℝ) (p : ℝ × ℝ) (h : ℝ × ℝ → ℝ × ℝ) (up : ℝ × ℝ → ℝ) (K M : ℝ) (S : X4Smooth e t p h up K M) (n : ℕ) (qz : ℝ)
    (end1 : (1 + K) * (K ^ (n + 1) * ‖h p‖) < 1e-12) (end2 : 2 * M * (K ^ n * ‖h p‖) < 1e-3)
    (f : ℤ → Option (Array ℝ) × ℝ × ℝ × ℝ → Option (ForInStep (Option (Array ℝ) × ℝ × ℝ × ℝ)))
    (hf : ∀ a (w : ℝ × ℝ) z, ‖w - p‖ ≤ ‖h p‖ → f a (none, w.1, w.2, z) =
      if ‖w - (p + h p - h w)‖ < 1e-12 ∧ |z + up w - qz| < 1e-3 then some (.done (some #[(p + h p - h w).1, (p + h p - h w).2, qz - up w], (p + h p - h w).1, (p + h p - h w).2, qz - up w))
      else some (.yield (none, (p + h p - h w).1, (p + h p - h w).2, qz - up w))) :
    ∀ (l : List ℤ) (k : ℕ) (w : ℝ × ℝ) (z : ℝ), 0 < l.length → k + l.length = n + 2 → ‖w - p‖ ≤ K ^ k * ‖h p‖ →
      (k = 0 ∨ ∃ w', ‖w' - p‖ ≤ K ^ (k - 1) * ‖h p‖ ∧ z = qz - up w') →
      ∃ w' s, ‖w' - p‖ ≤ ‖h p‖ ∧ ‖w' - (p + h p - h w')‖ < 1e-12 ∧ forIn l (none, w.1, w.2, z) f = some (some #[(p + h p - h w').1, (p + h p - h w').2, qz - up w'], s) := by
  have shrink : ∀ k, K ^ k * ‖h p‖ ≤ ‖h p‖ := fun k => mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ S.k0 S.k1.le)
  intro l
  induction l with
  | nil => intro k w z h0; simp at h0
  | cons a l ih =>
    intro k w z _ hk hw hz
    rw [List.length_cons] at hk
    have hw' := hw.trans (shrink k)
    have nr := x4_nearer e t p h up K M S w hw'
    rw [List.forIn_cons, hf a w z hw']
    by_cases c : ‖w - (p + h p - h w)‖ < 1e-12 ∧ |z + up w - qz| < 1e-3
    · rw [if_pos c]; exact ⟨w, _, hw', c.1, rfl⟩
    · rw [if_neg c]
      have next : ‖(p + h p - h w) - p‖ ≤ K ^ (k + 1) * ‖h p‖ := by
        rw [pow_succ', mul_assoc]; exact nr.trans (mul_le_mul_of_nonneg_left hw S.k0)
      cases l with
      | cons b l => exact ih (k + 1) _ _ (by simp) (by omega) next (.inr ⟨w, by simpa using hw, rfl⟩)
      | nil =>
        exfalso
        have kn : k = n + 1 := by simpa using hk
        subst kn
        refine c ⟨lt_of_le_of_lt ?_ end1, lt_of_le_of_lt ?_ end2⟩
        · calc ‖w - (p + h p - h w)‖ = ‖(w - p) - ((p + h p - h w) - p)‖ := by congr 1; abel
            _ ≤ ‖w - p‖ + K * ‖w - p‖ := (norm_sub_le _ _).trans (by linarith)
            _ = (1 + K) * ‖w - p‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hw (by linarith [S.k0])
        · obtain ⟨w', h1, rfl⟩ := hz.resolve_left (by omega)
          rw [Nat.add_sub_cancel] at h1
          have a1 := S.climb w hw'
          have a2 := S.climb w' (h1.trans (shrink n))
          have b1 := mul_le_mul_of_nonneg_left (hw.trans (show K ^ (n + 1) * ‖h p‖ ≤ K ^ n * ‖h p‖ by
            rw [pow_succ', mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg S.k0 _) (norm_nonneg _)) S.k1.le)) S.m0
          have b2 := mul_le_mul_of_nonneg_left h1 S.m0
          rw [abs_le] at a1 a2 ⊢
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- One round of the code, from its state. -/
noncomputable def x4_body (e : Evaluator ℝ) (t x y z : ℝ) (_ : ℤ) (s : Option (Array ℝ) × ℝ × ℝ × ℝ) : Option (ForInStep (Option (Array ℝ) × ℝ × ℝ × ℝ)) := do
  let u ← e.forward s.2.1 s.2.2.1 s.2.2.2 t Pass.Inverse
  if Num.max (Num.abs (Rs.idx u 0 - x)) (Num.abs (Rs.idx u 1 - y)) < (1.0e-12 : ℝ) ∧ Num.abs (Rs.idx u 2 - z) < (1.0e-3 : ℝ) then
    let r ← some #[s.2.1 - (Rs.idx u 0 - x), s.2.2.1 - (Rs.idx u 1 - y), s.2.2.2 - (Rs.idx u 2 - z)]
    pure (ForInStep.done (some r, s.2.1 - (Rs.idx u 0 - x), s.2.2.1 - (Rs.idx u 1 - y), s.2.2.2 - (Rs.idx u 2 - z)))
  else pure (ForInStep.yield (none, s.2.1 - (Rs.idx u 0 - x), s.2.2.1 - (Rs.idx u 1 - y), s.2.2.2 - (Rs.idx u 2 - z)))

theorem x4_name {β : Type} (b : β) : ∃ f, b = f := ⟨b, rfl⟩

/-- There and back through a deformation model: where the model is smooth (`X4Smooth`) and ten rounds are enough for the tolerances of the code,
both ways answer, and the point comes back within `K / (1 - K) * 1e-12` on each axis of the plane and `M / (1 - K) * 1e-12` in height, at its date. -/
theorem x4_there_and_back (self : Model ℝ) (c : Gen.engine.Coord ℝ) (h : ℝ × ℝ → ℝ × ℝ) (up : ℝ × ℝ → ℝ) (K M : ℝ) (S : X4Smooth self.evaluator c.t (c.x, c.y) h up K M)
    (go : self.evaluator.evaluate c.x c.y c.z c.t = some #[c.x + (h (c.x, c.y)).1, c.y + (h (c.x, c.y)).2, c.z + up (c.x, c.y)])
    (end1 : (1 + K) * (K ^ 9 * ‖h (c.x, c.y)‖) < 1e-12) (end2 : 2 * M * (K ^ 8 * ‖h (c.x, c.y)‖) < 1e-3) :
    ∃ q b : Gen.engine.Coord ℝ, self.forward c = .ok q ∧ self.inverse q = .ok b ∧ |b.x - c.x| ≤ K / (1 - K) * 1e-12 ∧ |b.y - c.y| ≤ K / (1 - K) * 1e-12 ∧
      |b.z - c.z| ≤ M / (1 - K) * 1e-12 ∧ b.t = c.t := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, p = (c.x, c.y) := ⟨_, rfl⟩
  rw [← hp] at S go end1 end2
  have p1 : c.x = p.1 := by rw [hp]
  have p2 : c.y = p.2 := by rw [hp]
  refine ⟨⟨c.x + (h p).1, c.y + (h p).2, c.z + up p, c.t⟩, ?_⟩
  have fw : self.forward c = .ok ⟨c.x + (h p).1, c.y + (h p).2, c.z + up p, c.t⟩ := by
    unfold Model.forward
    rw [if_neg (by simp [num_isFinite]), go]; rfl
  obtain ⟨f, hf0⟩ := x4_name (x4_body self.evaluator c.t (c.x + (h p).1) (c.y + (h p).2) (c.z + up p))
  obtain ⟨w, s, w1, w2, run⟩ := x4_loop self.evaluator c.t p h up K M S 8 (c.z + up p) end1 end2 f (by
      intro a w z hw
      rw [← hf0]
      unfold x4_body
      dsimp only
      rw [S.read w z hw, p1, p2]
      have i0 : Rs.idx #[w.1 + (h w).1, w.2 + (h w).2, z + up w] 0 = w.1 + (h w).1 := rfl
      have i1 : Rs.idx #[w.1 + (h w).1, w.2 + (h w).2, z + up w] 1 = w.2 + (h w).2 := rfl
      have i2 : Rs.idx #[w.1 + (h w).1, w.2 + (h w).2, z + up w] 2 = z + up w := rfl
      have e0 : w.1 - (w.1 + (h w).1 - (p.1 + (h p).1)) = (p + h p - h w).1 := by simp only [Prod.fst_sub, Prod.fst_add]; ring
      have e1 : w.2 - (w.2 + (h w).2 - (p.2 + (h p).2)) = (p + h p - h w).2 := by simp only [Prod.snd_sub, Prod.snd_add]; ring
      have e2 : z - (z + up w - (c.z + up p)) = c.z + up p - up w := by ring
      have nm : Num.max (Num.abs (w.1 + (h w).1 - (p.1 + (h p).1))) (Num.abs (w.2 + (h w).2 - (p.2 + (h p).2))) = ‖w - (p + h p - h w)‖ := by
        rw [Prod.norm_def]
        simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, Real.norm_eq_abs, num_max, num_abs]
        congr 2 <;> ring
      simp only [Option.bind_eq_bind, Option.bind_some, i0, i1, i2, e0, e1, e2, nm]
      simp only [num_abs, show (1.0e-12 : ℝ) = 1e-12 by norm_num, show (1.0e-3 : ℝ) = 1e-3 by norm_num]
      rfl)
    (Rs.rangeI 0 10).toList 0 (p + h p) (c.z + up p) (by rw [Array.length_toList, rangeI_size]; norm_num) (by rw [Array.length_toList, rangeI_size]; norm_num)
    (by simp) (.inl rfl)
  have near : (1 - K) * ‖w - p‖ ≤ 1e-12 := by
    have a := x4_nearer _ _ p h up K M S w w1
    have b : ‖w - p‖ ≤ ‖w - (p + h p - h w)‖ + ‖(p + h p - h w) - p‖ := by
      calc ‖w - p‖ = ‖(w - (p + h p - h w)) + ((p + h p - h w) - p)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have K1 : 0 < 1 - K := by linarith [S.k1]
  have near' : ‖w - p‖ ≤ 1e-12 / (1 - K) := by rw [le_div_iff₀ K1]; linarith
  have flat : ‖(p + h p - h w) - p‖ ≤ K / (1 - K) * 1e-12 := (x4_nearer _ _ p h up K M S w w1).trans
    ((mul_le_mul_of_nonneg_left near' S.k0).trans (le_of_eq (by ring)))
  refine ⟨⟨(p + h p - h w).1, (p + h p - h w).2, c.z + up p - up w, c.t⟩, fw, ?_, ?_, ?_, ?_, rfl⟩
  · unfold Model.inverse Evaluator.evaluate_inverse
    simp only [← Array.forIn_toList]
    rw [if_neg (by simp [num_isFinite])]
    have st : (p + h p).1 = c.x + (h p).1 ∧ (p + h p).2 = c.y + (h p).2 := by rw [p1, p2]; exact ⟨rfl, rfl⟩
    rw [st.1, st.2, ← hf0] at run
    refine (congrArg (fun r => (Rs.okOr (r >>= _) _) >>= _) run).trans ?_
    rfl
  · rw [p1]; exact (norm_fst_le ((p + h p - h w) - p)).trans flat
  · rw [p2]; exact (norm_snd_le ((p + h p - h w) - p)).trans flat
  · dsimp only
    rw [show c.z + up p - up w - c.z = -(up w - up p) by ring, abs_neg]
    refine (S.climb w w1).trans ((mul_le_mul_of_nonneg_left near' S.m0).trans (le_of_eq (by ring)))

/-- The sheet through nodes: the bilinear value of the four nodes around the place `(X, Y)`, counted in nodes. -/
noncomputable def x4_sheet (V : ℤ → ℤ → ℝ) (X Y : ℝ) : ℝ :=
  (1 - Int.fract X) * (1 - Int.fract Y) * V ⌊X⌋ ⌊Y⌋ + Int.fract X * (1 - Int.fract Y) * V (⌊X⌋ + 1) ⌊Y⌋ +
    (1 - Int.fract X) * Int.fract Y * V ⌊X⌋ (⌊Y⌋ + 1) + Int.fract X * Int.fract Y * V (⌊X⌋ + 1) (⌊Y⌋ + 1)

theorem x4_trunc (v : ℝ) (h0 : 0 ≤ v) (h : v < 2147483647) : trunc_nonneg v = ⌊v⌋ := by
  have toInt : Num.toInt v = if 0 ≤ v then ⌊v⌋ else ⌈v⌉ := rfl
  have up : ⌊v⌋ < 2147483647 := by rw [Int.floor_lt]; exact_mod_cast h
  have f0 : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0
  unfold trunc_nonneg Rs.satInt Rs.wrapU
  simp only [toInt]
  rw [ite_eq_left h0]
  norm_num
  split_ifs <;> omega

/-- The cell the code takes gives the sheet, on the whole grid, last row and column included. -/
theorem x4_cell (w h : ℤ) (X Y : ℝ) (w2 : 2 ≤ w) (h2 : 2 ≤ h) (wm : w < 2147483647) (hm : h < 2147483647) (X0 : 0 ≤ X) (X1 : X ≤ w - 1) (Y0 : 0 ≤ Y) (Y1 : Y ≤ h - 1) :
    ∃ i j : ℤ, Rs.imin (trunc_nonneg X) (w - 2) = i ∧ Rs.imin (trunc_nonneg Y) (h - 2) = j ∧ 0 ≤ i ∧ i + 1 < w ∧ 0 ≤ j ∧ j + 1 < h ∧
      ∀ V : ℤ → ℤ → ℝ, V i j * ((1 - (X - i)) * (1 - (Y - j))) + V i (j + 1) * ((1 - (X - i)) * (Y - j)) + V (i + 1) j * ((X - i) * (1 - (Y - j))) + V (i + 1) (j + 1) * ((X - i) * (Y - j)) = x4_sheet V X Y := by
  have one : ∀ (n : ℤ) (Z : ℝ), 2 ≤ n → n < 2147483647 → 0 ≤ Z → Z ≤ n - 1 → ∃ i : ℤ, Rs.imin (trunc_nonneg Z) (n - 2) = i ∧ 0 ≤ i ∧ i + 1 < n ∧
      ((i = ⌊Z⌋ ∧ Z - i = Int.fract Z) ∨ (i + 1 = ⌊Z⌋ ∧ Z - i = 1 ∧ Int.fract Z = 0)) := by
    intro n Z n2 nm Z0 Z1
    have nm' : (n : ℝ) < 2147483647 := by exact_mod_cast nm
    have f0 : 0 ≤ ⌊Z⌋ := Int.floor_nonneg.mpr Z0
    rw [x4_trunc Z Z0 (by linarith)]
    unfold Rs.imin
    by_cases c : ⌊Z⌋ ≤ n - 2
    · exact ⟨⌊Z⌋, by rw [min_eq_left c], f0, by omega, .inl ⟨rfl, rfl⟩⟩
    · have a : (n : ℝ) - 1 ≤ ⌊Z⌋ := by exact_mod_cast (show n - 1 ≤ ⌊Z⌋ by omega)
      have b := Int.floor_le Z
      have e : Z = n - 1 := by linarith
      have fl : ⌊Z⌋ = n - 1 := by rw [e]; exact_mod_cast Int.floor_intCast (R := ℝ) (n - 1)
      refine ⟨n - 2, by rw [min_eq_right (by omega)], by omega, by omega, .inr ⟨by omega, by rw [e]; push_cast; ring, ?_⟩⟩
      unfold Int.fract; rw [fl, e]; push_cast; ring
  obtain ⟨i, ei, i0, i1, ci⟩ := one w X w2 wm X0 X1
  obtain ⟨j, ej, j0, j1, cj⟩ := one h Y h2 hm Y0 Y1
  refine ⟨i, j, ei, ej, i0, i1, j0, j1, fun V => ?_⟩
  unfold x4_sheet
  rcases ci with ⟨a, b⟩ | ⟨a, b, b'⟩ <;> rcases cj with ⟨c, d⟩ | ⟨c, d, d'⟩
  · rw [b, d, ← a, ← c]; ring
  · rw [b, d, d', ← a, ← c]; ring
  · rw [b, d, b', ← a, ← c]; ring
  · rw [b, d, b', d', ← a, ← c]; ring

/-- What the nodes of a component say, by the kind of displacement. -/
def X4Nodes (g : Grid ℝ) (k : Displacement) (V : ℤ → ℤ → ℝ × ℝ × ℝ) : Prop :=
  match k with
  | .None => False
  | .Horizontal => ∀ i j, 0 ≤ i → i < g.width → 0 ≤ j → j < g.height → g.easting_northing_offset i j = some ((V i j).1, (V i j).2.1) ∧ (V i j).2.2 = 0
  | .Vertical => ∀ i j, 0 ≤ i → i < g.width → 0 ≤ j → j < g.height → g.z_offset i j = some (V i j).2.2 ∧ (V i j).1 = 0 ∧ (V i j).2.1 = 0
  | .ThreeD => ∀ i j, 0 ≤ i → i < g.width → 0 ≤ j → j < g.height → g.easting_northing_z_offset i j = some (V i j)

/-- The extent of a component in the units of the points: the degrees of the file are radians on a geographic CRS. -/
noncomputable def x4_box (geo : Bool) (e : SpatialExtent ℝ) : Bounds ℝ :=
  ⟨e.minx * (if geo = true then Real.pi / 180 else 1), e.miny * (if geo = true then Real.pi / 180 else 1), e.maxx * (if geo = true then Real.pi / 180 else 1), e.maxy * (if geo = true then Real.pi / 180 else 1)⟩

/-- What a component of a model moves at the place `(x, y)` for each unit of its factor of time: nothing without a file or outside its extent, else the
three sheets through the nodes of the grid found there. -/
inductive X4Moves (geo : Bool) (x y : ℝ) : Component ℝ → Slot ℝ → ℝ × ℝ × ℝ → Prop
  | none (c s) (h : s.grid_set = none) : X4Moves geo x y c s 0
  | outside (c s) (h : x < (x4_box geo c.extent).minx - 1e-5 ∨ (x4_box geo c.extent).maxx + 1e-5 < x ∨ y < (x4_box geo c.extent).miny - 1e-5 ∨ (x4_box geo c.extent).maxy + 1e-5 < y) : X4Moves geo x y c s 0
  | inside (c s) (set : GridSet ℝ) (g : Grid ℝ) (V : ℤ → ℤ → ℝ × ℝ × ℝ) (hs : s.grid_set = some set) (bl : s.bilinear = true)
      (hx : (x4_box geo c.extent).minx ≤ x ∧ x ≤ (x4_box geo c.extent).maxx) (hy : (x4_box geo c.extent).miny ≤ y ∧ y ≤ (x4_box geo c.extent).maxy) (hg : set.grid_at x y = some g)
      (hw : 2 ≤ g.width ∧ g.width < 2147483647) (hh : 2 ≤ g.height ∧ g.height < 2147483647)
      (gx : 0 ≤ (x - g.min_x) / g.res_x ∧ (x - g.min_x) / g.res_x ≤ g.width - 1) (gy : 0 ≤ (y - g.min_y) / g.res_y ∧ (y - g.min_y) / g.res_y ≤ g.height - 1)
      (nodes : X4Nodes g c.displacement V) :
      X4Moves geo x y c s (x4_sheet (fun i j => (V i j).1) ((x - g.min_x) / g.res_x) ((y - g.min_y) / g.res_y),
        x4_sheet (fun i j => (V i j).2.1) ((x - g.min_x) / g.res_x) ((y - g.min_y) / g.res_y), x4_sheet (fun i j => (V i j).2.2) ((x - g.min_x) / g.res_x) ((y - g.min_y) / g.res_y))

theorem x4_scale (geo : Bool) (e : SpatialExtent ℝ) : e.normalized geo = x4_box geo e := by
  unfold SpatialExtent.normalized x4_box
  cases geo
  · simp only [Bool.false_eq_true, if_false, one_lit, num_mul]
  · simp only [if_true, num_mul]; unfold DEG_TO_RAD; simp only [num_div, num_pi, show (180.0 : ℝ) = 180 by norm_num]

theorem x4_idle (x : ℝ) (P : ℝ → Prop) [DecidablePred P] (f : ℝ → ℝ) (h : ¬ P x) :
    forIn (m := Option) [0:Rs.loopFuel] x (fun _ s => if ¬ P s then pure (.done s) else pure (.yield (f s))) = some x := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have n : ∃ k, ([0:Rs.loopFuel] : Std.Legacy.Range).size = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by simp [Std.Legacy.Range.size, Rs.loopFuel])).symm⟩
  obtain ⟨k, hk⟩ := n
  rw [hk, List.range'_succ, List.forIn_cons, if_pos h]
  rfl

theorem x4_inside (x y eps m : ℝ) (p : Pass) (a b c d : ℝ) (he : 0 ≤ eps) (hx : a ≤ x ∧ x ≤ c) (hy : b ≤ y ∧ y ≤ d) : bbox_check x y p ⟨a, b, c, d⟩ eps m = (true, x, y) := by
  unfold bbox_check
  dsimp only
  rw [if_pos (show ((x ≥ a - eps ∧ x ≤ c + eps) ∧ y ≥ b - eps) ∧ y ≤ d + eps from ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hy.1]⟩, by linarith [hy.2]⟩)]
  rfl

theorem x4_outside (x y eps : ℝ) (p : Pass) (a b c d : ℝ) (he : 0 ≤ eps) (h : x < a - eps ∨ c + eps < x ∨ y < b - eps ∨ d + eps < y) : (bbox_check x y p ⟨a, b, c, d⟩ eps 0.0).1 = false := by
  unfold bbox_check
  dsimp only
  have z : (0.0 : ℝ) = 0 := by norm_num
  rw [if_neg (show ¬ (((x ≥ a - eps ∧ x ≤ c + eps) ∧ y ≥ b - eps) ∧ y ≤ d + eps) by rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; rcases h with h | h | h | h <;> linarith), z,
    if_neg (show ¬ (x > a - 0 ∧ x < a) by rintro ⟨h1, h2⟩; linarith), if_neg (show ¬ (x < c + 0 ∧ x > c) by rintro ⟨h1, h2⟩; linarith),
    if_neg (show ¬ (y > b - 0 ∧ y < b) by rintro ⟨h1, h2⟩; linarith), if_neg (show ¬ (y < d + 0 ∧ y > d) by rintro ⟨h1, h2⟩; linarith)]
  by_cases hp : p = Pass.Forward
  · rw [if_pos hp]; rfl
  rw [if_neg hp]
  by_cases h1 : x ≥ a - eps ∧ x ≤ c + eps
  · have h2 : ¬ (y ≥ b - eps ∧ y ≤ d + eps) := by rintro ⟨h3, h4⟩; rcases h with h | h | h | h <;> linarith [h1.1, h1.2]
    rw [if_pos h1, if_neg h2]; rfl
  · rw [if_neg h1]; split_ifs <;> rfl

theorem x4_fold {β γ : Type} (f : β → Option γ × ℝ × ℝ × ℝ × ℝ × ℝ → Option (ForInStep (Option γ × ℝ × ℝ × ℝ × ℝ × ℝ))) (D : β → ℝ × ℝ × ℝ) :
    ∀ (l : List β) (_ : ∀ q ∈ l, ∀ de dn dz : ℝ, f q (none, 0.0, 0.0, de, dn, dz) = some (.yield (none, 0.0, 0.0, de + (D q).1, dn + (D q).2.1, dz + (D q).2.2))) (de dn dz : ℝ),
      forIn l (none, (0.0 : ℝ), (0.0 : ℝ), de, dn, dz) f = some (none, 0.0, 0.0, de + (l.map fun q => (D q).1).sum, dn + (l.map fun q => (D q).2.1).sum, dz + (l.map fun q => (D q).2.2).sum) := by
  intro l
  induction l with
  | nil => intro _ de dn dz; simp
  | cons a l ih =>
    intro h de dn dz
    rw [List.forIn_cons, h a (by simp)]
    refine (ih (fun q hq => h q (by simp [hq])) _ _ _).trans ?_
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem x4_clamp (a b x : ℝ) (h : a ≤ x ∧ x ≤ b) : min (max x a) b = x := by rw [max_eq_left h.1, min_eq_left h.2]

theorem x4_in (x y eps m : ℝ) (p : Pass) (b : Bounds ℝ) (he : 0 < eps) (hx : b.minx ≤ x ∧ x ≤ b.maxx) (hy : b.miny ≤ y ∧ y ≤ b.maxy) : bbox_check x y p b eps m = (true, x, y) :=
  x4_inside x y eps m p _ _ _ _ he.le hx hy

theorem x4_out (x y eps : ℝ) (p : Pass) (b : Bounds ℝ) (he : 0 < eps) (h : x < b.minx - eps ∨ b.maxx + eps < x ∨ y < b.miny - eps ∨ b.maxy + eps < y) : (bbox_check x y p b eps 0.0).1 = false :=
  x4_outside x y eps p _ _ _ _ he.le h

/-- What the code makes of the three sums, in metres: added as they are on a projected CRS, turned to angles on a geographic one. -/
noncomputable def x4_finish (self : Evaluator ℝ) (geo : Bool) (x y z E N U : ℝ) : Array ℝ :=
  if geo = true then #[x + (east_north_to_lonlat (Real.cos y) E N self.a self.b self.es).1, y + (east_north_to_lonlat (Real.cos y) E N self.a self.b self.es).2, z + U] else #[x + E, y + N, z + U]

theorem x4_both (self : Evaluator ℝ) (geo : Bool) (x y z t : ℝ) (p : Pass) (d : Component ℝ × Slot ℝ → ℝ × ℝ × ℝ)
    (hg : self.geographic = geo) (hh : self.horizontal_degree = false) (ha : self.addition = true) (small : geo = true → |x| ≤ 1e4)
    (hx : (x4_box geo self.model.extent).minx ≤ x ∧ x ≤ (x4_box geo self.model.extent).maxx) (hy : (x4_box geo self.model.extent).miny ≤ y ∧ y ≤ (x4_box geo self.model.extent).maxy)
    (t0 : self.model.time_extent.first.decimal_year ≤ t) (t1 : t ≤ self.model.time_extent.last.decimal_year)
    (parts : ∀ q ∈ self.model.components.zip self.slots, X4Moves geo x y q.1 q.2 (d q)) :
    self.forward x y z t p = some (x4_finish self geo x y z ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).1).sum
      ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).2.1).sum
      ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).2.2).sum) := by
  have nt : ¬ (t < self.model.time_extent.first.decimal_year ∨ t > self.model.time_extent.last.decimal_year) := by
    push Not; exact ⟨t0, t1⟩
  obtain ⟨eps, he, e5, e6⟩ : ∃ eps : ℝ, (if geo = true then (1.0e-10 : ℝ) else (1.0e-5 : ℝ)) = eps ∧ 0 < eps ∧ eps ≤ 1e-5 := by
    refine ⟨_, rfl, ?_, ?_⟩ <;> cases geo <;> norm_num
  unfold Evaluator.forward
  simp only [hg, he, x4_scale]
  cases geo
  on_goal 2 =>
    have mx : Num.abs x ≤ (MAX_WRAPPED_LONGITUDE : ℝ) := (small rfl).trans (le_of_eq (by unfold MAX_WRAPPED_LONGITUDE; norm_num))
    have b1 : ¬ (x4_box true self.model.extent).minx > (MAX_WRAPPED_LONGITUDE : ℝ) := by
      have := le_abs_self x; have mx' : |x| ≤ (MAX_WRAPPED_LONGITUDE : ℝ) := mx; linarith [hx.1]
    have b2 : ¬ (x4_box true self.model.extent).maxx < -(MAX_WRAPPED_LONGITUDE : ℝ) := by
      have := neg_abs_le x; have mx' : |x| ≤ (MAX_WRAPPED_LONGITUDE : ℝ) := mx; linarith [hx.2]
    have l1 : ¬ x < (x4_box true self.model.extent).minx - eps := by linarith [hx.1]
    have l2 : ¬ x > (x4_box true self.model.extent).maxx + eps := by linarith [hx.2]
    have L1 := x4_idle x (fun s => s < (x4_box true self.model.extent).minx - eps) (fun s => s + 2.0 * Num.pi) l1
    have L2 := x4_idle x (fun s => s > (x4_box true self.model.extent).maxx + eps) (fun s => s - 2.0 * Num.pi) l2
    simp only [if_true, mx, b1, b2, or_self, not_true_eq_false, if_false]
    rw [L1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [L2]
    simp only [Option.bind_eq_bind, Option.bind_some]
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true, x4_in _ _ _ _ _ _ e5 hx hy, hh, ha, ← Array.forIn_toList, nt, not_true_eq_false, not_false_eq_true, and_self, and_false]
    rw [x4_fold _ (fun q => (q.1.time_function.evaluate_at t * (d q).1, q.1.time_function.evaluate_at t * (d q).2.1, q.1.time_function.evaluate_at t * (d q).2.2))]
    · simp only [zero_lit, zero_add]; rfl
    rintro ⟨c, s⟩ hq de dn dz
    have m := parts _ (Array.mem_toList_iff.mp hq)
    generalize d (c, s) = v at m
    dsimp only at m ⊢
    cases m with
    | none h => simp only [h, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]; rfl
    | outside h =>
      have o := x4_out x y eps p _ e5 (by rcases h with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> linarith)
      simp only [o, Bool.false_eq_true, not_false_eq_true, if_true, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
      cases s.grid_set <;> rfl
    | inside set g V hs bl ex ey hgr hw hh' gx gy nodes =>
      have hx1 := x4_clamp _ _ _ ex
      have hy1 := x4_clamp _ _ _ ey
      simp only [hs, x4_in _ _ _ _ _ _ e5 ex ey, not_true_eq_false, if_false, num_min, num_max, hx1, hy1, hgr, num_eq, bl]
      by_cases T : c.time_function.evaluate_at t = 0
      · simp only [T, zero_lit, if_true, zero_mul, add_zero]; rfl
      obtain ⟨i, j, ei, ej, i0, i1, j0, j1, cell⟩ := x4_cell g.width g.height _ _ hw.1 hh'.1 hw.2 hh'.2 gx.1 gx.2 gy.1 gy.2
      have T' : ¬ c.time_function.evaluate_at t = (0.0 : ℝ) := by rw [zero_lit]; exact T
      have nw : ¬ (g.width < 2 ∨ g.height < 2) := by omega
      simp only [T', if_false, nw, ei, ej]
      have ca := cell fun i j => (V i j).1
      have cb := cell fun i j => (V i j).2.1
      have cc := cell fun i j => (V i j).2.2
      clear cell ei ej hgr
      generalize (x - g.min_x) / g.res_x = X at *
      generalize (y - g.min_y) / g.res_y = Y at *
      have nout : ¬ (((X < -eps ∨ Y < -eps) ∨ X + 1.0 ≥ dim g.width + eps) ∨ Y + 1.0 ≥ dim g.height + eps) := by
        simp only [dim, num_ofInt, one_lit]
        push Not
        exact ⟨⟨⟨by linarith [gx.1], by linarith [gy.1]⟩, by linarith [gx.2]⟩, by linarith [gy.2]⟩
      simp only [nout, if_false]
      rw [← ca, ← cb, ← cc]
      unfold X4Nodes at nodes
      cases hk : c.displacement with
      | None => rw [hk] at nodes; exact nodes.elim
      | Horizontal =>
        rw [hk] at nodes
        obtain ⟨a1, a2⟩ := nodes i j i0 (by omega) j0 (by omega)
        obtain ⟨b1, b2⟩ := nodes (i + 1) j (by omega) i1 j0 (by omega)
        obtain ⟨c1, c2⟩ := nodes i (j + 1) i0 (by omega) (by omega) j1
        obtain ⟨d1, d2⟩ := nodes (i + 1) (j + 1) (by omega) i1 (by omega) j1
        simp only [Cell.read, a1, b1, c1, d1, a2, b2, c2, d2, reduceCtorEq, if_false, if_true, Option.map_some, Option.bind_eq_bind, Option.bind_some, Cell.first, Cell.second, dim, num_ofInt, one_lit,
          zero_mul, add_zero, mul_zero]
        rfl
      | Vertical =>
        rw [hk] at nodes
        obtain ⟨a1, a2, a3⟩ := nodes i j i0 (by omega) j0 (by omega)
        obtain ⟨b1, b2, b3⟩ := nodes (i + 1) j (by omega) i1 j0 (by omega)
        obtain ⟨c1, c2, c3⟩ := nodes i (j + 1) i0 (by omega) (by omega) j1
        obtain ⟨d1, d2, d3⟩ := nodes (i + 1) (j + 1) (by omega) i1 (by omega) j1
        simp only [Cell.read, a1, b1, c1, d1, a2, b2, c2, d2, a3, b3, c3, d3, if_true, Option.map_some, Option.bind_eq_bind, Option.bind_some, Cell.first, dim, num_ofInt, one_lit,
          zero_mul, add_zero, mul_zero]
        rfl
      | ThreeD =>
        rw [hk] at nodes
        have a1 := nodes i j i0 (by omega) j0 (by omega)
        have b1 := nodes (i + 1) j (by omega) i1 j0 (by omega)
        have c1 := nodes i (j + 1) i0 (by omega) (by omega) j1
        have d1 := nodes (i + 1) (j + 1) (by omega) i1 (by omega) j1
        simp only [Cell.read, a1, b1, c1, d1, reduceCtorEq, if_false, if_true, Option.bind_eq_bind, Option.bind_some, Cell.first, Cell.second, Cell.third, dim, num_ofInt, one_lit]
        rfl

/-- On a projected CRS every part of a model adds its own move times its own factor of time, whatever the other parts are. -/
theorem x4_sum (self : Evaluator ℝ) (x y z t : ℝ) (p : Pass) (d : Component ℝ × Slot ℝ → ℝ × ℝ × ℝ)
    (hg : self.geographic = false) (hh : self.horizontal_degree = false) (ha : self.addition = true)
    (hx : self.model.extent.minx ≤ x ∧ x ≤ self.model.extent.maxx) (hy : self.model.extent.miny ≤ y ∧ y ≤ self.model.extent.maxy)
    (t0 : self.model.time_extent.first.decimal_year ≤ t) (t1 : t ≤ self.model.time_extent.last.decimal_year)
    (parts : ∀ q ∈ self.model.components.zip self.slots, X4Moves false x y q.1 q.2 (d q)) :
    self.forward x y z t p = some #[x + ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).1).sum,
      y + ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).2.1).sum,
      z + ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).2.2).sum] :=
  x4_both self false x y z t p d hg hh ha (by simp) (by simpa [x4_box] using hx) (by simpa [x4_box] using hy) t0 t1 parts

/-- Lengths to the east and to the north as angles: by the radius of the parallel and by that of the meridian. -/
theorem x4_angles (a b es y E N : ℝ) (a0 : 0 < a) (es0 : 0 ≤ es) (es1 : es < 1) (hb : b ^ 2 = a ^ 2 * (1 - es)) (pole : Real.cos y ≠ 0) :
    east_north_to_lonlat (Real.cos y) E N a b es = (E / (a / √(1 - es * Real.sin y ^ 2) * Real.cos y), N / (a * (1 - es) / √(1 - es * Real.sin y ^ 2) ^ 3)) := by
  have w : 1 - es * (1 - Real.cos y * Real.cos y) = 1 - es * Real.sin y ^ 2 := by rw [← Real.sin_sq_add_cos_sq y]; ring
  have w0 : 0 < 1 - es * Real.sin y ^ 2 := by nlinarith [Real.sin_sq_le_one y, sq_nonneg (Real.sin y)]
  have q0 := Real.sqrt_pos.mpr w0
  have q2 := Real.sq_sqrt w0.le
  have es2 : 1 - es ≠ 0 := (sub_pos.mpr es1).ne'
  have bb : b * b = a ^ 2 * (1 - es) := by rw [← hb]; ring
  unfold east_north_to_lonlat
  simp only [one_lit, num_sub, num_mul, num_sqrt, num_div, w, bb]
  generalize √(1 - es * Real.sin y ^ 2) = r at *
  rw [← q2]
  have a1 := a0.ne'
  have r1 := q0.ne'
  refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp

/-- On a geographic CRS with offsets in metres, the usual case: the parts of a model are first added as lengths east, north and up, each with its own factor of
time, and the sum is turned once to angles, by the radius of the parallel and that of the meridian of the ellipsoid at the point. -/
theorem x4_sum_lonlat (self : Evaluator ℝ) (x y z t : ℝ) (p : Pass) (d : Component ℝ × Slot ℝ → ℝ × ℝ × ℝ)
    (hg : self.geographic = true) (hh : self.horizontal_degree = false) (ha : self.addition = true) (small : |x| ≤ 1e4)
    (a0 : 0 < self.a) (es0 : 0 ≤ self.es) (es1 : self.es < 1) (hb : self.b ^ 2 = self.a ^ 2 * (1 - self.es)) (pole : Real.cos y ≠ 0)
    (hx : self.model.extent.minx * (Real.pi / 180) ≤ x ∧ x ≤ self.model.extent.maxx * (Real.pi / 180)) (hy : self.model.extent.miny * (Real.pi / 180) ≤ y ∧ y ≤ self.model.extent.maxy * (Real.pi / 180))
    (t0 : self.model.time_extent.first.decimal_year ≤ t) (t1 : t ≤ self.model.time_extent.last.decimal_year)
    (parts : ∀ q ∈ self.model.components.zip self.slots, X4Moves true x y q.1 q.2 (d q)) :
    ∃ E N U nu rho : ℝ, E = ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).1).sum ∧
      N = ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).2.1).sum ∧
      U = ((self.model.components.zip self.slots).toList.map fun q => q.1.time_function.evaluate_at t * (d q).2.2).sum ∧
      nu = self.a / √(1 - self.es * Real.sin y ^ 2) ∧ rho = self.a * (1 - self.es) / √(1 - self.es * Real.sin y ^ 2) ^ 3 ∧
      self.forward x y z t p = some #[x + E / (nu * Real.cos y), y + N / rho, z + U] := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [x4_both self true x y z t p d hg hh ha (fun _ => small) (by simpa [x4_box] using hx) (by simpa [x4_box] using hy) t0 t1 parts]
  unfold x4_finish
  rw [if_pos rfl]
  rw [x4_angles _ _ _ _ _ _ a0 es0 es1 hb pole]

/-- The sheet of a field that is affine is this field. -/
theorem x4_sheet_affine (m a b X Y : ℝ) : x4_sheet (fun i j => m + i * a + j * b) X Y = m + X * a + Y * b := by
  unfold x4_sheet Int.fract
  push_cast
  ring

/-- A component whose grid holds, at each of its nodes, the value of the field `m + x u + y v` there, and holds every place of `D`, as its extent does. -/
def X4Plate (D : Set (ℝ × ℝ)) (c : Component ℝ) (s : Slot ℝ) (m u v : ℝ × ℝ × ℝ) : Prop :=
  s.bilinear = true ∧ ∃ set g, s.grid_set = some set ∧ (2 ≤ g.width ∧ g.width < 2147483647) ∧ (2 ≤ g.height ∧ g.height < 2147483647) ∧ g.res_x ≠ 0 ∧ g.res_y ≠ 0 ∧
    X4Nodes g c.displacement (fun i j => m + (g.min_x + i * g.res_x) • u + (g.min_y + j * g.res_y) • v) ∧
    ∀ w ∈ D, (c.extent.minx ≤ w.1 ∧ w.1 ≤ c.extent.maxx) ∧ (c.extent.miny ≤ w.2 ∧ w.2 ≤ c.extent.maxy) ∧ set.grid_at w.1 w.2 = some g ∧
      (0 ≤ (w.1 - g.min_x) / g.res_x ∧ (w.1 - g.min_x) / g.res_x ≤ g.width - 1) ∧ (0 ≤ (w.2 - g.min_y) / g.res_y ∧ (w.2 - g.min_y) / g.res_y ≤ g.height - 1)

theorem x4_plate_moves (D : Set (ℝ × ℝ)) (c : Component ℝ) (s : Slot ℝ) (m u v : ℝ × ℝ × ℝ) (h : X4Plate D c s m u v) (w : ℝ × ℝ) (hw : w ∈ D) : X4Moves false w.1 w.2 c s (m + w.1 • u + w.2 • v) := by
  obtain ⟨bl, set, g, hs, gw, gh, rx, ry, nodes, on⟩ := h
  obtain ⟨ex, ey, hg, gx, gy⟩ := on w hw
  have k := X4Moves.inside (geo := false) (x := w.1) (y := w.2) c s set g _ hs bl (by simpa [x4_box] using ex) (by simpa [x4_box] using ey) hg gw gh gx gy nodes
  have e : ∀ m u v : ℝ, x4_sheet (fun i j => m + (g.min_x + i * g.res_x) * u + (g.min_y + j * g.res_y) * v) ((w.1 - g.min_x) / g.res_x) ((w.2 - g.min_y) / g.res_y) = m + w.1 * u + w.2 * v := by
    intro m u v
    have := x4_sheet_affine (m + g.min_x * u + g.min_y * v) (g.res_x * u) (g.res_y * v) ((w.1 - g.min_x) / g.res_x) ((w.2 - g.min_y) / g.res_y)
    calc _ = x4_sheet (fun i j => (m + g.min_x * u + g.min_y * v) + i * (g.res_x * u) + j * (g.res_y * v)) ((w.1 - g.min_x) / g.res_x) ((w.2 - g.min_y) / g.res_y) := by
          congr 1; funext i j; ring
      _ = _ := by rw [this]; field_simp; ring
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e] at k
  exact k

/-- The sum over the parts of a model of a number each has, times its factor of time at `t`. -/
noncomputable def x4_total (e : Evaluator ℝ) (t : ℝ) (f : Component ℝ × Slot ℝ → ℝ) : ℝ := ((e.model.components.zip e.slots).toList.map fun q => q.1.time_function.evaluate_at t * f q).sum

theorem x4_total_line (e : Evaluator ℝ) (t : ℝ) (m u v : Component ℝ × Slot ℝ → ℝ) (x y : ℝ) :
    x4_total e t (fun q => m q + x * u q + y * v q) = x4_total e t m + x * x4_total e t u + y * x4_total e t v := by
  unfold x4_total
  generalize (e.model.components.zip e.slots).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem x4_turn (a b x y K r : ℝ) (h : |a| + |b| ≤ K) (hx : |x| ≤ r) (hy : |y| ≤ r) : |x * a + y * b| ≤ K * r := by
  have r0 : 0 ≤ r := (abs_nonneg x).trans hx
  calc |x * a + y * b| ≤ |x * a| + |y * b| := abs_add_le _ _
    _ = |x| * |a| + |y| * |b| := by rw [abs_mul, abs_mul]
    _ ≤ r * |a| + r * |b| := add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    _ = (|a| + |b|) * r := by ring
    _ ≤ K * r := mul_le_mul_of_nonneg_right h r0

/-- A whole model on a projected CRS, of any number of components, each a field `m + x u + y v` of the plane (a plate that moves, turns and stretches) with its
own function of time. When the sum of the turns and stretches is at most `K < 1`, and ten rounds are enough for the tolerances of the code, both ways answer
and the point comes back. Nothing is assumed of the iteration. -/
theorem x4_plates (self : Model ℝ) (c : Gen.engine.Coord ℝ) (m u v : Component ℝ × Slot ℝ → ℝ × ℝ × ℝ) (K M : ℝ) (h : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ))
    (eh : h = fun w => (x4_total self.evaluator c.t (fun q => (m q).1 + w.1 * (u q).1 + w.2 * (v q).1), x4_total self.evaluator c.t (fun q => (m q).2.1 + w.1 * (u q).2.1 + w.2 * (v q).2.1)))
    (eD : D = {w | ‖w - (c.x, c.y)‖ ≤ ‖h (c.x, c.y)‖})
    (hg : self.evaluator.geographic = false) (hh : self.evaluator.horizontal_degree = false) (ha : self.evaluator.addition = true)
    (t0 : self.evaluator.model.time_extent.first.decimal_year ≤ c.t) (t1 : c.t ≤ self.evaluator.model.time_extent.last.decimal_year)
    (ext : ∀ w ∈ D, (self.evaluator.model.extent.minx ≤ w.1 ∧ w.1 ≤ self.evaluator.model.extent.maxx) ∧ (self.evaluator.model.extent.miny ≤ w.2 ∧ w.2 ≤ self.evaluator.model.extent.maxy))
    (parts : ∀ q ∈ self.evaluator.model.components.zip self.evaluator.slots, X4Plate D q.1 q.2 (m q) (u q) (v q)) (K1 : K < 1)
    (kx : |x4_total self.evaluator c.t fun q => (u q).1| + |x4_total self.evaluator c.t fun q => (v q).1| ≤ K)
    (ky : |x4_total self.evaluator c.t fun q => (u q).2.1| + |x4_total self.evaluator c.t fun q => (v q).2.1| ≤ K)
    (kz : |x4_total self.evaluator c.t fun q => (u q).2.2| + |x4_total self.evaluator c.t fun q => (v q).2.2| ≤ M)
    (end1 : (1 + K) * (K ^ 9 * ‖h (c.x, c.y)‖) < 1e-12) (end2 : 2 * M * (K ^ 8 * ‖h (c.x, c.y)‖) < 1e-3) :
    ∃ q b : Gen.engine.Coord ℝ, self.forward c = .ok q ∧ self.inverse q = .ok b ∧ |b.x - c.x| ≤ K / (1 - K) * 1e-12 ∧ |b.y - c.y| ≤ K / (1 - K) * 1e-12 ∧
      |b.z - c.z| ≤ M / (1 - K) * 1e-12 ∧ b.t = c.t := by
  obtain ⟨up, eu⟩ : ∃ up : ℝ × ℝ → ℝ, up = fun w => x4_total self.evaluator c.t (fun q => (m q).2.2 + w.1 * (u q).2.2 + w.2 * (v q).2.2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans kx
  have M0 : 0 ≤ M := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans kz
  have run : ∀ (w : ℝ × ℝ) z p, w ∈ D → self.evaluator.forward w.1 w.2 z c.t p = some #[w.1 + (h w).1, w.2 + (h w).2, z + up w] := by
    intro w z p hw
    have := x4_sum self.evaluator w.1 w.2 z c.t p (fun q => m q + w.1 • u q + w.2 • v q) hg hh ha (ext w hw).1 (ext w hw).2 t0 t1 fun q hq => x4_plate_moves D _ _ _ _ _ (parts q hq) w hw
    rw [this, eh, eu]
    rfl
  have far : ∀ w : ℝ × ℝ, |w.1 - c.x| ≤ ‖w - (c.x, c.y)‖ ∧ |w.2 - c.y| ≤ ‖w - (c.x, c.y)‖ := fun w => ⟨norm_fst_le (w - (c.x, c.y)), norm_snd_le (w - (c.x, c.y))⟩
  have S : X4Smooth self.evaluator c.t (c.x, c.y) h up K M := by
    refine ⟨fun w z hw => run w z _ (by rw [eD]; exact hw), fun w _ => ?_, fun w _ => ?_, K0, K1, M0⟩
    · rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [eh]
        simp only [Prod.fst_sub, x4_total_line, Real.norm_eq_abs]
        rw [show ∀ s a b : ℝ, s + w.1 * a + w.2 * b - (s + c.x * a + c.y * b) = (w.1 - c.x) * a + (w.2 - c.y) * b by intros; ring]
        exact x4_turn _ _ _ _ _ _ kx (far w).1 (far w).2
      · rw [eh]
        simp only [Prod.snd_sub, x4_total_line, Real.norm_eq_abs]
        rw [show ∀ s a b : ℝ, s + w.1 * a + w.2 * b - (s + c.x * a + c.y * b) = (w.1 - c.x) * a + (w.2 - c.y) * b by intros; ring]
        exact x4_turn _ _ _ _ _ _ ky (far w).1 (far w).2
    · rw [eu]
      simp only [x4_total_line]
      rw [show ∀ s a b : ℝ, s + w.1 * a + w.2 * b - (s + c.x * a + c.y * b) = (w.1 - c.x) * a + (w.2 - c.y) * b by intros; ring]
      exact x4_turn _ _ _ _ _ _ kz (far w).1 (far w).2
  exact x4_there_and_back self c h up K M S (run (c.x, c.y) c.z _ (by rw [eD]; simp)) end1 end2

end ProjModel.X4Deform
