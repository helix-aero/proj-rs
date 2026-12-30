import ProjProofs.LemmasC
import ProjModel.Gen.projections.polyhedral.s01

/-! # The unfolded solid has the area of the sphere -/

namespace ProjModel.Gen.projections.polyhedral
open Real ProjModel.LotC

private noncomputable def q6X (v : Array (Array ℝ)) (i : Int) : ℝ := Rs.idx (Rs.idx v i) 0
private noncomputable def q6Y (v : Array (Array ℝ)) (i : Int) : ℝ := Rs.idx (Rs.idx v i) 1

private theorem q6_cyclic (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, f ((i + 1) % n) = ∑ i ∈ Finset.range n, f i := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.mod_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.1 hi; omega)]

private noncomputable def q6Cross (v : Array (Array ℝ)) (face : Array Int) : ℝ :=
  ∑ i ∈ Finset.range face.size,
    (q6X v (Rs.idx face (i : ℕ)) * q6Y v (Rs.idx face ((i + 1) % face.size : ℕ)) -
      q6Y v (Rs.idx face (i : ℕ)) * q6X v (Rs.idx face ((i + 1) % face.size : ℕ)))

private theorem q6_area (v : Array (Array ℝ)) (face : Array Int) :
    polygon_area v face = |q6Cross v face| * (1 / 2) := by
  unfold polygon_area
  dsimp only
  have L := range_inv 0 (Int.ofNat face.size) (by simp) (0.0 : ℝ)
    (fun slot area => (ForInStep.yield (area + (((Rs.idx (Rs.idx v (Rs.idx face slot)) (0 : Int)) *
        (Rs.idx (Rs.idx v (Rs.idx face (Int.tmod (slot + (1 : Int)) (Int.ofNat face.size)))) (1 : Int))) -
      ((Rs.idx (Rs.idx v (Rs.idx face slot)) (1 : Int)) *
        (Rs.idx (Rs.idx v (Rs.idx face (Int.tmod (slot + (1 : Int)) (Int.ofNat face.size)))) (0 : Int))))) : Id (ForInStep ℝ)))
    (fun k a => a = ∑ i ∈ Finset.range k.toNat,
      (q6X v (Rs.idx face (i : ℕ)) * q6Y v (Rs.idx face ((i + 1) % face.size : ℕ)) -
        q6Y v (Rs.idx face (i : ℕ)) * q6X v (Rs.idx face ((i + 1) % face.size : ℕ))))
    (fun a => a = q6Cross v face) (by simp [zero_lit]) (fun s h => by simpa [q6Cross] using h) (by
      rintro i s i0 i1 h
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le i0
      refine Or.inr ⟨_, rfl, ?_⟩
      rw [show ((n : ℤ) + 1).toNat = n + 1 by omega, Finset.sum_range_succ, h]
      rw [show ((n : ℤ)).toNat = n by omega]
      have hm : Int.tmod ((n : ℤ) + 1) (Int.ofNat face.size) = (((n + 1) % face.size : ℕ) : ℤ) := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; simp
      rw [hm]
      rfl)
  show |Id.run _| * (0.5 : ℝ) = _
  rw [show (0.5 : ℝ) = 1 / 2 by norm_num]
  exact congrArg (fun t => |t| * (1 / 2)) L

/-- Moving the net and scaling it multiplies every area by the square of the scale. -/
private theorem q6_cross_scale (v w : Array (Array ℝ)) (face : Array Int) (cx cy k : ℝ)
    (hx : ∀ j, q6X w (Rs.idx face j) = (q6X v (Rs.idx face j) - cx) * k)
    (hy : ∀ j, q6Y w (Rs.idx face j) = (q6Y v (Rs.idx face j) - cy) * k) :
    q6Cross w face = k ^ 2 * q6Cross v face := by
  unfold q6Cross
  simp only [hx, hy]
  have h1 := q6_cyclic face.size (fun i => q6X v (Rs.idx face (i : ℕ)))
  have h2 := q6_cyclic face.size (fun i => q6Y v (Rs.idx face (i : ℕ)))
  have e : ∀ i : ℕ, (q6X v (Rs.idx face (i : ℕ)) - cx) * k * ((q6Y v (Rs.idx face ((i + 1) % face.size : ℕ)) - cy) * k) -
      (q6Y v (Rs.idx face (i : ℕ)) - cy) * k * ((q6X v (Rs.idx face ((i + 1) % face.size : ℕ)) - cx) * k) =
      k ^ 2 * (q6X v (Rs.idx face (i : ℕ)) * q6Y v (Rs.idx face ((i + 1) % face.size : ℕ)) -
        q6Y v (Rs.idx face (i : ℕ)) * q6X v (Rs.idx face ((i + 1) % face.size : ℕ))) +
      k ^ 2 * cx * (q6Y v (Rs.idx face (i : ℕ)) - q6Y v (Rs.idx face ((i + 1) % face.size : ℕ))) -
      k ^ 2 * cy * (q6X v (Rs.idx face (i : ℕ)) - q6X v (Rs.idx face ((i + 1) % face.size : ℕ))) := by
    intro i; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-- The sum of the areas of the faces of a net. -/
noncomputable def q6NetArea (m : Mesh ℝ) : ℝ := (m.faces.toList.map (polygon_area m.verts)).sum

/-- Every corner of a face is one of the vertices. -/
private def q6Inside (v : Array (Array ℝ)) (faces : Array (Array Int)) : Prop :=
  ∀ i j : Int, 0 ≤ Rs.idx (Rs.idx faces i) j ∧ Rs.idx (Rs.idx faces i) j < max 1 (v.size : ℤ)

private theorem q6_total (v : Array (Array ℝ)) (faces : Array (Array Int)) :
    Id.run (forIn faces (0.0 : ℝ) fun face total => (ForInStep.yield (total + polygon_area v face) : Id (ForInStep ℝ))) =
      q6NetArea ⟨v, faces⟩ := by
  have key : ∀ (l : List (Array Int)) (a : ℝ),
      Id.run (forIn l a fun face total => (ForInStep.yield (total + polygon_area v face) : Id (ForInStep ℝ))) =
        a + (l.map (polygon_area v)).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons f l ih =>
      intro a
      rw [List.forIn_cons]
      show Id.run (forIn l (a + polygon_area v f) _) = _
      rw [ih, List.map_cons, List.sum_cons, add_assoc]
  rw [← Array.forIn_toList, key, zero_lit, zero_add]
  rfl

private theorem q6_rescale (v : Array (Array ℝ)) (c : Array ℝ) (k : ℝ) :
    let w := Id.run (forIn (Rs.rangeI 0 (Int.ofNat v.size)) v fun i s =>
      (ForInStep.yield (Rs.setIdx s i (scale (sub (Rs.idx s i) c) k)) : Id (ForInStep (Array (Array ℝ)))))
    w.size = v.size ∧ ∀ j : Int, 0 ≤ j → j < v.size → Rs.idx w j = scale (sub (Rs.idx v j) c) k := by
  refine range_inv 0 (Int.ofNat v.size) (by simp) v _
    (fun i s => s.size = v.size ∧ ∀ j : Int, 0 ≤ j → j < v.size →
      (j < i → Rs.idx s j = scale (sub (Rs.idx v j) c) k) ∧ (i ≤ j → Rs.idx s j = Rs.idx v j))
    (fun s => s.size = v.size ∧ ∀ j : Int, 0 ≤ j → j < v.size → Rs.idx s j = scale (sub (Rs.idx v j) c) k)
    ⟨rfl, fun j _ _ => ⟨fun h => by omega, fun _ => rfl⟩⟩
    (fun s hs => ⟨hs.1, fun j j0 j1 => (hs.2 j j0 j1).1 (by simpa using j1)⟩) ?_
  rintro i s i0 i1 ⟨h1, h2⟩
  have i1' : i < v.size := by simpa using i1
  refine Or.inr ⟨_, rfl, by rw [setIdx_size]; exact h1, fun j j0 j1 => ?_⟩
  rw [idx_setIdx s i j _ i0 j0 (by omega)]
  by_cases e : i = j
  · subst e
    rw [ite_eq_left rfl, (h2 i j0 j1).2 le_rfl]
    exact ⟨fun _ => rfl, fun h => by omega⟩
  · rw [ite_eq_right e]
    exact ⟨fun h => (h2 j j0 j1).1 (by omega), fun h => (h2 j j0 j1).2 (by omega)⟩

private theorem q6_scaled_area (v w : Array (Array ℝ)) (faces : Array (Array Int)) (c : Array ℝ) (k : ℝ)
    (hi : q6Inside v faces) (hs : w.size = v.size)
    (hw : ∀ j : Int, 0 ≤ j → j < v.size → Rs.idx w j = scale (sub (Rs.idx v j) c) k) :
    q6NetArea ⟨w, faces⟩ = k ^ 2 * q6NetArea ⟨v, faces⟩ := by
  unfold q6NetArea
  dsimp only
  by_cases hz : v.size = 0
  · have e1 : v = #[] := Array.eq_empty_of_size_eq_zero hz
    have e2 : w = #[] := Array.eq_empty_of_size_eq_zero (hs.trans hz)
    have z : ∀ f : Array Int, polygon_area (#[] : Array (Array ℝ)) f = 0 := by
      intro f
      have x0 : ∀ i, q6X (#[] : Array (Array ℝ)) i = q6X #[] 0 := by intro i; simp [q6X, Rs.idx]
      have y0 : ∀ i, q6Y (#[] : Array (Array ℝ)) i = q6Y #[] 0 := by intro i; simp [q6Y, Rs.idx]
      rw [q6_area]
      have : q6Cross #[] f = 0 := by
        unfold q6Cross
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [x0 (Rs.idx f (i : ℕ)), y0 (Rs.idx f (i : ℕ)), x0 (Rs.idx f ((i + 1) % f.size : ℕ)),
          y0 (Rs.idx f ((i + 1) % f.size : ℕ))]
        ring
      rw [this, abs_zero, zero_mul]
    rw [e1, e2, funext z]
    simp
  · rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun f hf => ?_
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
    have hf2 : faces.toList[n] = Rs.idx faces n := by
      have hn' : n < faces.size := by simpa using hn
      simp [Rs.idx, Array.getD, hn']
    rw [hf2]
    have c1 : ∀ j, q6X w (Rs.idx (Rs.idx faces n) j) = (q6X v (Rs.idx (Rs.idx faces n) j) - Rs.idx c 0) * k := by
      intro j
      have := hi n j
      unfold q6X
      rw [hw _ this.1 (by omega)]; rfl
    have c2 : ∀ j, q6Y w (Rs.idx (Rs.idx faces n) j) = (q6Y v (Rs.idx (Rs.idx faces n) j) - Rs.idx c 1) * k := by
      intro j
      have := hi n j
      unfold q6Y
      rw [hw _ this.1 (by omega)]; rfl
    rw [q6_area, q6_area, q6_cross_scale v w _ _ _ k c1 c2, abs_mul, abs_of_nonneg (sq_nonneg k)]
    ring

private theorem q6_set_or {β : Type} [Inhabited β] (a : Array β) (i j : Int) (x : β) :
    Rs.idx (Rs.setIdx a i x) j = x ∨ Rs.idx (Rs.setIdx a i x) j = Rs.idx a j := by
  simp only [Rs.idx, Rs.setIdx, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split
  · split
    · left; simp
    · next h1 h2 => right; rw [Array.getElem?_eq_none (by omega)]
  · right; rfl

private theorem q6_inside_set (v : Array (Array ℝ)) (faces : Array (Array Int)) (c slot x : Int) (h : q6Inside v faces)
    (h0 : 0 ≤ x) (h1 : x < max 1 (v.size : ℤ)) :
    q6Inside v (Rs.setIdx faces c (Rs.setIdx (Rs.idx faces c) slot x)) := by
  intro i j
  rcases q6_set_or faces c i (Rs.setIdx (Rs.idx faces c) slot x) with e | e
  · rw [e]
    rcases q6_set_or (Rs.idx faces c) slot j x with e2 | e2
    · rw [e2]; exact ⟨h0, h1⟩
    · rw [e2]; exact h c j
  · rw [e]; exact h i j

private theorem q6_inside_push (v : Array (Array ℝ)) (faces : Array (Array Int)) (x : Array ℝ) (h : q6Inside v faces) :
    q6Inside (v.push x) faces := by
  intro i j
  have := h i j
  rw [Array.size_push]
  omega

private theorem q6_inside_new (v : Array (Array ℝ)) (faces : Array (Array Int)) (c slot : Int) (x : Array ℝ)
    (h : q6Inside v faces) :
    q6Inside (v.push x) (Rs.setIdx faces c (Rs.setIdx (Rs.idx faces c) slot (Int.ofNat v.size))) := by
  refine q6_inside_set _ _ c slot _ (q6_inside_push v faces x h) (by simp) ?_
  rw [Array.size_push]
  show (v.size : ℤ) < _
  omega

private theorem q6_zeros (v : Array (Array ℝ)) (n m : ℕ) : q6Inside v (Array.replicate n (Array.replicate m 0)) := by
  intro i j
  have e : Rs.idx (Rs.idx (Array.replicate n (Array.replicate m (0 : Int))) i) j = 0 := by
    simp only [Rs.idx, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split
    · simp only [Option.getD_some, Array.getElem?_replicate]
      split <;> rfl
    · rfl
  rw [e]; omega

private theorem q6_while {σ ε : Type} (n : ℕ) (init r : σ) (f : ℕ → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (h0 : P init) (step : ∀ i s t, P s → f i s = .ok t → (match t with | .done s' => P s' | .yield s' => P s'))
    (hr : forIn [0:n] init f = .ok r) : P r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
  exact list_inv_e _ init r f (fun _ s => P s) P h0 (fun s h => h) (fun i _ s t hs hf => step _ s t hs hf) hr

private theorem q6_pure_loop {ι σ ε : Type} (l : Array ι) (s : σ) (g : ι → σ → σ) :
    forIn (m := Except ε) l s (fun a t => pure (.yield (g a t))) =
      .ok (Id.run (forIn l s fun a t => (ForInStep.yield (g a t) : Id (ForInStep σ)))) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    exact ih (g a s)

/-- A net that is accepted, for whatever solid and tree of faces, has been given the area of the unit sphere: its faces
have `4π` together, unless the net is flat and has no area at all. -/
theorem q6_unfold_area (poly : Mesh ℝ) (parents : Array Int) (up : Array ℝ) (net : Mesh ℝ)
    (h : unfold poly parents up = .ok net) : q6NetArea net = 4 * π ∨ q6NetArea net = 0 := by
  have close : ∀ (v : Array (Array ℝ)) (faces : Array (Array Int)) (c : Array ℝ), q6Inside v faces →
      net = ⟨Id.run (forIn (Rs.rangeI 0 (Int.ofNat v.size)) v fun i s =>
        (ForInStep.yield (Rs.setIdx s i (scale (sub (Rs.idx s i) c)
          (Num.sqrt ((4.0 * Num.pi) / Id.run (forIn faces (0.0 : ℝ) fun face total =>
            (ForInStep.yield (total + polygon_area v face) : Id (ForInStep ℝ))))))) :
              Id (ForInStep (Array (Array ℝ))))), faces⟩ →
      q6NetArea net = 4 * π ∨ q6NetArea net = 0 := by
    intro v faces c hi hn
    rw [q6_total] at hn
    have R := q6_rescale v c (Num.sqrt ((4.0 * Num.pi) / q6NetArea ⟨v, faces⟩))
    rw [hn, q6_scaled_area v _ faces c _ hi R.1 R.2]
    have pos : 0 ≤ q6NetArea ⟨v, faces⟩ := by
      unfold q6NetArea
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx
      rw [q6_area]; positivity
    have e4 : (4.0 * Num.pi : ℝ) = 4 * π := by show (4.0 : ℝ) * π = _; norm_num
    rw [e4]
    show √(4 * π / _) ^ 2 * _ = _ ∨ _
    rw [Real.sq_sqrt (by have := pi_pos; positivity)]
    by_cases z : q6NetArea ⟨v, faces⟩ = 0
    · right; rw [z, mul_zero]
    · left; field_simp
  unfold unfold at h
  dsimp only at h
  split at h
  · next root hroot =>
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    have I0 : q6Inside u.1 u.2 := by
      refine range_inv_e 0 _ ?_ _ u _ (fun _ s => q6Inside s.1 s.2) (fun s => q6Inside s.1 s.2) (q6_zeros _ _ _)
        (fun s h => h) ?_ hu
      · cases Rs.getO poly.faces 0 <;> simp
      · intro i s t _ _ hs hf
        cases hf
        exact q6_inside_new _ _ _ _ _ hs
    obtain ⟨id, -, h⟩ := bind_eq_ok h
    obtain ⟨queue, -, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    have I1 : q6Inside m.1 m.2.1 := by
      refine q6_while _ _ m _ (fun s => q6Inside s.1 s.2.1) I0 ?_ hm
      intro i s t hs hf
      split at hf
      · cases hf; exact hs
      · obtain ⟨par, -, hf⟩ := bind_eq_ok hf
        obtain ⟨shared, -, hf⟩ := bind_eq_ok hf
        split at hf
        · cases hf
        · obtain ⟨g, hg, hf⟩ := bind_eq_ok hf
          have I2 : q6Inside g.1 g.2 := by
            refine (range_inv_e 0 _ ?_ _ g _
              (fun _ (s' : Array (Array ℝ) × Array (Array Int)) => q6Inside s'.1 s'.2 ∧ s.1.size ≤ s'.1.size)
              (fun s' => q6Inside s'.1 s'.2 ∧ s.1.size ≤ s'.1.size) ⟨hs, le_rfl⟩ (fun s h => h) ?_ hg).1
            · cases Rs.getO poly.faces 0 <;> simp
            · intro j s' t' _ _ hs' hf'
              have grow : ∀ a b : Int, Rs.idx (Rs.idx s.2.1 a) b < max 1 (s'.1.size : ℤ) := by
                intro a b
                have := (hs a b).2
                have := hs'.2
                omega
              split at hf'
              · cases hf'
                exact ⟨q6_inside_set _ _ _ _ _ hs'.1 (hs _ _).1 (grow _ _), hs'.2⟩
              · split at hf'
                · cases hf'
                  exact ⟨q6_inside_set _ _ _ _ _ hs'.1 (hs _ _).1 (grow _ _), hs'.2⟩
                · cases hf'
                  refine ⟨q6_inside_new _ _ _ _ _ hs'.1, ?_⟩
                  dsimp only
                  rw [Array.size_push]; have := hs'.2; omega
          obtain ⟨cid, -, hf⟩ := bind_eq_ok hf
          obtain ⟨q2, -, hf⟩ := bind_eq_ok hf
          cases hf
          exact I2
    obtain ⟨tot, ht, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    have ht := (q6_pure_loop _ _ (fun face total => total + polygon_area m.1 face)).symm.trans ht
    cases ht
    have hw := (q6_pure_loop _ _ (fun i s => Rs.setIdx s i (scale (sub (Rs.idx s i) _) _))).symm.trans hw
    cases hw
    cases h
    exact close _ _ _ I1 rfl
  · cases h

/-- A net without a root, that is without a face that hangs from no other, is refused by the name of its option. -/
theorem q6_unfold_no_root (poly : Mesh ℝ) (parents : Array Int) (up : Array ℝ) (h : ∀ p ∈ parents, p ≠ 0) :
    unfold poly parents up = .error (.IllegalValue "net") := by
  have e : parents.findIdx? (fun parent : Int => decide (parent = 0)) = none := by
    rw [Array.findIdx?_eq_none_iff]
    intro p hp
    simpa using h p hp
  unfold unfold
  dsimp only
  rw [e]
  rfl

/-- A solid that cannot be unfolded is not assembled: the refusal is the one of its net. -/
theorem q6_assemble_refused (p : engine.Params) (fr : engine.Frame ℝ) (spec : Spec ℝ) (e : engine.CreateError)
    (h : unfold spec.mesh spec.parents (orient_up spec.orient_lat spec.azi) = .error e) :
    assemble p fr spec = .error e := by
  unfold assemble
  dsimp only
  rw [h]
  rfl

end ProjModel.Gen.projections.polyhedral
