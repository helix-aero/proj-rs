import ProjProofs.Reals
import ProjModel.Gen.iso19111.pipeline.s01

/-! # The small tests and edits of the PROJ string optimizer -/

namespace ProjModel.M8PipeSmall

open ProjModel Gen.iso19111.pipeline

variable {α : Type} [Num α]

theorem one_of_size {β : Type} (a : Array β) (h : a.size = 1) : ∃ x, a = #[x] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x], _ => exact ⟨x, rfl⟩

theorem two_of_size {β : Type} (a : Array β) (h : a.size = 2) : ∃ x y, a = #[x, y] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem four_of_size {β : Type} (a : Array β) (h : a.size = 4) : ∃ x y z t, a = #[x, y, z, t] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x, y, z, t], _ => exact ⟨x, y, z, t, rfl⟩

theorem size_int {β : Type} (a : Array β) (n : ℕ) : Int.ofNat a.size = (n : ℤ) ↔ a.size = n := by
  constructor
  · intro h; exact Int.ofNat.inj h
  · intro h; rw [h]; rfl

/-- `is` asks for the key and the value, `keyed` for the key alone. -/
theorem m8_param_is (p : Param) (k v : String) :
    (Param.is (α := α) p k v = true ↔ p = { key := k, value := v })
      ∧ (Param.keyed (α := α) p k = true ↔ p.key = k) := by
  obtain ⟨a, b⟩ := p
  constructor
  · unfold Param.is; simp
  · unfold Param.keyed; simp

/-- A unit conversion does nothing exactly when it is `xy_in=u xy_out=u`. -/
theorem m8_identity_unitconvert (s : Step) :
    identity_unitconvert (α := α) s = true ↔
      ∃ u, s = { name := "unitconvert", inverted := s.inverted, params := #[⟨"xy_in", u⟩, ⟨"xy_out", u⟩] } := by
  obtain ⟨n, i, ps⟩ := s
  constructor
  · intro h
    unfold identity_unitconvert Param.keyed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨⟨k, u⟩, ⟨k', u'⟩, rfl⟩ := two_of_size ps ((size_int ps 2).1 h2)
    change k = _ at h3; change k' = _ at h4; change u = u' at h5
    subst h1 h3 h4 h5; exact ⟨u, rfl⟩
  · rintro ⟨u, h⟩
    simp only [Step.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp [identity_unitconvert, Param.keyed, Rs.idx]

/-- `is_order` recognises the axis swap whose one parameter is this order. -/
theorem m8_is_order (s : Step) (o : String) :
    is_order (α := α) s o = true ↔ s = { name := "axisswap", inverted := s.inverted, params := #[⟨"order", o⟩] } := by
  obtain ⟨n, i, ps⟩ := s
  constructor
  · intro h
    unfold is_order Param.is at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    obtain ⟨⟨k, u⟩, rfl⟩ := one_of_size ps ((size_int ps 1).1 h2)
    change k = _ at h3; change u = _ at h4
    subst h1 h3 h4; rfl
  · intro h
    simp only [Step.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp [is_order, Param.is, Rs.idx]

/-- The two rules about `+proj=set +v_4`: the epoch set twice, the second time in one direction only, and the mirror
rule. Both ask for the same epoch text. -/
theorem m8_epoch_rules (p c : Step) :
    (epoch_then_omit_fwd (α := α) p c = true ↔
      ∃ t, p.params = #[⟨"v_4", t⟩] ∧ c.params = #[⟨"v_4", t⟩, ⟨"omit_fwd", ""⟩])
    ∧ (omit_inv_then_epoch (α := α) p c = true ↔
      ∃ t, p.params = #[⟨"v_4", t⟩, ⟨"omit_inv", ""⟩] ∧ c.params = #[⟨"v_4", t⟩]) := by
  obtain ⟨n, i, ps⟩ := p
  obtain ⟨m, j, cs⟩ := c
  constructor
  · constructor
    · intro h
      unfold epoch_then_omit_fwd Param.is Param.keyed at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩, h7⟩ := h
      obtain ⟨⟨k, u⟩, rfl⟩ := one_of_size ps ((size_int ps 1).1 h1)
      obtain ⟨⟨a, b⟩, ⟨a', b'⟩, rfl⟩ := two_of_size cs ((size_int cs 2).1 h2)
      change k = _ at h3; change a = _ at h4; change a' = _ at h5; change b' = _ at h6; change u = b at h7
      subst h3 h4 h5 h6 h7; exact ⟨u, rfl, rfl⟩
    · rintro ⟨t, h1, h2⟩
      change ps = _ at h1; change cs = _ at h2; subst h1 h2
      simp [epoch_then_omit_fwd, Param.is, Param.keyed, Rs.idx]
  · constructor
    · intro h
      unfold omit_inv_then_epoch Param.is Param.keyed at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩, h7⟩ := h
      obtain ⟨⟨a, b⟩, ⟨a', b'⟩, rfl⟩ := two_of_size ps ((size_int ps 2).1 h1)
      obtain ⟨⟨k, u⟩, rfl⟩ := one_of_size cs ((size_int cs 1).1 h2)
      change a = _ at h3; change k = _ at h4; change a' = _ at h5; change b' = _ at h6; change b = u at h7
      subst h3 h4 h5 h6 h7; exact ⟨b, rfl, rfl⟩
    · rintro ⟨t, h1, h2⟩
      change ps = _ at h1; change cs = _ at h2; subst h1 h2
      simp [omit_inv_then_epoch, Param.is, Param.keyed, Rs.idx]

/-- `xy_pair_cancels`: `in=a out=b` meets `in=b out=a`, and nothing else. -/
theorem m8_xy_pair_cancels (p c : Step) (k l : String) :
    xy_pair_cancels (α := α) p c k l = true ↔
      ∃ a b, p.params = #[⟨k, a⟩, ⟨l, b⟩] ∧ c.params = #[⟨k, b⟩, ⟨l, a⟩] := by
  obtain ⟨n, i, ps⟩ := p
  obtain ⟨m, j, cs⟩ := c
  constructor
  · intro h
    unfold xy_pair_cancels Param.keyed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨⟨a, b⟩, ⟨a', b'⟩, rfl⟩ := two_of_size ps ((size_int ps 2).1 h1)
    obtain ⟨⟨d, e⟩, ⟨d', e'⟩, rfl⟩ := two_of_size cs ((size_int cs 2).1 h2)
    change d = _ at h3; change a = _ at h4; change d' = _ at h5; change a' = _ at h6
    change e = b' at h7; change e' = b at h8
    subst h3 h4 h5 h6 h7 h8; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨a, b, h1, h2⟩
    change ps = _ at h1; change cs = _ at h2; subst h1 h2
    simp [xy_pair_cancels, Param.keyed, Rs.idx]

theorem m8_xy_pair_cancels_symm (p c : Step) (k l : String) :
    xy_pair_cancels (α := α) p c k l = xy_pair_cancels (α := α) c p k l := by
  rw [Bool.eq_iff_iff, m8_xy_pair_cancels, m8_xy_pair_cancels]
  exact ⟨fun ⟨a, b, h, g⟩ => ⟨b, a, g, h⟩, fun ⟨a, b, h, g⟩ => ⟨b, a, g, h⟩⟩

/-- `xyz_pair_cancels`, on steps with four parameters: the units in of the one are the units out of the other. -/
theorem m8_xyz_pair_cancels (p c : Step) (hp : p.params.size = 4) (hc : c.params.size = 4) :
    xyz_pair_cancels (α := α) p c = true ↔
      ∃ a b d e, p.params = #[⟨"xy_in", a⟩, ⟨"z_in", b⟩, ⟨"xy_out", d⟩, ⟨"z_out", e⟩]
        ∧ c.params = #[⟨"xy_in", d⟩, ⟨"z_in", e⟩, ⟨"xy_out", a⟩, ⟨"z_out", b⟩] := by
  obtain ⟨n, i, ps⟩ := p
  obtain ⟨m, j, cs⟩ := c
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, rfl⟩ := four_of_size ps hp
  obtain ⟨⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩, ⟨d4, e4⟩, rfl⟩ := four_of_size cs hc
  simp only [xyz_pair_cancels, Param.keyed, Rs.idx, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    simp at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨_, _, _, _, rfl, rfl⟩
  · rintro ⟨a, b, d, e, h1, h2⟩
    simp at h1 h2
    simp [h1, h2]

/-- The four keys of a unit conversion of the plane and the height, in their order. -/
theorem m8_unitconvert_xyz_keys (ps : Array Param) (h : ps.size = 4) :
    unitconvert_xyz_keys (α := α) ps = true ↔ ps.map (·.key) = #["xy_in", "z_in", "xy_out", "z_out"] := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, rfl⟩ := four_of_size ps h
  simp [unitconvert_xyz_keys, Param.keyed, Rs.idx, and_assoc]

/-- `same_params` is equality of the two parameter lists, order included. -/
theorem m8_same_params (p c : Step) : same_params (α := α) p c = true ↔ p.params = c.params := by
  obtain ⟨n, i, ⟨ps⟩⟩ := p
  obtain ⟨m, j, ⟨cs⟩⟩ := c
  simp only [same_params, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, g⟩
    have h : ps.length = cs.length := Int.ofNat.inj h
    congr 1
    apply List.ext_getElem h
    intro k h1 h2
    have := Array.all_eq_true.1 g k (by simp; omega)
    simpa using this
  · intro h
    have h : ps = cs := by simpa using h
    subst h
    refine ⟨rfl, ?_⟩
    rw [Array.all_eq_true]; intro k hk; simp

/-- Steps with the same parameters have the same keys. -/
theorem m8_same_keys (p c : Step) (h : p.params = c.params) : same_keys (α := α) p c = true := by
  simp only [same_keys, h, decide_true, Bool.true_and, Array.all_eq_true]
  intro i hi
  rw [Array.any_eq_true]
  exact ⟨i, hi, by simp [Param.keyed]⟩

/-- Two steps with other numbers of parameters are never said to have the same keys or the same parameters. -/
theorem m8_same_keys_size (p c : Step) (h : p.params.size ≠ c.params.size) : same_keys (α := α) p c = false := by
  unfold same_keys
  rw [decide_eq_false (by intro g; exact h (Int.ofNat.inj g))]; rfl

theorem m8_one_param (p c : Step) :
    one_param_same_key (α := α) p c = one_param_same_key (α := α) c p
      ∧ (one_param_same_key (α := α) p c = true → one_param_only (α := α) p = true ∧ one_param_only (α := α) c = true) := by
  constructor
  · unfold one_param_same_key
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨b, a⟩, c.symm⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨b, a⟩, c.symm⟩⟩
  · unfold one_param_same_key one_param_only
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => h.1

/-- The index the optimizer goes back to is never the first step, and never further than one step back. -/
theorem m8_back_up (i : ℤ) (h : i ≤ 2 ^ 64) :
    back_up (α := α) i = if 2 ≤ i then i - 1 else 1 := by
  unfold back_up Rs.imax Rs.imin; split <;> omega

/-- `delete_pair` takes the two steps at `prev` and `prev + 1` out and leaves the others in order. -/
theorem m8_delete_pair (a b : List Step) (x y : Step) :
    (delete_pair (α := α) (a ++ x :: y :: b).toArray a.length).2 = (a ++ b).toArray
      ∧ (delete_pair (α := α) (a ++ x :: y :: b).toArray a.length).1 = back_up (α := α) a.length := by
  refine ⟨?_, rfl⟩
  change Rs.slice _ 0 (a.length : ℤ) ++ Rs.slice _ (((a.length : ℤ) + 1) + 1) _ = _
  have e : (((a.length : ℤ) + 1) + 1).toNat = a.length + 2 := by omega
  unfold Rs.slice
  rw [e]
  apply Array.ext'
  have n : (Int.ofNat (a ++ x :: y :: b).toArray.size).toNat = a.length + 2 + b.length := by simp; omega
  rw [n]
  simp [List.drop_append, List.drop_eq_nil_of_le (show a.length ≤ a.length + 2 by omega)]

/-- `merge_into_cur` puts one step in the place of two: the second, with the merged parameters. -/
theorem m8_merge_into_cur (a b : List Step) (x y : Step) (m : Array Param) :
    (merge_into_cur (α := α) (a ++ x :: y :: b).toArray a.length m).2 = (a ++ { y with params := m } :: b).toArray := by
  have e : ((a.length : ℤ) + 1).toNat = a.length + 1 := by omega
  have g : Rs.idx (a ++ x :: y :: b).toArray ((a.length : ℤ) + 1) = y := by
    unfold Rs.idx; rw [e]; simp
  change (Rs.setIdx (a ++ x :: y :: b).toArray ((a.length : ℤ) + 1) ({ (Rs.idx (a ++ x :: y :: b).toArray ((a.length : ℤ) + 1) : Step) with params := m } : Step)).eraseIdxIfInBounds _ = _
  rw [g]
  unfold Rs.setIdx
  rw [e]
  apply Array.ext'
  simp [Array.eraseIdxIfInBounds, List.eraseIdx_append]

/-- `keep_z_only`: with the same unit in and out both steps go; otherwise one conversion of the height is left. -/
theorem m8_keep_z_only (a b : List Step) (x y : Step) (u v : String) :
    (keep_z_only (α := α) (a ++ x :: y :: b).toArray a.length u v).2 =
      if u = v then (a ++ b).toArray
      else (a ++ { y with params := #[⟨"z_in", u⟩, ⟨"z_out", v⟩] } :: b).toArray := by
  unfold keep_z_only
  split
  · exact (m8_delete_pair a b x y).1
  · exact m8_merge_into_cur a b x y _

/-- What `zero_helmert` removes shifts by nothing: three or eight parameters, the first three are zero. -/
theorem m8_zero_helmert (ps : Array Param) (h : zero_helmert (α := α) ps = true) :
    (ps.size = 3 ∨ ps.size = 8) ∧ Rs.idx ps 0 = ⟨"x", "0"⟩ ∧ Rs.idx ps 1 = ⟨"y", "0"⟩ ∧ Rs.idx ps 2 = ⟨"z", "0"⟩
      ∧ (ps.size = 8 → Rs.idx ps 3 = ⟨"rx", "0"⟩ ∧ Rs.idx ps 4 = ⟨"ry", "0"⟩ ∧ Rs.idx ps 5 = ⟨"rz", "0"⟩
        ∧ Rs.idx ps 6 = ⟨"s", "0"⟩) := by
  unfold zero_helmert at h
  by_cases g : (Int.ofNat ps.size ≠ 3) ∧ (Int.ofNat ps.size ≠ 8)
  · rw [ite_eq_left g] at h; exact absurd h Bool.false_ne_true
  · have h' : (((Param.is (α := α) (Rs.idx ps 0) "x" "0") && (Param.is (α := α) (Rs.idx ps 1) "y" "0")) && (Param.is (α := α) (Rs.idx ps 2) "z" "0")) && ((decide (Int.ofNat ps.size = (3 : Int))) || (((((Param.is (α := α) (Rs.idx ps 3) "rx" "0") && (Param.is (α := α) (Rs.idx ps 4) "ry" "0")) && (Param.is (α := α) (Rs.idx ps 5) "rz" "0")) && (Param.is (α := α) (Rs.idx ps 6) "s" "0")) && (Param.keyed (α := α) (Rs.idx ps 7) "convention"))) = true := by
      rw [ite_eq_right g] at h; exact h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, (m8_param_is _ _ _).1] at h'
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h'
    have s3 := size_int ps 3
    have s8 := size_int ps 8
    push_cast at s3 s8
    refine ⟨?_, a, b, c, ?_⟩
    · rw [← s3, ← s8]; tauto
    · intro e
      rcases d with d | ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, -⟩
      · rw [s3] at d; omega
      · exact ⟨d1, d2, d3, d4⟩

/-- A step needs `+proj=pipeline` around it exactly when it is inverted or is skipped in one direction. -/
theorem m8_needs_pipeline (s : Step) :
    needs_pipeline (α := α) s = false ↔ s.inverted = false ∧ ∀ p ∈ s.params, p.key ≠ "omit_fwd" ∧ p.key ≠ "omit_inv" := by
  unfold needs_pipeline Param.keyed
  rw [Bool.or_eq_false_iff, Array.any_eq_false']
  simp

/-- The flags of a step written from a pattern have no value, and `push` and `pop` of coordinates need no pipeline. -/
theorem m8_pattern_step (n : String) (ks : Array String) :
    (pattern_step (α := α) n ks).params = ks.map (fun k => flag (α := α) k)
      ∧ (∀ p ∈ (pattern_step (α := α) n ks).params, p.value = "")
      ∧ ((∀ k ∈ ks, k ≠ "omit_fwd" ∧ k ≠ "omit_inv") → needs_pipeline (α := α) (pattern_step (α := α) n ks) = false) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro p hp
    simp only [pattern_step, Array.mem_map] at hp
    obtain ⟨k, -, rfl⟩ := hp; rfl
  · intro h
    rw [m8_needs_pipeline]
    refine ⟨rfl, ?_⟩
    intro p hp
    simp only [pattern_step, Array.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp; exact h k hk

/-- Two Helmert steps run in opposite directions with the same convention are never taken for inverse of each other. -/
theorem m8_rotations_same_convention (p c : Step) (v : String) (h : ⟨"convention", v⟩ ∈ p.params)
    (g : (c.params.find? (fun o => Param.keyed (α := α) o "convention")) = some ⟨"convention", v⟩) :
    rotations_cancel_opposite_direction (α := α) p c = false := by
  unfold rotations_cancel_opposite_direction
  rw [Array.all_eq_false']
  refine ⟨_, h, ?_⟩
  simp [g]

end ProjModel.M8PipeSmall
