import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s01

/-! # A triangulation whose target is an affine image of its source: the whole model is that map -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Tin

open Gen.projections.models.tinshift LotC

theorem x4_weights (tin : Tin ℝ) (T : Array ℤ) (cx cy : ℤ) (x y l1 l2 l3 : ℝ) (inside : Bool)
    (h : barycentric tin T cx cy x y inside = some (l1, l2, l3)) :
    l1 + l2 + l3 = 1 ∧
    tin.vertex (Rs.idx T 0) cx * l1 + tin.vertex (Rs.idx T 1) cx * l2 + tin.vertex (Rs.idx T 2) cx * l3 = x ∧
    tin.vertex (Rs.idx T 0) cy * l1 + tin.vertex (Rs.idx T 1) cy * l2 + tin.vertex (Rs.idx T 2) cy * l3 = y ∧
    (inside = true → -1.0e-10 ≤ l1 ∧ -1.0e-10 ≤ l2 ∧ -1.0e-10 ≤ l3) := by
  simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit, one_lit, EPS] at h
  split_ifs at h with h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
  generalize tin.vertex (Rs.idx T 0) cx = x1 at *
  generalize tin.vertex (Rs.idx T 1) cx = x2 at *
  generalize tin.vertex (Rs.idx T 2) cx = x3 at *
  generalize tin.vertex (Rs.idx T 0) cy = y1 at *
  generalize tin.vertex (Rs.idx T 1) cy = y2 at *
  generalize tin.vertex (Rs.idx T 2) cy = y3 at *
  have hd : (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h1; exact h1 (by norm_num)
  generalize hD : (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3) = D at *
  refine ⟨by ring, ?_, ?_, ?_⟩
  · field_simp; rw [← hD]; ring
  · field_simp; rw [← hD]; ring
  · intro hi
    have := not_not.mp (fun k => h2 ⟨hi, k⟩)
    exact ⟨this.1.1.1.1, this.1.1.2, this.2⟩

theorem x4_kept {σ τ : Type} (P : σ → Prop) (f : τ → σ → Option (ForInStep σ)) : ∀ (l : List τ) (s r : σ), P s →
    (∀ a ∈ l, ∀ s, P s → ∀ q, f a s = some q → P q.value) → forIn l s f = some r → P r := by
  intro l
  induction l with
  | nil => intro s r hs _ h; cases h; exact hs
  | cons a l ih =>
    intro s r hs hf h
    rw [List.forIn_cons] at h
    cases hq : f a s with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      have hp := hf a List.mem_cons_self s hs q hq
      cases q with
      | done b => cases h; exact hp
      | yield b => exact ih b r hp (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h

/-- The column of the abscissa in the corners that a search looks at. -/
def x4_from (tin : Tin ℝ) (forward : Bool) : ℤ := if tin.horizontal = true ∧ ¬ (forward = true) then 2 else 0

/-- Whatever triangle the search answers, by the test of the inside or by the nearest side or centre, it is one of the file, and the weights
are those of the point in it; without fallback no weight is under `-1e-10`. -/
theorem x4_search (tin : Tin ℝ) (x y : ℝ) (forward : Bool) (l1 l2 l3 : ℝ) (T : Array ℤ) (h : find_triangle tin x y forward = some (l1, l2, l3, T)) :
    T ∈ tin.triangles ∧ ∃ inside, barycentric tin T (x4_from tin forward) (x4_from tin forward + 1) x y inside = some (l1, l2, l3) ∧ (tin.fallback = .None → inside = true) := by
  have cy : (if tin.horizontal = true ∧ ¬ (forward = true) then (3 : ℤ) else 1) = x4_from tin forward + 1 := by unfold x4_from; split_ifs <;> rfl
  have cx : (if tin.horizontal = true ∧ ¬ (forward = true) then (2 : ℤ) else 0) = x4_from tin forward := rfl
  unfold find_triangle at h
  simp only [cx, cy, ← Array.forIn_toList] at h
  generalize x4_from tin forward = c at *
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, h1, h⟩ := h
  have k1 := x4_kept (fun r : Option (ℝ × ℝ × ℝ × Array ℤ) × Unit => ∀ l1 l2 l3 T, r.1 = some (l1, l2, l3, T) → T ∈ tin.triangles ∧ barycentric tin T c (c + 1) x y true = some (l1, l2, l3)) _ _ _ r
    (by intro _ _ _ _ h; cases h) (by
      intro U hU s hs q hq
      split at hq
      · rename_i m1 m2 m3 hb
        cases hq
        intro l1 l2 l3 T e
        cases e
        exact ⟨Array.mem_toList_iff.mp hU, hb⟩
      · cases hq
        intro _ _ _ _ e; cases e) h1
  obtain ⟨r1, r2⟩ := r
  cases r1 with
  | some q =>
    obtain ⟨m1, m2, m3, U⟩ := q
    cases h
    exact ⟨(k1 _ _ _ _ rfl).1, true, (k1 _ _ _ _ rfl).2, fun _ => rfl⟩
  | none =>
    dsimp only at h
    split_ifs at h with fb
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, h2, h⟩ := h
    have k2 := x4_kept (fun r : ℝ × Option (Array ℤ) => ∀ T, r.2 = some T → T ∈ tin.triangles) _ _ _ r (by intro _ h; cases h) (by
      intro U hU s hs q hq
      have hU := Array.mem_toList_iff.mp hU
      repeat' split at hq
      all_goals cases hq
      all_goals first | exact hs | (intro T e; cases e; exact hU)) h2
    obtain ⟨r1, r2⟩ := r
    cases r2 with
    | none => cases h
    | some U =>
      rw [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨m1, m2, m3⟩, h3, h⟩ := h
      cases h
      exact ⟨k2 _ rfl, false, h3, fun e => absurd e fb⟩

/-- A field of the plane: `a + b x + c y`. -/
structure X4Plane where
  a : ℝ
  b : ℝ
  c : ℝ

def X4Plane.at (p : X4Plane) (x y : ℝ) : ℝ := p.a + p.b * x + p.c * y

/-- Every corner used by a triangle of the file has as targets the values of `px` and `py` at its source, and as vertical offset the value of `pz`. -/
structure X4Affine (tin : Tin ℝ) (px py pz : X4Plane) : Prop where
  flat : tin.horizontal = true
  corner : ∀ T ∈ tin.triangles, ∀ k : ℤ, 0 ≤ k ∧ k < 3 → tin.vertex (Rs.idx T k) 2 = px.at (tin.vertex (Rs.idx T k) 0) (tin.vertex (Rs.idx T k) 1) ∧
    tin.vertex (Rs.idx T k) 3 = py.at (tin.vertex (Rs.idx T k) 0) (tin.vertex (Rs.idx T k) 1) ∧
    (tin.vertical = true → tin.vertex (Rs.idx T k) 4 = pz.at (tin.vertex (Rs.idx T k) 0) (tin.vertex (Rs.idx T k) 1))

theorem x4_mix (p : X4Plane) (l1 l2 l3 x1 y1 x2 y2 x3 y3 : ℝ) (h : l1 + l2 + l3 = 1) :
    p.at x1 y1 * l1 + p.at x2 y2 * l2 + p.at x3 y3 * l3 = p.at (x1 * l1 + x2 * l2 + x3 * l3) (y1 * l1 + y2 * l2 + y3 * l3) := by
  unfold X4Plane.at; linear_combination p.a * h

/-- A triangulation made from a field gives that field at every point it answers, in whatever triangle, on a side or by a fallback far outside. -/
theorem x4_forward (self : TinShift ℝ) (px py pz : X4Plane) (A : X4Affine self.tin px py pz) (c r : Gen.engine.Coord ℝ) (h : self.forward c = .ok r) :
    r.x = px.at c.x c.y ∧ r.y = py.at c.x c.y ∧ r.z = c.z + (if self.tin.vertical = true then pz.at c.x c.y else 0) ∧ r.t = c.t := by
  obtain ⟨tin, ea, ees⟩ := self
  unfold TinShift.forward at h
  obtain ⟨⟨u, v, w⟩, h1, h⟩ := bind_eq_ok h
  dsimp only at A h h1 ⊢
  unfold Tin.apply at h1
  cases hs : find_triangle tin c.x c.y true with
  | none => rw [hs] at h1; cases h1
  | some q =>
    obtain ⟨l1, l2, l3, T⟩ := q
    rw [hs] at h1
    obtain ⟨hT, i, hb, -⟩ := x4_search tin c.x c.y true l1 l2 l3 T hs
    obtain ⟨w1, w2, w3, -⟩ := x4_weights _ _ _ _ _ _ _ _ _ _ hb
    obtain ⟨p1, p2, p3⟩ := A.corner T hT 0 (by norm_num)
    obtain ⟨q1, q2, q3⟩ := A.corner T hT 1 (by norm_num)
    obtain ⟨r1, r2, r3⟩ := A.corner T hT 2 (by norm_num)
    simp only [x4_from, A.flat] at w2 w3
    norm_num at w2 w3
    simp only [Option.bind_eq_bind, Option.bind_some, A.flat, if_true, Rs.okOr, num_add, num_mul, num_sub, p1, p2, q1, q2, r1, r2, x4_mix _ _ _ _ _ _ _ _ _ _ w1, w2, w3] at h1
    by_cases vv : tin.vertical = true
    · simp only [vv, if_true, p3 vv, q3 vv, r3 vv, x4_mix _ _ _ _ _ _ _ _ _ _ w1, w2, w3] at h1 ⊢
      cases h1; cases h
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [vv, if_false] at h1 ⊢
      cases h1; cases h
      exact ⟨rfl, rfl, (add_zero _).symm, rfl⟩

/-- The way back, wherever it answers, gives a point that the field takes to the one asked, height included. -/
theorem x4_inverse (self : TinShift ℝ) (px py pz : X4Plane) (A : X4Affine self.tin px py pz) (c r : Gen.engine.Coord ℝ) (h : self.inverse c = .ok r) :
    px.at r.x r.y = c.x ∧ py.at r.x r.y = c.y ∧ r.z + (if self.tin.vertical = true then pz.at r.x r.y else 0) = c.z ∧ r.t = c.t := by
  obtain ⟨tin, ea, ees⟩ := self
  unfold TinShift.inverse at h
  obtain ⟨⟨u, v, w⟩, h1, h⟩ := bind_eq_ok h
  dsimp only at A h h1 ⊢
  unfold Tin.apply at h1
  cases hs : find_triangle tin c.x c.y false with
  | none => rw [hs] at h1; cases h1
  | some q =>
    obtain ⟨l1, l2, l3, T⟩ := q
    rw [hs] at h1
    obtain ⟨hT, i, hb, -⟩ := x4_search tin c.x c.y false l1 l2 l3 T hs
    obtain ⟨w1, w2, w3, -⟩ := x4_weights _ _ _ _ _ _ _ _ _ _ hb
    obtain ⟨p1, p2, p3⟩ := A.corner T hT 0 (by norm_num)
    obtain ⟨q1, q2, q3⟩ := A.corner T hT 1 (by norm_num)
    obtain ⟨r1, r2, r3⟩ := A.corner T hT 2 (by norm_num)
    simp only [x4_from, A.flat] at w2 w3
    norm_num at w2 w3
    simp only [Option.bind_eq_bind, Option.bind_some, A.flat, if_true, Rs.okOr, num_add, num_mul, num_sub, Bool.false_eq_true, if_false] at h1
    rw [p1, q1, r1, x4_mix _ _ _ _ _ _ _ _ _ _ w1] at w2
    rw [p2, q2, r2, x4_mix _ _ _ _ _ _ _ _ _ _ w1] at w3
    by_cases vv : tin.vertical = true
    · simp only [vv, if_true, p3 vv, q3 vv, r3 vv, x4_mix _ _ _ _ _ _ _ _ _ _ w1] at h1 ⊢
      cases h1; cases h
      exact ⟨w2, w3, sub_add_cancel _ _, rfl⟩
    · simp only [vv, if_false] at h1 ⊢
      cases h1; cases h
      exact ⟨w2, w3, add_zero _, rfl⟩

/-- There and back is exact over the whole of such a triangulation when the field can be undone, even if the two searches stop in different triangles. -/
theorem x4_there_and_back (self : TinShift ℝ) (px py pz : X4Plane) (A : X4Affine self.tin px py pz) (hd : px.b * py.c - px.c * py.b ≠ 0)
    (c r q : Gen.engine.Coord ℝ) (h : self.forward c = .ok r) (h' : self.inverse r = .ok q) : q = c := by
  obtain ⟨a1, a2, a3, a4⟩ := x4_forward self px py pz A c r h
  obtain ⟨b1, b2, b3, b4⟩ := x4_inverse self px py pz A r q h'
  unfold X4Plane.at at a1 a2 b1 b2
  have ex : q.x = c.x := by
    have : (px.b * py.c - px.c * py.b) * (q.x - c.x) = 0 := by linear_combination py.c * (b1 + a1) - px.c * (b2 + a2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)
  have ey : q.y = c.y := by
    have : (px.b * py.c - px.c * py.b) * (q.y - c.y) = 0 := by linear_combination px.b * (b2 + a2) - py.b * (b1 + a1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)
  rw [ex, ey, a3] at b3
  have ez : q.z = c.z := by linarith
  have et : q.t = c.t := by rw [b4, a4]
  cases q; cases c
  simp only at ex ey ez et
  rw [ex, ey, ez, et]

/-! ## Triangles that agree where they meet make one field without a jump -/

/-- Twice the area of a triangle of the file, with its sign, from the corners in the columns `cx` and `cx + 1`. -/
noncomputable def x4_area (tin : Tin ℝ) (T : Array ℤ) (cx : ℤ) : ℝ :=
  (tin.vertex (Rs.idx T 1) (cx + 1) - tin.vertex (Rs.idx T 2) (cx + 1)) * (tin.vertex (Rs.idx T 0) cx - tin.vertex (Rs.idx T 2) cx) +
    (tin.vertex (Rs.idx T 2) cx - tin.vertex (Rs.idx T 1) cx) * (tin.vertex (Rs.idx T 0) (cx + 1) - tin.vertex (Rs.idx T 2) (cx + 1))

/-- A place of the triangle `T`, sides and corners included: a mean of its three corners. -/
def X4Of (tin : Tin ℝ) (T : Array ℤ) (cx : ℤ) (x y : ℝ) : Prop :=
  ∃ l1 l2 l3 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ l1 + l2 + l3 = 1 ∧ x = tin.vertex (Rs.idx T 0) cx * l1 + tin.vertex (Rs.idx T 1) cx * l2 + tin.vertex (Rs.idx T 2) cx * l3 ∧
    y = tin.vertex (Rs.idx T 0) (cx + 1) * l1 + tin.vertex (Rs.idx T 1) (cx + 1) * l2 + tin.vertex (Rs.idx T 2) (cx + 1) * l3

theorem x4_accepts (tin : Tin ℝ) (T : Array ℤ) (cx : ℤ) (x y : ℝ) (h : X4Of tin T cx x y) (hd : 1.0e-10 ≤ |x4_area tin T cx|) : ∃ m1 m2 m3, barycentric tin T cx (cx + 1) x y true = some (m1, m2, m3) := by
  obtain ⟨l1, l2, l3, p1, p2, p3, e, rfl, rfl⟩ := h
  unfold x4_area at hd
  simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit, one_lit, EPS]
  rw [if_neg (not_lt.mpr hd)]
  generalize tin.vertex (Rs.idx T 0) cx = x1 at *
  generalize tin.vertex (Rs.idx T 1) cx = x2 at *
  generalize tin.vertex (Rs.idx T 2) cx = x3 at *
  generalize tin.vertex (Rs.idx T 0) (cx + 1) = y1 at *
  generalize tin.vertex (Rs.idx T 1) (cx + 1) = y2 at *
  generalize tin.vertex (Rs.idx T 2) (cx + 1) = y3 at *
  have d0 : (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hd; norm_num at hd
  have e1 : ((y2 - y3) * (x1 * l1 + x2 * l2 + x3 * l3 - x3) + (x3 - x2) * (y1 * l1 + y2 * l2 + y3 * l3 - y3)) / ((y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)) = l1 := by
    rw [div_eq_iff d0]; have : l3 = 1 - l1 - l2 := by linarith
    rw [this]; ring
  have e2 : ((y3 - y1) * (x1 * l1 + x2 * l2 + x3 * l3 - x3) + (x1 - x3) * (y1 * l1 + y2 * l2 + y3 * l3 - y3)) / ((y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)) = l2 := by
    rw [div_eq_iff d0]; have : l3 = 1 - l1 - l2 := by linarith
    rw [this]; ring
  rw [e1, e2, if_neg]
  · exact ⟨_, _, _, rfl⟩
  · rw [not_and, not_not]
    intro _
    have e : (0 : ℝ) ≤ 1.0e-10 := by norm_num
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> linarith

theorem x4_first {γ : Type} (l : List (Array ℤ)) (b : Array ℤ → Option (ℝ × ℝ × ℝ)) (k : ℝ × ℝ × ℝ → Array ℤ → γ) (T : Array ℤ) (hT : T ∈ l) (h : ∃ m, b T = some m) (f : Array ℤ → Option γ × Unit → Option (ForInStep (Option γ × Unit)))
    (hf : ∀ U s, f U s = match b U with | some m => some (.done (some (k m U), ())) | none => some (.yield (none, ()))) : ∀ s, ∃ q, forIn l s f = some (some q, ()) := by
  induction l with
  | nil => cases hT
  | cons U l ih =>
    intro s
    rw [List.forIn_cons, hf]
    cases hb : b U with
    | some m => exact ⟨_, rfl⟩
    | none =>
      rcases List.mem_cons.mp hT with rfl | hT
      · obtain ⟨m, hm⟩ := h; rw [hm] at hb; cases hb
      · exact ih hT _

/-- No hole: a place of a triangle of the file whose area is not next to nothing is always found, whatever the other triangles and the fallback. -/
theorem x4_covered (tin : Tin ℝ) (forward : Bool) (T : Array ℤ) (hT : T ∈ tin.triangles) (x y : ℝ) (h : X4Of tin T (x4_from tin forward) x y) (hd : 1.0e-10 ≤ |x4_area tin T (x4_from tin forward)|) :
    ∃ q, find_triangle tin x y forward = some q := by
  obtain ⟨m1, m2, m3, hb⟩ := x4_accepts tin T _ x y h hd
  have cy : (if tin.horizontal = true ∧ ¬ (forward = true) then (3 : ℤ) else 1) = x4_from tin forward + 1 := by unfold x4_from; split_ifs <;> rfl
  have cx : (if tin.horizontal = true ∧ ¬ (forward = true) then (2 : ℤ) else 0) = x4_from tin forward := rfl
  unfold find_triangle
  simp only [cx, cy, ← Array.forIn_toList]
  generalize x4_from tin forward = c at *
  generalize hF : (forIn tin.triangles.toList (none, ()) _ : Option (Option (ℝ × ℝ × ℝ × Array ℤ) × Unit)) = R
  have key : ∃ q, R = some (some q, ()) := by
    rw [← hF]
    exact x4_first tin.triangles.toList (fun U => barycentric tin U c (c + 1) x y true) (fun m U => (m.1, m.2.1, m.2.2, U)) T (Array.mem_toList_iff.mpr hT) ⟨_, hb⟩ _ (by
      intro U s
      cases barycentric tin U c (c + 1) x y true with
      | none => rfl
      | some m => rfl) (none, ())
  obtain ⟨q, rfl⟩ := key
  exact ⟨q, rfl⟩

/-- A triangulation made from a field that can be undone, over the land it covers: every place of a triangle has its answer, the one of the field, and comes back
exactly. Twice the area of the triangle and twice that of its image are at least `1e-10`, the limit of the code. -/
theorem x4_all_land (self : TinShift ℝ) (px py pz : X4Plane) (A : X4Affine self.tin px py pz) (c : Gen.engine.Coord ℝ) (T : Array ℤ) (hT : T ∈ self.tin.triangles) (h : X4Of self.tin T 0 c.x c.y)
    (d1 : 1.0e-10 ≤ |x4_area self.tin T 0|) (d2 : 1.0e-10 ≤ |(px.b * py.c - px.c * py.b) * x4_area self.tin T 0|) :
    ∃ r, self.forward c = .ok r ∧ r.x = px.at c.x c.y ∧ r.y = py.at c.x c.y ∧ r.z = c.z + (if self.tin.vertical = true then pz.at c.x c.y else 0) ∧ r.t = c.t ∧ self.inverse r = .ok c := by
  have f1 : x4_from self.tin true = 0 := by simp [x4_from]
  have f2 : x4_from self.tin false = 2 := by simp [x4_from, A.flat]
  have some_ok : ∀ (fw : Bool) (x y z : ℝ), (∃ q, find_triangle self.tin x y fw = some q) → ∃ v, Tin.apply self.tin x y z fw = some v := by
    rintro fw x y z ⟨⟨l1, l2, l3, U⟩, hq⟩
    unfold Tin.apply
    rw [hq]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := some_ok true c.x c.y c.z (x4_covered self.tin true T hT c.x c.y (by rw [f1]; exact h) (by rw [f1]; exact d1))
  have hr : ∃ r, self.forward c = .ok r := by unfold TinShift.forward; rw [hv]; exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hr
  obtain ⟨a1, a2, a3, a4⟩ := x4_forward self px py pz A c r hr
  obtain ⟨p1, p2, -⟩ := A.corner T hT 0 (by norm_num)
  obtain ⟨q1, q2, -⟩ := A.corner T hT 1 (by norm_num)
  obtain ⟨r1, r2, -⟩ := A.corner T hT 2 (by norm_num)
  have im : X4Of self.tin T 2 r.x r.y := by
    obtain ⟨l1, l2, l3, g1, g2, g3, e, ex, ey⟩ := h
    refine ⟨l1, l2, l3, g1, g2, g3, e, ?_, ?_⟩
    · rw [a1, p1, q1, r1, x4_mix _ _ _ _ _ _ _ _ _ _ e]; norm_num at ex ey ⊢; rw [ex, ey]
    · norm_num; norm_num at ex ey; rw [a2, p2, q2, r2, x4_mix _ _ _ _ _ _ _ _ _ _ e, ex, ey]
  have ar : x4_area self.tin T 2 = (px.b * py.c - px.c * py.b) * x4_area self.tin T 0 := by
    unfold x4_area
    norm_num
    rw [p1, q1, r1, p2, q2, r2]
    unfold X4Plane.at
    ring
  obtain ⟨v', hv'⟩ := some_ok false r.x r.y r.z (x4_covered self.tin false T hT r.x r.y (by rw [f2]; exact im) (by rw [f2, ar]; exact d2))
  have hq : ∃ q, self.inverse r = .ok q := by unfold TinShift.inverse; rw [hv']; exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := hq
  have hd : px.b * py.c - px.c * py.b ≠ 0 := by
    intro h0; rw [h0, zero_mul, abs_zero] at d2; norm_num at d2
  have same := x4_there_and_back self px py pz A hd c r q hr hq
  exact ⟨r, hr, a1, a2, a3, a4, by rw [hq, same]⟩

/-- The point is in the triangle, sides included: the search of the inside accepts it, with no weight under zero. -/
def X4In (tin : Tin ℝ) (T : Array ℤ) (p : ℝ × ℝ) : Prop :=
  ∃ l1 l2 l3, barycentric tin T 0 1 p.1 p.2 true = some (l1, l2, l3) ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3

/-- Twice the area of a triangle, with its sign. -/
noncomputable def x4_det (tin : Tin ℝ) (T : Array ℤ) : ℝ :=
  (tin.vertex (Rs.idx T 1) 1 - tin.vertex (Rs.idx T 2) 1) * (tin.vertex (Rs.idx T 0) 0 - tin.vertex (Rs.idx T 2) 0) +
    (tin.vertex (Rs.idx T 2) 0 - tin.vertex (Rs.idx T 1) 0) * (tin.vertex (Rs.idx T 0) 1 - tin.vertex (Rs.idx T 2) 1)

noncomputable def x4_w1 (tin : Tin ℝ) (T : Array ℤ) (p : ℝ × ℝ) : ℝ :=
  ((tin.vertex (Rs.idx T 1) 1 - tin.vertex (Rs.idx T 2) 1) * (p.1 - tin.vertex (Rs.idx T 2) 0) +
    (tin.vertex (Rs.idx T 2) 0 - tin.vertex (Rs.idx T 1) 0) * (p.2 - tin.vertex (Rs.idx T 2) 1)) / x4_det tin T

noncomputable def x4_w2 (tin : Tin ℝ) (T : Array ℤ) (p : ℝ × ℝ) : ℝ :=
  ((tin.vertex (Rs.idx T 2) 1 - tin.vertex (Rs.idx T 0) 1) * (p.1 - tin.vertex (Rs.idx T 2) 0) +
    (tin.vertex (Rs.idx T 0) 0 - tin.vertex (Rs.idx T 2) 0) * (p.2 - tin.vertex (Rs.idx T 2) 1)) / x4_det tin T

/-- The value of a column of the file at a point, by the plane through the three corners of a triangle. -/
noncomputable def x4_plane (tin : Tin ℝ) (T : Array ℤ) (column : ℤ) (p : ℝ × ℝ) : ℝ :=
  tin.vertex (Rs.idx T 0) column * x4_w1 tin T p + tin.vertex (Rs.idx T 1) column * x4_w2 tin T p + tin.vertex (Rs.idx T 2) column * (1 - x4_w1 tin T p - x4_w2 tin T p)

theorem x4_w1_cont (tin : Tin ℝ) (T : Array ℤ) : Continuous (x4_w1 tin T) := by unfold x4_w1; fun_prop

theorem x4_w2_cont (tin : Tin ℝ) (T : Array ℤ) : Continuous (x4_w2 tin T) := by unfold x4_w2; fun_prop

theorem x4_plane_cont (tin : Tin ℝ) (T : Array ℤ) (column : ℤ) : Continuous (x4_plane tin T column) := by
  have := x4_w1_cont tin T; have := x4_w2_cont tin T; unfold x4_plane; fun_prop

theorem x4_bary (tin : Tin ℝ) (T : Array ℤ) (p : ℝ × ℝ) (l1 l2 l3 : ℝ) (h : barycentric tin T 0 1 p.1 p.2 true = some (l1, l2, l3)) :
    1.0e-10 ≤ |x4_det tin T| ∧ l1 = x4_w1 tin T p ∧ l2 = x4_w2 tin T p ∧ l3 = 1 - x4_w1 tin T p - x4_w2 tin T p := by
  simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit, one_lit, EPS] at h
  split_ifs at h with h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
  exact ⟨not_lt.mp h1, rfl, rfl, rfl⟩

theorem x4_in_iff (tin : Tin ℝ) (T : Array ℤ) (p : ℝ × ℝ) :
    X4In tin T p ↔ 1.0e-10 ≤ |x4_det tin T| ∧ 0 ≤ x4_w1 tin T p ∧ 0 ≤ x4_w2 tin T p ∧ 0 ≤ 1 - x4_w1 tin T p - x4_w2 tin T p := by
  constructor
  · rintro ⟨l1, l2, l3, h, a, b, c⟩
    obtain ⟨d, rfl, rfl, rfl⟩ := x4_bary tin T p l1 l2 l3 h
    exact ⟨d, a, b, c⟩
  · rintro ⟨d, a, b, c⟩
    refine ⟨_, _, _, ?_, a, b, c⟩
    simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit, one_lit, EPS]
    have d' := d
    rw [x4_det] at d'
    rw [if_neg (not_lt.mpr d'), if_neg]
    · rfl
    · rw [not_and, not_not]
      intro _
      have e : (0 : ℝ) ≤ 1.0e-10 := by norm_num
      change ((((-1.0e-10 ≤ x4_w1 tin T p) ∧ x4_w1 tin T p ≤ 1 + 1.0e-10) ∧ -1.0e-10 ≤ x4_w2 tin T p) ∧ x4_w2 tin T p ≤ 1 + 1.0e-10) ∧ -1.0e-10 ≤ 1 - x4_w1 tin T p - x4_w2 tin T p
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> linarith

theorem x4_in_closed (tin : Tin ℝ) (T : Array ℤ) : IsClosed {p | X4In tin T p} := by
  have h1 := x4_w1_cont tin T
  have h2 := x4_w2_cont tin T
  simp only [x4_in_iff]
  exact isClosed_const.inter ((isClosed_le continuous_const h1).inter ((isClosed_le continuous_const h2).inter (isClosed_le continuous_const ((continuous_const.sub h1).sub h2))))

/-- Two triangles of the file give the same value of a column at every point that is in both. -/
def X4Meet (tin : Tin ℝ) (column : ℤ) : Prop :=
  ∀ S ∈ tin.triangles, ∀ T ∈ tin.triangles, ∀ p, X4In tin S p → X4In tin T p → x4_plane tin S column p = x4_plane tin T column p

theorem x4_glue (tin : Tin ℝ) (column : ℤ) (F : ℝ × ℝ → ℝ) : ∀ (l : List (Array ℤ)), (∀ T ∈ l, ∀ p, X4In tin T p → F p = x4_plane tin T column p) →
    IsClosed {p | ∃ T ∈ l, X4In tin T p} ∧ ContinuousOn F {p | ∃ T ∈ l, X4In tin T p} := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons S l ih =>
    intro h
    obtain ⟨a, b⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    have e : {p | ∃ T ∈ S :: l, X4In tin T p} = {p | X4In tin S p} ∪ {p | ∃ T ∈ l, X4In tin T p} := by ext p; simp
    rw [e]
    refine ⟨(x4_in_closed tin S).union a, ContinuousOn.union_of_isClosed ?_ b (x4_in_closed tin S) a⟩
    exact (x4_plane_cont tin S column).continuousOn.congr fun p hp => h S List.mem_cons_self p hp

/-- When the triangles agree where they meet, the whole triangulation is one field without a jump, whatever the order of the triangles in the
file: a continuous map of the land covered, that `TinShift::forward` gives at every point which the triangle it stops at truly holds. -/
theorem x4_continuous (self : TinShift ℝ) (flat : self.tin.horizontal = true) (level : self.tin.vertical = false) (m2 : X4Meet self.tin 2) (m3 : X4Meet self.tin 3) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, ContinuousOn F {p | ∃ T ∈ self.tin.triangles, X4In self.tin T p} ∧
      ∀ (c : Gen.engine.Coord ℝ) (l1 l2 l3 : ℝ) (T : Array ℤ), find_triangle self.tin c.x c.y true = some (l1, l2, l3, T) → X4In self.tin T (c.x, c.y) →
        self.forward c = .ok ⟨(F (c.x, c.y)).1, (F (c.x, c.y)).2, c.z, c.t⟩ := by
  classical
  let G : ℤ → ℝ × ℝ → ℝ := fun column p => if h : ∃ T ∈ self.tin.triangles, X4In self.tin T p then x4_plane self.tin h.choose column p else 0
  have hG : ∀ column, X4Meet self.tin column → ∀ T ∈ self.tin.triangles, ∀ p, X4In self.tin T p → G column p = x4_plane self.tin T column p := by
    intro column m T hT p hp
    have h : ∃ T ∈ self.tin.triangles, X4In self.tin T p := ⟨T, hT, hp⟩
    simp only [G, dif_pos h]
    exact m _ h.choose_spec.1 _ hT p h.choose_spec.2 hp
  have cont : ∀ column, X4Meet self.tin column → ContinuousOn (G column) {p | ∃ T ∈ self.tin.triangles, X4In self.tin T p} := by
    intro column m
    have := (x4_glue self.tin column (G column) self.tin.triangles.toList fun T hT => hG column m T (Array.mem_toList_iff.mp hT)).2
    simpa only [Array.mem_toList_iff] using this
  refine ⟨fun p => (G 2 p, G 3 p), (cont 2 m2).prodMk (cont 3 m3), ?_⟩
  intro c l1 l2 l3 T hs hin
  obtain ⟨hT, i, hb, -⟩ := x4_search self.tin c.x c.y true l1 l2 l3 T hs
  obtain ⟨k1, k2, k3, hk, pos⟩ := hin
  have same : (l1, l2, l3) = (k1, k2, k3) := by
    have e : ∀ i, barycentric self.tin T 0 1 c.x c.y i = some (l1, l2, l3) → barycentric self.tin T 0 1 c.x c.y true = some (k1, k2, k3) → (l1, l2, l3) = (k1, k2, k3) := by
      intro i h1 h2
      simp only [barycentric, id_run, id_pure] at h1 h2
      split_ifs at h1 h2 <;> exact Option.some.inj (h1.symm.trans h2)
    exact e i (by simpa [x4_from] using hb) hk
  obtain ⟨-, e1, e2, e3⟩ := x4_bary self.tin T (c.x, c.y) k1 k2 k3 hk
  cases same
  have hin : X4In self.tin T (c.x, c.y) := ⟨l1, l2, l3, hk, pos⟩
  dsimp only
  rw [hG 2 m2 T hT _ hin, hG 3 m3 T hT _ hin]
  unfold TinShift.forward Tin.apply x4_plane
  rw [← e3, ← e1, ← e2, hs]
  simp only [Option.bind_eq_bind, Option.bind_some, flat, level, if_true, Rs.okOr, num_add, num_mul, Bool.false_eq_true, if_false]
  rfl

end ProjModel.X4Tin
