import ProjProofs.Core.T6Convert
import ProjModel.Gen.outside.s20
import ProjModel.Gen.transform

/-! # The `geo-types` geometries: every point goes through the transform, and nothing else changes -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.U6Geo

open Gen.outside Gen.proj T6Convert LotC

variable {α : Type} [Num α]

section lists
variable {ε β γ S : Type}

theorem u6_list_ok (f : β → Except ε γ) (l : List β) (r : List γ) (h : r.length = l.length)
    (g : ∀ (i : ℕ) p, l[i]? = some p → ∃ q, f p = .ok q ∧ r[i]? = some q) : l.mapM f = .ok r := by
  induction l generalizing r with
  | nil => rw [List.eq_nil_of_length_eq_zero h]; rfl
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      obtain ⟨q, h1, h2⟩ := g 0 a rfl
      have : b = q := by simpa using h2
      subst this
      rw [List.mapM_cons, h1, show l.mapM f = .ok r from ih r (by simpa using h) fun i p hp => g (i + 1) p (by simpa using hp)]
      rfl

theorem u6_list_error (f : β → Except ε γ) (l : List β) (e : ε) (i : ℕ) (p : β) (h : l[i]? = some p) (he : f p = .error e)
    (g : ∀ j < i, ∀ q, l[j]? = some q → ∃ v, f q = .ok v) : l.mapM f = .error e := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    rw [List.mapM_cons]
    cases i with
    | zero =>
      have : a = p := by simpa using h
      rw [this, he]; rfl
    | succ i =>
      obtain ⟨v, hv⟩ := g 0 (by omega) a rfl
      rw [hv, ih i (by simpa using h) fun j hj q hq => g (j + 1) (by omega) q (by simpa using hq)]
      rfl

theorem u6_list_cases (f : β → Except ε γ) (l : List β) :
    (∃ r, l.mapM f = .ok r ∧ r.length = l.length ∧ ∀ (i : ℕ) p, l[i]? = some p → ∃ q, f p = .ok q ∧ r[i]? = some q) ∨
    ∃ (e : ε) (i : ℕ) (p : β), l.mapM f = .error e ∧ l[i]? = some p ∧ f p = .error e ∧ ∀ j < i, ∀ q, l[j]? = some q → ∃ v, f q = .ok v := by
  induction l with
  | nil => exact .inl ⟨[], rfl, rfl, fun i p h => by simp at h⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    cases ha : f a with
    | error e => exact .inr ⟨e, 0, a, rfl, rfl, ha, fun j hj => by omega⟩
    | ok v =>
      rcases ih with ⟨r, h1, h2, h3⟩ | ⟨e, i, p, h1, h2, h3, h4⟩
      · refine .inl ⟨v :: r, by rw [h1]; rfl, by simp [h2], fun i p hp => ?_⟩
        cases i with
        | zero => have : a = p := by simpa using hp
                  subst this; exact ⟨v, ha, rfl⟩
        | succ i => simpa using h3 i p (by simpa using hp)
      · refine .inr ⟨e, i + 1, p, by rw [h1]; rfl, by simpa using h2, h3, fun j hj q hq => ?_⟩
        cases j with
        | zero => have : a = q := by simpa using hq
                  subst this; exact ⟨v, ha⟩
        | succ j => exact h4 j (by omega) q (by simpa using hq)

theorem u6_mapM_array (f : β → Except ε γ) (a : Array β) : a.mapM f = Except.map List.toArray (a.toList.mapM f) := by
  rcases a with ⟨l⟩
  rw [List.mapM_toArray]; rfl

/-- What `mapM` means, for the statements below: every element gives a value and the results are in the same places, or the error is the one of the first element that fails. -/
theorem u6_mapM (f : β → Except ε γ) (a : Array β) :
    (∀ r, a.mapM f = .ok r ↔ r.size = a.size ∧ ∀ (i : ℕ) p, a[i]? = some p → ∃ q, f p = .ok q ∧ r[i]? = some q) ∧
    ∀ e, a.mapM f = .error e ↔ ∃ (i : ℕ) (p : β), a[i]? = some p ∧ f p = .error e ∧ ∀ j < i, ∀ q, a[j]? = some q → ∃ v, f q = .ok v := by
  rcases a with ⟨l⟩
  rw [u6_mapM_array]
  refine ⟨fun r => ⟨fun h => ?_, fun h => ?_⟩, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases u6_list_cases f l with ⟨r', h1, h2, h3⟩ | ⟨e, i, p, h1, _⟩
    · simp only [h1, Except.map, Except.ok.injEq] at h
      subst h
      exact ⟨by simpa using h2, by simpa using h3⟩
    · simp [h1, Except.map] at h
  · rcases r with ⟨r⟩
    simp only [show l.mapM f = .ok r from u6_list_ok f l r (by simpa using h.1) (by simpa using h.2), Except.map]
  · rcases u6_list_cases f l with ⟨r', h1, _⟩ | ⟨e', i, p, h1, h2, h3, h4⟩
    · simp [h1, Except.map] at h
    · simp only [h1, Except.map, Except.error.injEq] at h
      subst h
      exact ⟨i, p, by simpa using h2, h3, by simpa using h4⟩
  · obtain ⟨i, p, h1, h2, h3⟩ := h
    simp only [show l.mapM f = .error e from u6_list_error f l e i p (by simpa using h1) h2 (by simpa using h3), Except.map]

theorem u6_range_list (n k : ℕ) : (List.range' k (n + 1)).map (fun i : ℕ => (i : ℤ)) = (k : ℤ) :: (List.range' (k + 1) n).map (fun i : ℕ => (i : ℤ)) := by
  rw [List.range'_succ]; rfl

theorem u6_rangeI (n : ℕ) : (Rs.rangeI 0 (Int.ofNat n)).toList = (List.range' 0 n).map (fun i : ℕ => (i : ℤ)) := by
  simp [Rs.rangeI, List.range_eq_range']

theorem u6_loop_list [Inhabited β] (f : β → Except ε β) (mk : Array β → S) (body : ℤ → S → Except ε (ForInStep S))
    (hb : ∀ i a, body i (mk a) = (f (Rs.idx a i)).bind fun v => .ok (.yield (mk (Rs.setIdx a i v)))) (todo done : List β) :
    forIn ((List.range' done.length todo.length).map (fun i : ℕ => (i : ℤ))) (mk (done ++ todo).toArray) body
      = Except.map (fun r => mk (done ++ r).toArray) (todo.mapM f) := by
  induction todo generalizing done with
  | nil => rfl
  | cons a todo ih =>
    rw [List.length_cons, u6_range_list, List.forIn_cons, hb, List.mapM_cons]
    have e : Rs.idx (done ++ a :: todo).toArray (done.length : ℤ) = a := by simp [Rs.idx]
    rw [e]
    cases f a with
    | error e => rfl
    | ok v =>
      have s : Rs.setIdx (done ++ a :: todo).toArray (done.length : ℤ) v = ((done ++ [v]) ++ todo).toArray := by simp [Rs.setIdx]
      simp only [Except.bind, bind, s]
      have := ih (done ++ [v])
      rw [List.length_append, List.length_singleton] at this
      rw [this]
      cases todo.mapM f with
      | error e => rfl
      | ok r => simp [Except.map, pure, Except.pure]

/-- A loop that replaces each element by what `f` gives, and stops at the first error, is `mapM`. -/
theorem u6_loop [Inhabited β] (f : β → Except ε β) (mk : Array β → S) (body : ℤ → S → Except ε (ForInStep S))
    (hb : ∀ i a, body i (mk a) = (f (Rs.idx a i)).bind fun v => .ok (.yield (mk (Rs.setIdx a i v)))) (a : Array β) :
    forIn (Rs.rangeI 0 (Int.ofNat a.size)) (mk a) body = Except.map mk (a.mapM f) := by
  rw [← Array.forIn_toList, u6_rangeI, u6_mapM_array]
  have := u6_loop_list f mk body hb a.toList []
  simp only [List.length_nil, Array.length_toList, List.nil_append, Array.toArray_toList] at this
  rw [this]
  cases a.toList.mapM f <;> rfl

theorem u6_loop_bind [Inhabited β] (f : β → Except ε β) (mk : Array β → S) (body : ℤ → S → Except ε (ForInStep S)) (a : Array β) (K : S → Except ε γ) (r : Except ε γ)
    (hb : ∀ i a, body i (mk a) = (f (Rs.idx a i)).bind fun v => .ok (.yield (mk (Rs.setIdx a i v)))) (hr : (Except.map mk (a.mapM f) >>= K) = r) :
    (forIn (Rs.rangeI 0 (Int.ofNat a.size)) (mk a) body >>= K) = r := by
  rw [u6_loop f mk body hb a, hr]

theorem u6_failed (body : ℤ → S × Except ε Unit → Except γ (ForInStep (S × Except ε Unit))) (hb : ∀ i s e, body i (s, .error e) = .ok (.yield (s, .error e)))
    (l : List ℤ) (s : S) (e : ε) : forIn l (s, .error e) body = .ok (s, .error e) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons, hb]; exact ih

theorem u6_try_list [Inhabited β] (f : β → Except ε β) (mk : Array β → S) (body : ℤ → S × Except ε Unit → Except γ (ForInStep (S × Except ε Unit)))
    (ho : ∀ i a v, f (Rs.idx a i) = .ok v → body i (mk a, .ok ()) = .ok (.yield (mk (Rs.setIdx a i v), .ok ())))
    (he : ∀ i a e, f (Rs.idx a i) = .error e → body i (mk a, .ok ()) = .ok (.yield (mk a, .error e)))
    (hb : ∀ i s e, body i (s, .error e) = .ok (.yield (s, .error e))) (todo done : List β) :
    ∃ s, forIn ((List.range' done.length todo.length).map (fun i : ℕ => (i : ℤ))) (mk (done ++ todo).toArray, .ok ()) body = .ok s ∧
      match todo.mapM f with
      | .ok r => s = (mk (done ++ r).toArray, .ok ())
      | .error e => s.2 = .error e := by
  induction todo generalizing done with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons a todo ih =>
    rw [List.length_cons, u6_range_list, List.forIn_cons, List.mapM_cons]
    have e : Rs.idx (done ++ a :: todo).toArray (done.length : ℤ) = a := by simp [Rs.idx]
    cases ha : f a with
    | error x =>
      rw [he _ _ x (by rw [e, ha])]
      exact ⟨_, u6_failed body hb _ _ _, rfl⟩
    | ok v =>
      rw [ho _ _ v (by rw [e, ha])]
      have s : Rs.setIdx (done ++ a :: todo).toArray (done.length : ℤ) v = ((done ++ [v]) ++ todo).toArray := by simp [Rs.setIdx]
      rw [s]
      have := ih (done ++ [v])
      rw [List.length_append, List.length_singleton] at this
      obtain ⟨s, h1, h2⟩ := this
      refine ⟨s, h1, ?_⟩
      revert h2
      cases todo.mapM f with
      | error e => exact id
      | ok r => intro h2; rw [h2]; simp [bind, Except.bind, pure, Except.pure]

/-- The same loop when the error is kept aside: the pass goes to its end, and what is kept is the first error. -/
theorem u6_try_loop [Inhabited β] (f : β → Except ε β) (mk : Array β → S) (body : ℤ → S × Except ε Unit → Except γ (ForInStep (S × Except ε Unit)))
    (ho : ∀ i a v, f (Rs.idx a i) = .ok v → body i (mk a, .ok ()) = .ok (.yield (mk (Rs.setIdx a i v), .ok ())))
    (he : ∀ i a e, f (Rs.idx a i) = .error e → body i (mk a, .ok ()) = .ok (.yield (mk a, .error e)))
    (hb : ∀ i s e, body i (s, .error e) = .ok (.yield (s, .error e))) (a : Array β) :
    ∃ s, forIn (Rs.rangeI 0 (Int.ofNat a.size)) (mk a, .ok ()) body = .ok s ∧
      match a.mapM f with
      | .ok r => s = (mk r, .ok ())
      | .error e => s.2 = .error e := by
  rw [← Array.forIn_toList, u6_rangeI, u6_mapM_array]
  have := u6_try_list f mk body ho he hb a.toList []
  simp only [List.length_nil, Array.length_toList, List.nil_append, Array.toArray_toList] at this
  obtain ⟨s, h1, h2⟩ := this
  refine ⟨s, h1, ?_⟩
  revert h2
  cases a.toList.mapM f <;> exact id

theorem u6_try_bind {δ : Type} [Inhabited β] (f : β → Except ε β) (mk : Array β → S) (body : ℤ → S × Except ε Unit → Except γ (ForInStep (S × Except ε Unit)))
    (a : Array β) (K : S × Except ε Unit → Except γ δ) (r : Except γ δ)
    (ho : ∀ i a v, f (Rs.idx a i) = .ok v → body i (mk a, .ok ()) = .ok (.yield (mk (Rs.setIdx a i v), .ok ())))
    (he : ∀ i a e, f (Rs.idx a i) = .error e → body i (mk a, .ok ()) = .ok (.yield (mk a, .error e)))
    (hb : ∀ i s e, body i (s, .error e) = .ok (.yield (s, .error e)))
    (hr : match a.mapM f with
      | .ok b => K (mk b, .ok ()) = r
      | .error e => ∀ s, K (s, .error e) = r) :
    (forIn (Rs.rangeI 0 (Int.ofNat a.size)) (mk a, .ok ()) body >>= K) = r := by
  obtain ⟨⟨s, t⟩, h1, h2⟩ := u6_try_loop f mk body ho he hb a
  rw [h1]
  revert h2 hr
  cases a.mapM f with
  | ok b => intro hr h2; rw [h2]; exact hr
  | error e => intro hr h2; dsimp only at h2; rw [h2]; exact hr s

theorem u6_mapM_pure (g : β → γ) (a : Array β) : a.mapM (fun x => (.ok (g x) : Except ε γ)) = .ok (a.map g) :=
  ((u6_mapM _ a).1 _).2 ⟨by simp, fun i p h => ⟨g p, rfl, by simp [h]⟩⟩
end lists

/-! ## One point, and the points of a line -/

/-- By definition: a `Coord` and a `Point` hold their two numbers, and give them back in the same order. -/
theorem u6_coord (x y : α) (p : GeoPoint α) :
    GeoCoord.x' (α := α) (GeoCoord.from_xy x y) = x ∧ GeoCoord.y' (α := α) (GeoCoord.from_xy x y) = y ∧
      GeoPoint.Coord_x (α := α) (GeoPoint.from_xy x y) = x ∧ GeoPoint.Coord_y (α := α) (GeoPoint.from_xy x y) = y ∧
      GeoCoord.from_xy (α := α) (GeoPoint.Coord_x (α := α) p) (GeoPoint.Coord_y (α := α) p) = p.f0 ∧
      GeoPoint.from_xy (α := α) (GeoPoint.Coord_x (α := α) p) (GeoPoint.Coord_y (α := α) p) = p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One point: the two numbers `Proj::convert` gives for its `x` and `y`, or its error. `transform` of a `Coord` and of a `Point` is that. -/
theorem u6_point (proj : Proj α) (c : GeoCoord α) (p : GeoPoint α) :
    Gen.geo_impl.convert proj c = Except.map (fun q => ⟨q.1, q.2⟩) (proj.convert (c.x, c.y)) ∧
      c.transform proj = Gen.geo_impl.convert proj c ∧ p.transform proj = Except.map GeoPoint.mk (Gen.geo_impl.convert proj p.f0) := by
  have h1 : ∀ c : GeoCoord α, Gen.geo_impl.convert proj c = Except.map (fun q => ⟨q.1, q.2⟩) (proj.convert (c.x, c.y)) := by
    intro c
    unfold Gen.geo_impl.convert
    cases proj.convert (c.x, c.y) <;> rfl
  have h2 : ∀ c : GeoCoord α, c.transform proj = Gen.geo_impl.convert proj c := by
    intro c
    unfold GeoCoord.transform
    dsimp only
    cases Gen.geo_impl.convert proj c <;> rfl
  refine ⟨h1 c, h2 c, ?_⟩
  unfold GeoPoint.transform
  dsimp only
  rw [h2]
  cases Gen.geo_impl.convert proj p.f0 <;> rfl

/-- An array of points: each one converted, in its place, or the error of the first one `convert` refuses. -/
theorem u6_convert_array (proj : Proj α) (points : Array (GeoCoord α)) (h : points.size < 8 ∨ T6BatchSame proj .Forward) :
    Gen.geo_impl.convert_array proj points = points.mapM (Gen.geo_impl.convert proj) := by
  have t := t6_convert_array proj (points.map fun p => (p.x, p.y)) (by simpa using h)
  have one := fun c => (u6_point proj c ⟨c⟩).1
  unfold Gen.geo_impl.convert_array
  dsimp only
  revert t
  cases proj.convert_array (points.map fun p => (p.x, p.y)) with
  | error e =>
    rintro ⟨i, p, h1, h2, h3⟩
    refine (((u6_mapM _ _).2 e).2 ?_).symm
    rw [Array.getElem?_map] at h1
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨i, c, hc, by rw [one, h2]; rfl, fun j hj q hq => ?_⟩
    obtain ⟨v, hv⟩ := h3 j hj (q.x, q.y) (by rw [Array.getElem?_map, hq]; rfl)
    exact ⟨⟨v.1, v.2⟩, by rw [one, hv]; rfl⟩
  | ok r =>
    obtain ⟨a, b⟩ := r
    rintro ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h1
    refine (((u6_mapM _ _).1 _).2 ⟨by simpa using h2, fun i p hp => ?_⟩).symm
    obtain ⟨q, h4, h5⟩ := h3 i (p.x, p.y) (by rw [Array.getElem?_map, hp]; rfl)
    exact ⟨⟨q.1, q.2⟩, by rw [one, h4]; rfl, by rw [Array.getElem?_map, h5]; rfl⟩

/-- A line string and a set of points: the array of their points through `convert_array`, whatever their number. -/
theorem u6_strings (proj : Proj α) (l : GeoLineString α) (m : GeoMultiPoint α) :
    l.transform proj = Except.map GeoLineString.mk (Gen.geo_impl.convert_array proj l.f0) ∧
      m.transform proj = Except.map (fun r => GeoMultiPoint.mk (r.map GeoPoint.mk)) (Gen.geo_impl.convert_array proj (m.f0.map GeoPoint.f0)) := by
  constructor
  · unfold GeoLineString.transform
    dsimp only
    cases Gen.geo_impl.convert_array proj l.f0 <;> rfl
  · unfold GeoMultiPoint.transform
    dsimp only
    show (match Gen.geo_impl.convert_array proj (m.f0.map GeoPoint.f0) with | .ok _ => _ | .error _ => _) = _
    cases Gen.geo_impl.convert_array proj (m.f0.map GeoPoint.f0) <;> rfl

/-- A segment, a box and a triangle: two or three points converted one after the other, the first error stopping the work. The box is made again from its two corners. -/
theorem u6_corners (proj : Proj α) (l : GeoLine α) (r : GeoRect α) (t : GeoTriangle α) :
    l.transform proj = (do
      let a ← Gen.geo_impl.convert proj l.start
      let b ← Gen.geo_impl.convert proj l.end'
      return ⟨a, b⟩) ∧
    r.transform proj = (do
      let a ← Gen.geo_impl.convert proj r.min'
      let b ← Gen.geo_impl.convert proj r.max'
      return GeoRect.new a b) ∧
    t.transform proj = (do
      let a ← Gen.geo_impl.convert proj t.f0
      let b ← Gen.geo_impl.convert proj t.f1
      let c ← Gen.geo_impl.convert proj t.f2
      return ⟨a, b, c⟩) := by
  have h2 := fun c => (u6_point proj c ⟨c⟩).2.1
  refine ⟨?_, rfl, rfl⟩
  unfold GeoLine.transform
  simp only [h2]

/-! ## Geometries made of several parts -/

/-- A polygon: the outer ring first, then each inner ring, in order, the first error being the answer. Each converted ring is then closed by `close`, as `geo-types` does. -/
theorem u6_polygon (proj : Proj α) (p : GeoPolygon α) :
    p.transform proj = (do
      let outer ← p.exterior.transform proj
      let inner ← p.interiors.mapM fun ring => ring.transform proj
      return ⟨outer.close, inner.map fun ring => ring.close⟩) := by
  unfold GeoPolygon.transform
  dsimp only
  cases he : p.exterior.transform proj with
  | error e => rfl
  | ok outer =>
    have close : ∀ q : GeoPolygon α, (forIn (Rs.rangeI 0 (Int.ofNat q.interiors.size)) q fun i s =>
        (pure (ForInStep.yield (⟨s.exterior, Rs.setIdx s.interiors i (Rs.idx s.interiors i).close⟩ : GeoPolygon α)) : Except ProjError _)) =
        .ok ⟨q.exterior, q.interiors.map fun ring => ring.close⟩ := by
      intro q
      have := u6_loop (ε := ProjError) (fun ring : GeoLineString α => .ok ring.close) (GeoPolygon.mk q.exterior) (fun i s =>
        pure (ForInStep.yield (⟨s.exterior, Rs.setIdx s.interiors i (Rs.idx s.interiors i).close⟩ : GeoPolygon α))) (fun i a => rfl) q.interiors
      rw [u6_mapM_pure] at this
      exact this
    simp only [Except.map, close]
    refine u6_try_bind (γ := ProjError) (fun ring : GeoLineString α => ring.transform proj) (GeoPolygon.mk outer.close) _ p.interiors _ _
      (fun i a v h => ?_) (fun i a e h => ?_) (fun i s e => ?_) ?_
    · simp only [Except.toOption, Option.isSome, ite_true, h]; rfl
    · simp only [Except.toOption, Option.isSome, ite_true, h]; rfl
    · rfl
    · cases p.interiors.mapM fun ring => ring.transform proj with
      | error e => exact fun s => rfl
      | ok r => rfl

/-- Lines and polygons in number: each part converted, in its place, or the error of the first part that has one. -/
theorem u6_multi (proj : Proj α) (l : GeoMultiLineString α) (p : GeoMultiPolygon α) :
    l.transform proj = Except.map GeoMultiLineString.mk (l.f0.mapM fun x => x.transform proj) ∧
      p.transform proj = Except.map GeoMultiPolygon.mk (p.f0.mapM fun x => x.transform proj) := by
  constructor
  · unfold GeoMultiLineString.transform
    dsimp only
    refine u6_loop_bind (fun x : GeoLineString α => x.transform proj) GeoMultiLineString.mk _ l.f0 _ _ (fun i a => ?_) ?_
    · rfl
    cases l.f0.mapM fun x => x.transform proj <;> rfl
  · unfold GeoMultiPolygon.transform
    dsimp only
    refine u6_loop_bind (fun x : GeoPolygon α => x.transform proj) GeoMultiPolygon.mk _ p.f0 _ _ (fun i a => ?_) ?_
    · rfl
    cases p.f0.mapM fun x => x.transform proj <;> rfl

/-- On real numbers a ring is left as it is by `close` exactly when it is empty or its last point is its first. Otherwise the first point is added at the end. -/
theorem u6_close (l : GeoLineString ℝ) :
    (l.close = l ↔ l.f0[0]? = l.f0.back?) ∧ (l.f0[0]? ≠ l.f0.back? → l.close = ⟨l.f0.push (Rs.idx l.f0 0)⟩) := by
  have beq : ∀ a b : GeoCoord ℝ, GeoCoord.beq a b = true ↔ a = b := by
    intro a b
    rcases a with ⟨a, a'⟩; rcases b with ⟨b, b'⟩
    simp [GeoCoord.beq]
  have both : (l.f0[0]? = l.f0.back? → l.close = l) ∧ (l.f0[0]? ≠ l.f0.back? → l.close = ⟨l.f0.push (Rs.idx l.f0 0)⟩) := by
    have g : Rs.getO l.f0 0 = l.f0[0]? := rfl
    unfold GeoLineString.close
    dsimp only
    rw [g]
    cases h0 : l.f0[0]? <;> cases h1 : l.f0.back?
    · simp
    · simp
    · simp
    · next a b =>
      by_cases c : a = b
      · have : GeoCoord.beq a b = true := (beq a b).2 c
        refine ⟨fun _ => ?_, fun d => absurd (congrArg some c) d⟩
        simp only [this, Bool.true_eq_false, ite_false]; rfl
      · have : GeoCoord.beq a b = false := by rw [← Bool.not_eq_true, beq]; exact c
        simp [this, c]
  have no := both.2
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, no⟩
  · by_contra c
    have := congrArg (fun q : GeoLineString ℝ => q.f0.size) ((no c).symm.trans h)
    simp at this
  · exact both.1 h

/-- A ring whose last point is its first keeps that, and its number of points: the point is converted twice to the same place, so `close` adds nothing. -/
theorem u6_ring (proj : Proj ℝ) (l r : GeoLineString ℝ) (h : l.f0.size < 8 ∨ T6BatchSame proj .Forward) (hr : l.transform proj = .ok r) :
    r.f0.size = l.f0.size ∧ (l.f0[0]? = l.f0.back? → r.f0[0]? = r.f0.back? ∧ r.close = r) := by
  rw [(u6_strings proj l ⟨#[]⟩).1, u6_convert_array proj l.f0 h] at hr
  cases hm : l.f0.mapM (Gen.geo_impl.convert proj) with
  | error e => rw [hm] at hr; cases hr
  | ok a =>
    rw [hm] at hr
    simp only [Except.map, Except.ok.injEq] at hr
    subst hr
    obtain ⟨h1, h2⟩ := ((u6_mapM _ _).1 _).1 hm
    have ends : l.f0[0]? = l.f0.back? → a[0]? = a.back? := by
      intro c
      rw [Array.back?_eq_getElem?] at c ⊢
      rw [h1]
      cases hz : l.f0[0]? with
      | none =>
        have : l.f0.size = 0 := by simpa using hz
        rw [this]
      | some p =>
        obtain ⟨q, h3, h4⟩ := h2 0 p hz
        obtain ⟨q', h5, h6⟩ := h2 (l.f0.size - 1) p (by rw [← c, hz])
        rw [h4, h6]
        rw [h3] at h5
        injection h5 with h5
        rw [h5]
    exact ⟨h1, fun c => ⟨ends c, ((u6_close ⟨a⟩).1).2 (ends c)⟩⟩

/-! ## Any geometry -/

/-- A geometry whose collections are nested in fewer than `n` levels. -/
def U6Nested : ℕ → GeoGeometry α → Prop
  | 0, _ => False
  | n + 1, .GeometryCollection c => ∀ x ∈ c.f0, U6Nested n x
  | _ + 1, _ => True

/-- By definition: a geometry that is not a collection is converted as its own kind says, and stays of that kind. -/
theorem u6_geometry (proj : Proj α) :
    (∀ g : GeoPoint α, (GeoGeometry.Point g).transform proj = Except.map .Point (g.transform proj)) ∧
      (∀ g : GeoLine α, (GeoGeometry.Line g).transform proj = Except.map .Line (g.transform proj)) ∧
      (∀ g : GeoLineString α, (GeoGeometry.LineString g).transform proj = Except.map .LineString (g.transform proj)) ∧
      (∀ g : GeoPolygon α, (GeoGeometry.Polygon g).transform proj = Except.map .Polygon (g.transform proj)) ∧
      (∀ g : GeoMultiPoint α, (GeoGeometry.MultiPoint g).transform proj = Except.map .MultiPoint (g.transform proj)) ∧
      (∀ g : GeoMultiLineString α, (GeoGeometry.MultiLineString g).transform proj = Except.map .MultiLineString (g.transform proj)) ∧
      (∀ g : GeoMultiPolygon α, (GeoGeometry.MultiPolygon g).transform proj = Except.map .MultiPolygon (g.transform proj)) ∧
      (∀ g : GeoRect α, (GeoGeometry.Rect g).transform proj = Except.map .Rect (g.transform proj)) ∧
      (∀ g : GeoTriangle α, (GeoGeometry.Triangle g).transform proj = Except.map .Triangle (g.transform proj)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro g <;> unfold GeoGeometry.transform GeoGeometry.transform.once <;> dsimp only
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl
  · cases g.transform proj <;> rfl

theorem u6_once_collection (rec' : Unit → GeoGeometry.transform.Cycle α) (proj : Proj α) (c : GeoGeometryCollection α) :
    GeoGeometry.transform.once rec' (.GeometryCollection c) proj = Except.map .GeometryCollection ((rec' ()).outside_GeoGeometryCollection_transform c proj) := by
  unfold GeoGeometry.transform.once
  dsimp only
  cases (rec' ()).outside_GeoGeometryCollection_transform c proj <;> rfl

theorem u6_collection_once (rec' : Unit → GeoGeometry.transform.Cycle α) (proj : Proj α) (c : GeoGeometryCollection α) :
    GeoGeometryCollection.transform.once rec' c proj = Except.map GeoGeometryCollection.mk (c.f0.mapM fun x => (rec' ()).outside_GeoGeometry_transform x proj) := by
  rcases c with ⟨a⟩
  unfold GeoGeometryCollection.transform.once
  dsimp only
  refine u6_loop_bind (fun x : GeoGeometry α => (rec' ()).outside_GeoGeometry_transform x proj) GeoGeometryCollection.mk _ a _ _ (fun i a => ?_) ?_
  · rfl
  cases a.mapM fun x => (rec' ()).outside_GeoGeometry_transform x proj <;> rfl

theorem u6_mapM_congr {ε β γ : Type} (f g : β → Except ε γ) (a : Array β) (h : ∀ x ∈ a, f x = g x) : a.mapM f = a.mapM g := by
  rcases a with ⟨l⟩
  rw [u6_mapM_array, u6_mapM_array]
  congr 1
  dsimp only
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp), ih fun x hx => h x (by simp at hx ⊢; exact .inr hx)]

theorem u6_deep (proj : Proj α) (n : ℕ) : ∀ (m k : ℕ) (g : GeoGeometry α), 2 * n ≤ m → 2 * n ≤ k → U6Nested n g →
    (GeoGeometry.transform.deep m ()).outside_GeoGeometry_transform g proj = (GeoGeometry.transform.deep k ()).outside_GeoGeometry_transform g proj := by
  induction n with
  | zero => intro m k g _ _ h; exact h.elim
  | succ n ih =>
    intro m k g hm hk h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 + 1 := ⟨m - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 + 1 := ⟨k - 2, by omega⟩
    show GeoGeometry.transform.once (GeoGeometry.transform.deep (m + 1)) g proj = GeoGeometry.transform.once (GeoGeometry.transform.deep (k + 1)) g proj
    cases g with
    | GeometryCollection c =>
      rw [u6_once_collection, u6_once_collection]
      show Except.map _ (GeoGeometryCollection.transform.once (GeoGeometry.transform.deep m) c proj) =
        Except.map _ (GeoGeometryCollection.transform.once (GeoGeometry.transform.deep k) c proj)
      rw [u6_collection_once, u6_collection_once, u6_mapM_congr _ _ c.f0 fun x hx => ih m k x (by omega) (by omega) (h x hx)]
    | _ => rfl

theorem u6_nested_more (n : ℕ) : ∀ (m : ℕ) (g : GeoGeometry α), n ≤ m → U6Nested n g → U6Nested m g := by
  induction n with
  | zero => intro m g _ h; exact h.elim
  | succ n ih =>
    intro m g hm h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases g with
    | GeometryCollection c => exact fun x hx => ih m x (by omega) (h x hx)
    | _ => trivial

/-- Every geometry has some number of levels: the bound of the next theorem is the only thing it asks. -/
theorem u6_nested (g : GeoGeometry α) : ∃ n, U6Nested n g :=
  GeoGeometry.rec (motive_1 := fun g => ∃ n, U6Nested n g) (motive_2 := fun c => ∃ n, ∀ x ∈ c.f0, U6Nested n x)
    (motive_3 := fun a => ∃ n, ∀ x ∈ a, U6Nested n x) (motive_4 := fun l => ∃ n, ∀ x ∈ l, U6Nested n x)
    (fun _ => ⟨1, trivial⟩) (fun _ => ⟨1, trivial⟩) (fun _ => ⟨1, trivial⟩) (fun _ => ⟨1, trivial⟩) (fun _ => ⟨1, trivial⟩) (fun _ => ⟨1, trivial⟩)
    (fun _ => ⟨1, trivial⟩) (fun _ ⟨n, h⟩ => ⟨n + 1, h⟩) (fun _ => ⟨1, trivial⟩) (fun _ => ⟨1, trivial⟩)
    (fun _ h => h) (fun _ ⟨n, h⟩ => ⟨n, fun x hx => h x (by simpa using hx)⟩) ⟨0, fun x hx => by simp at hx⟩
    (fun a l ⟨n, h⟩ ⟨m, k⟩ => ⟨max n m, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact u6_nested_more n _ _ (le_max_left _ _) h
      · exact u6_nested_more m _ _ (le_max_right _ _) (k x hx)⟩) g

/-- A collection, whatever is nested in it down to 499 999 levels (the model counts its depth, the program does not): each member converted by its own `transform`, in its place, or the error of the first member that has one. -/
theorem u6_collection (proj : Proj α) (c : GeoGeometryCollection α) (n : ℕ) (hn : n < 500000) (h : ∀ x ∈ c.f0, U6Nested n x) :
    c.transform proj = Except.map GeoGeometryCollection.mk (c.f0.mapM fun x => x.transform proj) ∧
      (GeoGeometry.GeometryCollection c).transform proj = Except.map .GeometryCollection (c.transform proj) := by
  have one : ∀ m, 999999 ≤ m → ∀ x ∈ c.f0, (GeoGeometry.transform.deep m ()).outside_GeoGeometry_transform x proj = x.transform proj := fun m hm x hx =>
    u6_deep proj n m (Rs.loopFuel + 1) x (by omega) (by unfold Rs.loopFuel; omega) (h x hx)
  have e : c.transform proj = Except.map GeoGeometryCollection.mk (c.f0.mapM fun x => x.transform proj) :=
    (u6_collection_once (GeoGeometry.transform.deep Rs.loopFuel) proj c).trans (congrArg _ (u6_mapM_congr _ _ c.f0 (one _ (by unfold Rs.loopFuel; omega))))
  refine ⟨e, ?_⟩
  show GeoGeometry.transform.once (GeoGeometry.transform.deep (999999 + 1)) _ proj = _
  rw [u6_once_collection, e]
  exact congrArg _ ((u6_collection_once (GeoGeometry.transform.deep 999999) proj c).trans (congrArg _ (u6_mapM_congr _ _ c.f0 (one _ le_rfl))))

/-! ## A copy, and a transform found by its two systems -/

/-- By definition: for every kind of geometry, `transformed` gives the copy that `transform` makes, or its error. -/
theorem u6_transformed (proj : Proj α) :
    (∀ g : GeoCoord α, g.transformed proj = g.transform proj) ∧ (∀ g : GeoPoint α, g.transformed proj = g.transform proj) ∧
      (∀ g : GeoLine α, g.transformed proj = g.transform proj) ∧ (∀ g : GeoLineString α, g.transformed proj = g.transform proj) ∧
      (∀ g : GeoPolygon α, g.transformed proj = g.transform proj) ∧ (∀ g : GeoMultiPoint α, g.transformed proj = g.transform proj) ∧
      (∀ g : GeoMultiLineString α, g.transformed proj = g.transform proj) ∧ (∀ g : GeoMultiPolygon α, g.transformed proj = g.transform proj) ∧
      (∀ g : GeoGeometryCollection α, g.transformed proj = g.transform proj) ∧ (∀ g : GeoRect α, g.transformed proj = g.transform proj) ∧
      (∀ g : GeoTriangle α, g.transformed proj = g.transform proj) ∧ (∀ g : GeoGeometry α, g.transformed proj = g.transform proj) := by
  have e : ∀ {β : Type} (x : Except ProjError β), (x >>= fun t => pure t) = x := fun x => by cases x <;> rfl
  exact ⟨fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _, fun _ => e _⟩

/-- The transform between two systems given by their names: an error of the search for it comes out as the error of the creation, an error of the conversion as the error of the conversion; otherwise the geometry is the one that transform gives. The two methods give the same. -/
theorem u6_crs_to_crs (g : GeoGeometry α) (source target : String) :
    Gen.transform.transform_crs_to_crs g source target = (match Proj.new_known_crs (α := α) source target none with
      | .error e => .error (.ProjCreateError e)
      | .ok proj => match g.transform proj with
        | .error e => .error (.ProjError e)
        | .ok r => .ok r) ∧
      Gen.transform.transformed_crs_to_crs g source target = Gen.transform.transform_crs_to_crs g source target := by
  unfold Gen.transform.transformed_crs_to_crs Gen.transform.transform_crs_to_crs
  dsimp only
  cases Proj.new_known_crs (α := α) source target none with
  | error e => exact ⟨rfl, rfl⟩
  | ok proj =>
    have := (u6_transformed proj).2.2.2.2.2.2.2.2.2.2.2 g
    simp only [bind, Except.bind, Except.mapError, this]
    cases g.transform proj <;> exact ⟨rfl, rfl⟩

end ProjModel.U6Geo
