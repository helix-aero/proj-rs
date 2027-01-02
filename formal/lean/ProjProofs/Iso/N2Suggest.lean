import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.suggest.s17

/-! # `iso19111::suggest`: the operation suggested for a point is one of the list, and its area holds the point -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.suggest

open LotC ProjModel.Gen.iso19111.model

private theorem mem_forIn_id {ι β : Type} (G : β → Prop) (l : List ι) (f : ι → Array β → Id (ForInStep (Array β)))
    (hf : ∀ a ∈ l, ∀ s : Array β, (∀ x ∈ s, G x) → ∀ x ∈ (show ForInStep (Array β) from f a s).value, G x) :
    ∀ s : Array β, (∀ x ∈ s, G x) → ∀ x ∈ (show Array β from forIn (m := Id) l s f), G x := by
  induction l with
  | nil => intro s hs x hx; rw [List.forIn_nil] at hx; exact hs x hx
  | cons a l ih =>
    intro s hs x hx
    rw [List.forIn_cons] at hx
    have h := hf a List.mem_cons_self s hs
    match e : f a s with
    | .done s' => rw [e] at hx h; exact h x hx
    | .yield s' =>
      rw [e] at hx h
      exact ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) s' h x hx

theorem rem_spec (a : ℝ) : (∃ n : ℤ, Num.rem a 360 = a + 360 * n) ∧ (0 ≤ a → 0 ≤ Num.rem a 360 ∧ Num.rem a 360 < 360) ∧
    (a < 0 → -360 < Num.rem a 360 ∧ Num.rem a 360 ≤ 0) := by
  have r : Num.rem a 360 = a - 360 * Real'.trunc (a / 360) := rfl
  rw [r]
  unfold Real'.trunc
  have q : 360 * (a / 360) = a := by ring
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · split
    · exact ⟨-⌊a / 360⌋, by push_cast; ring⟩
    · exact ⟨-⌈a / 360⌉, by push_cast; ring⟩
  · rw [ite_eq_left (by positivity)]
    constructor
    · linarith [Int.floor_le (a / 360)]
    · linarith [Int.lt_floor_add_one (a / 360)]
  · rw [ite_eq_right (by have := div_neg_of_neg_of_pos h (by norm_num : (0 : ℝ) < 360); linarith)]
    constructor
    · linarith [Int.ceil_lt_add_one (a / 360)]
    · linarith [Int.le_ceil (a / 360)]

theorem remEuclid_spec (a : ℝ) : (∃ n : ℤ, Rs.remEuclid a 360 = a + 360 * n) ∧ 0 ≤ Rs.remEuclid a 360 ∧ Rs.remEuclid a 360 < 360 := by
  obtain ⟨⟨n, h1⟩, h2, h3⟩ := rem_spec a
  have e : Rs.remEuclid a 360 = if Num.rem a 360 < 0 then Num.rem a 360 + 360 else Num.rem a 360 := by
    unfold Rs.remEuclid
    simp only [zero_lit, num_abs, abs_of_pos (show (0 : ℝ) < 360 by norm_num)]
  rw [e]
  split
  · rename_i h
    have a0 : a < 0 := by by_contra c; exact absurd (h2 (not_lt.mp c)).1 (not_le.mpr h)
    exact ⟨⟨n + 1, by rw [h1]; push_cast; ring⟩, by linarith [(h3 a0).1], by linarith⟩
  · rename_i h
    refine ⟨⟨n, h1⟩, not_lt.mp h, ?_⟩
    by_cases a0 : 0 ≤ a
    · exact (h2 a0).2
    · linarith [(h3 (not_le.mp a0)).2]

/-- The normal form of a longitude is in `[-180, 180]`, whole turns away; a longitude already there does not move. -/
theorem n2_normalize_longitude (x : ℝ) :
    -180 ≤ normalize_longitude x ∧ normalize_longitude x ≤ 180 ∧ (∃ n : ℤ, normalize_longitude x = x + 360 * n) ∧
      (-180 ≤ x → x ≤ 180 → normalize_longitude x = x) := by
  have e : normalize_longitude x = if x > 180 then (if x - 360 > 180 then Num.rem (x - 360 + 180) 360 - 180 else x - 360)
      else if x < -180 then (if x + 360 < -180 then Rs.remEuclid (x + 360 + 180) 360 - 180 else x + 360) else x := by
    unfold normalize_longitude
    have l1 : (180.0 : ℝ) = 180 := by norm_num
    have l2 : (360.0 : ℝ) = 360 := by norm_num
    have l3 : (-180.0 : ℝ) = -180 := by norm_num
    simp only [l1, l2, l3, id_run, id_pure, id_bind]
  rw [e]
  split
  · split
    · obtain ⟨⟨n, h1⟩, h2, _⟩ := rem_spec (x - 360 + 180)
      have h2 := h2 (by linarith)
      exact ⟨by linarith, by linarith, ⟨n - 1, by rw [h1]; push_cast; ring⟩, fun _ _ => by linarith⟩
    · exact ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩, fun _ _ => by linarith⟩
  · split
    · split
      · obtain ⟨⟨n, h1⟩, h2, h3⟩ := remEuclid_spec (x + 360 + 180)
        exact ⟨by linarith, by linarith, ⟨n + 1, by rw [h1]; push_cast; ring⟩, fun _ _ => by linarith⟩
      · exact ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩, fun _ _ => by linarith⟩
    · exact ⟨by linarith, by linarith, ⟨0, by simp⟩, fun _ _ => rfl⟩

/-- The area of use is the one of a domain of the operation that has its four bounds, or the whole world, without a name. -/
theorem n2_area_of_use (op : CoordinateOperation ℝ) :
    (∃ d ∈ op.domains, d.west_bound_longitude = some (area_of_use op).2.1 ∧ d.south_bound_latitude = some (area_of_use op).2.2.1 ∧
      d.east_bound_longitude = some (area_of_use op).2.2.2.1 ∧ d.north_bound_latitude = some (area_of_use op).2.2.2.2 ∧
      (area_of_use op).1 = (d.area').getD "") ∨ area_of_use op = ("", (-180.0, -90.0, 180.0, 90.0)) := by
  generalize ha : area_of_use op = a
  unfold area_of_use at ha
  simp only [id_run, id_pure, id_bind] at ha
  let Good : String × ℝ × ℝ × ℝ × ℝ → Prop := fun a => ∃ d ∈ op.domains, d.west_bound_longitude = some a.2.1 ∧
    d.south_bound_latitude = some a.2.2.1 ∧ d.east_bound_longitude = some a.2.2.2.1 ∧ d.north_bound_latitude = some a.2.2.2.2 ∧
    a.1 = (d.area').getD ""
  generalize hs : (forIn (m := Id) op.domains _ _) = s at ha
  replace hs : (forIn (m := Id) op.domains ((none : Option (String × ℝ × ℝ × ℝ × ℝ)), ()) _) = s := hs
  have g : ∀ a, s.1 = some a → Good a := by
    rw [← hs]
    refine array_inv op.domains _ _ (fun _ (s : Option (String × ℝ × ℝ × ℝ × ℝ) × Unit) => s.1 = none)
      (fun s : Option (String × ℝ × ℝ × ℝ × ℝ) × Unit => ∀ a, s.1 = some a → Good a) rfl
      (fun s h a e => by rw [h] at e; cases e) ?_
    intro i hi s h
    generalize hd : op.domains[i] = d
    have m : d ∈ op.domains := hd ▸ Array.getElem_mem hi
    cases h1 : d.west_bound_longitude <;> cases h2 : d.south_bound_latitude <;> cases h3 : d.east_bound_longitude <;>
      cases h4 : d.north_bound_latitude <;> first
        | exact Or.inr ⟨_, rfl, rfl⟩
        | exact Or.inl ⟨_, rfl, fun a e => by cases e; exact ⟨d, m, h1, h2, h3, h4, rfl⟩⟩
  cases q : s.1 with
  | none => rw [q] at ha; exact Or.inr ha.symm
  | some r => rw [q] at ha; cases ha; exact Or.inl (g _ q)

/-- What a prepared candidate says of the operation at its index. -/
def Describes (ops : Array (CoordinateOperation ℝ)) (c : Prepared ℝ) : Prop :=
  ∃ k : ℕ, ∃ h : k < ops.size, c.index = k ∧ c.accuracy = (ops[k].accuracy).getD (-1) ∧
    c.priority = priority_operation (α := ℝ) ops[k].name ∧ c.offshore = Rs.contains (area_of_use ops[k]).1 (Rs.pStr "- offshore") ∧
    c.unknown_area = ((area_of_use ops[k]).1.isEmpty || decide ((area_of_use ops[k]).1 = "unknown"))

/-- `prepare` describes the operations of the list: each candidate has the index, the accuracy (-1 when unknown), the priority and the
marks of one of them. -/
theorem n2_prepare (ops : Array (CoordinateOperation ℝ)) (kind : SourceKind ℝ) : ∀ c ∈ prepare ops kind, Describes ops c := by
  unfold prepare
  simp only [id_run, id_pure, id_bind]
  rw [← Array.forIn_toList]
  refine mem_forIn_id _ _ _ ?_ #[] (by simp)
  rintro ⟨index, op⟩ hm s hs
  obtain ⟨k, hk, e⟩ := Array.mem_mapIdx.mp (Array.mem_toList_iff.mp hm)
  cases e
  dsimp only
  simp only [id_run, id_pure, id_bind, ForInStep.value]
  rw [← Array.forIn_toList]
  refine mem_forIn_id _ _ _ ?_ s hs
  rintro ⟨pw, pe⟩ _ t ht x hx
  dsimp only at hx
  repeat' split at hx
  all_goals
    simp only [id_pure, id_bind, ForInStep.value] at hx
    first
      | exact ht x hx
      | (rcases Array.mem_push.mp hx with old | rfl
         · exact ht x old
         · exact ⟨k, hk, rfl, by dsimp only; norm_num, rfl, rfl, rfl⟩)

/-- Where the box holds a point, by the kind of source: a projected point in the box itself; a geocentric one in the box after its
conversion, or anywhere when the box is the world; a geographic one by its latitude, and by its longitude as it is or normalised. -/
theorem n2_covers (c : Prepared ℝ) (p : Option (ℝ × ℝ)) (kind : SourceKind ℝ) :
    covers c p kind = true ↔
      let In := fun x y : ℝ => c.bounds.min_x ≤ x ∧ x ≤ c.bounds.max_x ∧ c.bounds.min_y ≤ y ∧ y ≤ c.bounds.max_y
      match kind with
      | .Projected _ => ∃ x y, p = some (x, y) ∧ In x y
      | .Geocentric _ => (c.bounds.min_x = -180 ∧ c.bounds.min_y = -90 ∧ c.bounds.max_x = 180 ∧ c.bounds.max_y = 90) ∨
          ∃ x y, p = some (x, y) ∧ In x y
      | .Geographic .LatitudeFirst => ∃ lat lon, p = some (lat, lon) ∧ (In lon lat ∨ In (normalize_longitude lon) lat)
      | .Geographic .LongitudeFirst => ∃ lat lon, p = some (lon, lat) ∧ (In lon lat ∨ In (normalize_longitude lon) lat) := by
  unfold covers inside
  rcases p with _ | ⟨x, y⟩ <;> rcases kind with (_ | _) | _ | _
  all_goals
    simp only [id_run, id_pure, id_bind, Option.map, Option.getD, reduceCtorEq, Bool.false_eq_true, false_and, exists_false,
      or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq, num_eq, num_ge, num_le]
    try norm_num
    try tauto
  · by_cases h1 : c.bounds.min_y ≤ x <;> by_cases h2 : x ≤ c.bounds.max_y <;> simp [h1, h2, not_lt.mpr, not_le.mp]
  · by_cases h1 : c.bounds.min_y ≤ y <;> by_cases h2 : y ≤ c.bounds.max_y <;> simp [h1, h2, not_lt.mpr, not_le.mp]

/-- **The operation suggested is one of the list, and its area holds the point.** With one operation it is that one, without a look at
the point; otherwise it is the operation of a candidate of the list whose box holds the point, read as the source CRS asks. -/
theorem n2_suggested_forward (ops : Array (CoordinateOperation ℝ)) (source : Crs ℝ) (coord : ℝ × ℝ × ℝ) (k : ℤ)
    (h : suggested_forward ops source coord = .ok (some k)) :
    0 ≤ k ∧ k < ops.size ∧ (ops.size = 1 ∨ ∃ kind, source_kind source = .ok (some kind) ∧ ∃ c ∈ prepare ops kind, c.index = k ∧
      ∃ p, covers c p kind = true ∧ ((∀ g, kind ≠ .Geocentric g) → p = some (coord.1, coord.2.1))) := by
  unfold suggested_forward at h
  by_cases one : Int.ofNat ops.size = 1
  · rw [ite_eq_left one] at h
    cases h
    have : ops.size = 1 := by simpa using one
    exact ⟨le_refl _, by rw [this]; norm_num, Or.inl this⟩
  rw [ite_eq_right one] at h
  obtain ⟨kind, hk, h⟩ := bind_eq_ok h
  cases kind with
  | none => cases h
  | some kind =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have inv : ∃ point, ((∀ g, kind ≠ .Geocentric g) → point = some (coord.1, coord.2.1)) ∧ ∀ p, s.1 = some p →
        ∃ i : ℕ, ∃ hi : i < (prepare ops kind).size, p = i ∧ covers (prepare ops kind)[i] point kind = true := by
      refine ⟨_, ?side, array_inv_e _ _ s _ (fun _ s => ∀ p, s.1 = some p → ∃ i : ℕ, ∃ hi : i < (prepare ops kind).size, p = i ∧
        covers (prepare ops kind)[i] (match (generalizing := false) kind with
          | .Geocentric to_lon_lat => Option.map (fun lonlat => (lonlat.x, lonlat.y))
              (to_lon_lat.forward { x := coord.1, y := coord.2.1, z := coord.2.2, t := (0.0 : ℝ) }).toOption
          | .Geographic _ => some (coord.1, coord.2.1)
          | .Projected _ => some (coord.1, coord.2.1)) kind = true) _ (fun _ e => by cases e) (fun _ h => h) ?_ hs⟩
      case side => exact fun g => by
                     cases kind with
                     | Geocentric o => exact absurd rfl (g o)
                     | _ => rfl
      intro i hi s x hp hx
      have hi' : i < (prepare ops kind).size := by simpa using hi
      simp only [Array.getElem_mapIdx] at hx
      repeat' split at hx
      all_goals
        have hx := Except.ok.inj hx
        subst hx
        first
          | exact hp
          | exact fun p e => ⟨i, hi', (Option.some.inj e).symm, not_not.mp (by assumption)⟩
    obtain ⟨point, side, inv⟩ := inv
    cases q : s.1 with
    | none => rw [q] at h; cases h
    | some p =>
      rw [q] at h
      obtain ⟨i, hi, rfl, c⟩ := inv p q
      have e : (Rs.idx (prepare ops kind) (i : ℤ)).index = k := by cases h; rfl
      rw [idx_eq _ _ (by simpa using hi)] at e
      have m : (prepare ops kind)[i] ∈ prepare ops kind := Array.getElem_mem hi
      obtain ⟨n, hn, e', _⟩ := n2_prepare ops kind _ m
      have e : (prepare ops kind)[i].index = k := e
      rw [e] at e'
      exact ⟨by omega, by omega, Or.inr ⟨kind, hk, _, m, e, point, c, side⟩⟩

/-- The order of the axes is read from the direction of the first one, and anything but a compass direction is refused. -/
theorem n2_axis_order (g : GeographicCRS ℝ) (o : AxisOrder) :
    axis_order g = .ok o ↔ ∃ a, g.coordinate_system.axes[0]? = some a ∧
      ((o = .LatitudeFirst ∧ (a.direction = "north" ∨ a.direction = "south")) ∨
        (o = .LongitudeFirst ∧ (a.direction = "east" ∨ a.direction = "west"))) := by
  unfold axis_order Rs.getO Axis.direction'
  simp only [GeographicCRS.coordinate_system', EllipsoidalCS.axes', Int.toNat_zero]
  cases g.coordinate_system.axes[0]? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    generalize a.direction = d
    split
    all_goals rename_i e
    all_goals first
      | (cases e; cases o <;> simp)
      | (cases o <;> simp_all)

end ProjModel.Gen.iso19111.suggest
