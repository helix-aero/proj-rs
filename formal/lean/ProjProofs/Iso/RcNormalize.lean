import ProjProofs.Iso.ModelNormalize
import ProjModel.Gen.iso19111.normalize.s03

/-! # `normalized_crs`: a whole system, whose axes no longer ask to be exchanged -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.normalize

open LotC Gen.iso19111.model

theorem switched_two (x : Array (Axis ℝ)) (h : axes_are_switched x = true) : ∃ a b l, x = (a :: b :: l).toArray := by
  obtain ⟨l⟩ := x
  match l with
  | [] => exact absurd h (by simp [axes_are_switched])
  | [a] => exact absurd h (by simp [axes_are_switched])
  | a :: b :: l => exact ⟨a, b, l, rfl⟩

theorem cartesian_settled (c : CartesianCS ℝ) (h : axes_are_switched c.axes = true) : axes_are_switched (reverse_cartesian c).axes = false := by
  obtain ⟨a, b, l, e⟩ := switched_two _ h
  rw [e] at h
  rw [(reverse_cartesian_axes c a b l e).1, switched_once a b l h]

theorem geographic_settled (g : GeographicCRS ℝ) (h : axes_are_switched g.coordinate_system.axes = true) :
    axes_are_switched (reversed_geographic g).coordinate_system.axes = false := by
  obtain ⟨a, b, l, e⟩ := switched_two _ h
  rw [e] at h
  rw [(reversed_geographic_axes g a b l e).1, switched_once a b l h]

private theorem option_loop {β σ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (P : σ → Prop) (hf : ∀ x s, ∃ s', f x s = some (.yield s') ∧ (P s → P s')) :
    ∀ s, P s → ∃ r, forIn l s f = some r ∧ P r := by
  induction l with
  | nil => exact fun s h => ⟨s, rfl, h⟩
  | cons b l ih =>
    intro s h
    obtain ⟨s', e, k⟩ := hf b s
    obtain ⟨r, e', k'⟩ := ih s' (k h)
    refine ⟨r, ?_, k'⟩
    rw [List.forIn_cons, e]
    exact e'

theorem reversed_deep (n : ℕ) : ∀ c : Crs ℝ, must_axis_order_be_switched.deep n c = true →
    ∃ d, reversed.deep n c = some d ∧ must_axis_order_be_switched.deep n d = false := by
  induction n with
  | zero => intro c h; cases h
  | succ n ih =>
    intro c h
    change must_axis_order_be_switched.once _ c = true at h
    show ∃ d, reversed.once _ c = some d ∧ must_axis_order_be_switched.once _ d = false
    unfold must_axis_order_be_switched.once at h
    unfold reversed.once
    cases c with
    | Geographic g => exact ⟨_, rfl, geographic_settled g h⟩
    | Geodetic g => cases g with
      | Geographic g => exact ⟨_, rfl, geographic_settled g h⟩
      | _ => cases h
    | Projected p => exact ⟨_, rfl, cartesian_settled p.coordinate_system h⟩
    | DerivedProjected p =>
      simp only [DerivedProjectedCRS.coordinate_system'] at h
      refine ⟨_, rfl, ?_⟩
      unfold must_axis_order_be_switched.once reversed_derived_projected
      cases e : p.coordinate_system <;> rw [e] at h <;> first | (cases h; done) | skip
      simp only [e, id_run, id_pure, id_bind, DerivedProjectedCRS.coordinate_system']
      exact cartesian_settled _ h
    | Engineering p =>
      simp only [EngineeringCRS.coordinate_system'] at h
      cases e : p.coordinate_system <;> rw [e] at h <;> first | (cases h; done) | skip
      rename_i cs
      obtain ⟨a, b, l, k⟩ := switched_two _ h
      have k : cs.axes = (a :: b :: l).toArray := k
      have z : ¬ Int.ofNat cs.axes.size < 2 := by rw [k]; simp
      refine ⟨.Engineering { p with coordinate_system := .Cartesian (reverse_cartesian cs), identified := reverse_identified p.identified none }, ?_,
        cartesian_settled cs h⟩
      simp only [e, if_neg z]
    | Compound p =>
      simp only [CompoundCRS.components'] at h
      cases e : Rs.getO p.components 0 with
      | none => rw [e] at h; cases h
      | some first =>
        rw [e] at h
        obtain ⟨d, k1, k2⟩ := ih first h
        obtain ⟨r, e1, e2⟩ := option_loop (Rs.slice p.components 1 (Int.ofNat p.components.size)).toList
          (fun component (s : String × Array (Crs ℝ)) => (some (.yield (s.1 ++ " + " ++ component.name, s.2.push component)) : Option _))
          (fun s => s.2[0]? = some d) (fun x s => ⟨_, rfl, fun h => by
            obtain ⟨z, hz⟩ := Array.getElem?_eq_some_iff.mp h
            exact Array.getElem?_eq_some_iff.mpr ⟨by simp, by rw [Array.getElem_push_lt z]; exact hz⟩⟩) (d.name, #[d]) (by simp)
        rw [Array.forIn_toList] at e1
        refine ⟨.Compound { identified := reverse_identified p.identified (some r.1), components := r.2 }, ?_, ?_⟩
        · simp only [e, Option.map_some, Option.bind_eq_bind, Option.bind_some, k1]
          exact (congrArg (fun o : Option (String × Array (Crs ℝ)) => o.bind fun s =>
            some (Crs.Compound { identified := reverse_identified p.identified (some s.1), components := s.2 })) e1)
        · show (Option.map _ (r.2[0]?)).getD false = false
          rw [e2]; exact k2
    | _ => cases h

/-- Bound systems at most `n` deep. -/
inductive Bounds : ℕ → Crs ℝ → Prop
  | bound (n) (b : BoundCRS ℝ) : Bounds n b.source_crs → Bounds (n + 1) (.Bound b)
  | other (n) (c) : (∀ b, c ≠ .Bound b) → Bounds n c

theorem normalized_deep (n : ℕ) : ∀ c d : Crs ℝ, normalized_crs.deep n c = some d → must_axis_order_be_switched d = false := by
  induction n with
  | zero => intro c d h; cases h
  | succ n ih =>
    intro c d h
    change normalized_crs.once _ c = some d at h
    unfold normalized_crs.once at h
    by_cases k : must_axis_order_be_switched c = true
    · rw [if_pos k] at h
      obtain ⟨d', e1, e2⟩ := reversed_deep (Rs.loopFuel + 1) c k
      have h : reversed c = some d := h
      have e1 : reversed c = some d' := e1
      rw [e1] at h
      obtain rfl := Option.some.inj h
      exact e2
    · rw [if_neg k] at h
      cases c with
      | Bound b =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨x, _, h⟩ := h
        obtain rfl := Option.some.inj h
        rfl
      | _ => obtain rfl := Option.some.inj h; exact Bool.eq_false_iff.mpr k

/-- What `normalized_crs` gives does not ask for its axes to be exchanged any more, whatever the system: geographic, projected, derived projected,
engineering, or a compound, which follows its first component. -/
theorem normalized_settled (c d : Crs ℝ) (h : normalized_crs c = some d) : must_axis_order_be_switched d = false :=
  normalized_deep (Rs.loopFuel + 1) c d h

theorem normalized_total (n : ℕ) : ∀ c : Crs ℝ, Bounds n c → ∀ m, ∃ d, normalized_crs.deep (n + 1 + m) c = some d := by
  have base (r : Crs ℝ → Option (Crs ℝ)) (c : Crs ℝ) (h : ∀ b, c = .Bound b → ∃ d, r b.source_crs = some d) : ∃ d, normalized_crs.once r c = some d := by
    unfold normalized_crs.once
    by_cases k : must_axis_order_be_switched c = true
    · rw [if_pos k]
      obtain ⟨d, e, _⟩ := reversed_deep (Rs.loopFuel + 1) c k
      exact ⟨d, e⟩
    · rw [if_neg k]
      cases c with
      | Bound b =>
        obtain ⟨d, e⟩ := h b rfl
        simp only [e, Option.bind_eq_bind, Option.bind_some]
        exact ⟨_, rfl⟩
      | _ => exact ⟨_, rfl⟩
  induction n with
  | zero =>
    intro c h m
    rw [show 0 + 1 + m = m + 1 by omega]
    cases h with
    | other _ _ h => exact base _ c fun b e => absurd e (h b)
  | succ n ih =>
    intro c h m
    rw [show n + 1 + 1 + m = (n + 1 + m) + 1 by omega]
    cases h with
    | other _ _ h => exact base _ c fun b e => absurd e (h b)
    | bound _ b h => exact base _ _ fun b' e => by cases e; exact ih _ h m

/-- `normalized_crs` always gives a system (bound systems at most a million deep): the `None` of its type is never returned. -/
theorem normalized_some (c : Crs ℝ) (h : Bounds Rs.loopFuel c) : ∃ d, normalized_crs c = some d :=
  normalized_total Rs.loopFuel c h 0

theorem reversed_not_bound (r : Crs ℝ → Option (Crs ℝ)) (c d : Crs ℝ) (h : reversed.once r c = some d) (b : BoundCRS ℝ) : d ≠ .Bound b := by
  rintro rfl
  unfold reversed.once at h
  cases c with
  | Geographic | Projected | DerivedProjected => cases h
  | Geodetic g => cases g <;> cases h
  | Engineering p =>
    simp only at h
    split at h
    · split_ifs at h <;> cases h
    · cases h
  | Compound p =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    cases h
  | _ => cases h

/-- Normalising a normalised system changes nothing, not even its name. -/
theorem normalized_deep_twice (n : ℕ) : ∀ c d : Crs ℝ, normalized_crs.deep n c = some d → normalized_crs.deep n d = some d := by
  induction n with
  | zero => intro c d h; cases h
  | succ n ih =>
    intro c d h
    have s := normalized_deep (n + 1) c d h
    change normalized_crs.once _ c = some d at h
    show normalized_crs.once _ d = some d
    have other : (∀ b, d ≠ .Bound b) → normalized_crs.once (normalized_crs.deep n) d = some d := by
      intro nb
      unfold normalized_crs.once
      rw [if_neg (by rw [s]; exact Bool.false_ne_true)]
      cases d with
      | Bound b => exact absurd rfl (nb b)
      | _ => rfl
    unfold normalized_crs.once at h
    by_cases k : must_axis_order_be_switched c = true
    · rw [if_pos k] at h
      exact other (reversed_not_bound (reversed.deep Rs.loopFuel) c d h)
    · rw [if_neg k] at h
      cases c with
      | Bound b =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, h⟩ := h
        obtain rfl := Option.some.inj h
        have e := ih _ _ hx
        unfold normalized_crs.once
        rw [if_neg (by rw [s]; exact Bool.false_ne_true)]
        show (normalized_crs.deep n x).bind _ = _
        rw [e]; rfl
      | _ => obtain rfl := Option.some.inj h; exact other (fun b e => by cases e)

theorem normalized_twice (c d : Crs ℝ) (h : normalized_crs c = some d) : normalized_crs d = some d :=
  normalized_deep_twice (Rs.loopFuel + 1) c d h

/-- Between two normalised systems, no end is left to switch. -/
theorem normalized_ends (a b c d : Crs ℝ) (h : normalized_crs a = some c) (k : normalized_crs b = some d) : ends_to_switch c d = (false, false) := by
  unfold ends_to_switch
  simp only [normalized_settled a c h, normalized_settled b d k]
  split <;> rfl

/-- An end without horizontal axes takes the answer of the other: both ends are switched, or none. -/
theorem ends_follow (a b : Crs ℝ) (h : has_no_horizontal_axes a ≠ has_no_horizontal_axes b) : (ends_to_switch a b).1 = (ends_to_switch a b).2 := by
  unfold ends_to_switch
  cases e : has_no_horizontal_axes a <;> cases e' : has_no_horizontal_axes b <;> first | rfl | exact absurd (e.trans e'.symm) h

end ProjModel.Gen.iso19111.normalize
