import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the ways through a geocentric CRS and through a member of an ensemble -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Ensemble

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private def Q1Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

private theorem q1bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Q1Ok P (k v)) : Q1Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

private theorem q1pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1ok {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Except.ok v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1throw {ε β : Type} {P : β → Prop} {e : ε} : Q1Ok P (throw e : Except ε β) := by
  intro w hw; cases hw

private theorem q1ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Q1Ok P x) (h2 : ¬ c → Q1Ok P y) :
    Q1Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Q1Ok (fun t => match t with | .done s => P s | .yield s => P s) (f x s)) : Q1Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  have := step _ (Array.getElem_mem hi) s hs t ht
  cases t <;> exact this

private theorem q1loopI {β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → (match f x s with | .done s => P s | .yield s => P s)) : P (Id.run (forIn a init f)) := by
  refine LotC.array_inv a init f (fun _ => P) P h0 (fun _ h => h) ?_
  intro i hi s hs
  have := step _ (Array.getElem_mem hi) s hs
  cases h : f a[i] s with
  | done s' => rw [h] at this; exact Or.inl ⟨s', rfl, this⟩
  | yield s' => rw [h] at this; exact Or.inr ⟨s', rfl, this⟩

private theorem q1map_error {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

private theorem q1map {ε β γ : Type} {f : β → γ} {x : Except ε β} {v : γ} (h : Except.map f x = .ok v) : ∃ b, x = .ok b ∧ v = f b := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem q1find {ε β γ : Type} {Q : γ → Prop} (a : Array β) (f : β → Option γ × Unit → Except ε (ForInStep (Option γ × Unit)))
    (step : ∀ x ∈ a, Q1Ok (fun t => match t with | .done s => ∀ r, s.1 = some r → Q r | .yield s => s.1 = none) (f x (none, ()))) :
    Q1Ok (fun s : Option γ × Unit => ∀ r, s.1 = some r → Q r) (forIn a (none, ()) f) := by
  intro v hv
  refine LotC.array_inv_e a _ v f (fun _ s => s.1 = none) (fun s => ∀ r, s.1 = some r → Q r) rfl (fun s h r e => by rw [h] at e; cases e) ?_ hv
  intro i hi s t hs ht
  obtain ⟨o, u⟩ := s
  cases (show o = none from hs)
  have := step _ (Array.getElem_mem hi) t ht
  cases t <;> exact this

private theorem q1if {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : β} (h1 : c → P x) (h2 : ¬ c → P y) : P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1weaken {ε β : Type} {P Q : β → Prop} {x : Except ε β} (h : Q1Ok P x) (imp : ∀ v, P v → Q v) : Q1Ok Q x :=
  fun v hv => imp v (h v hv)

private theorem q1bindI {β γ : Type} {Q : γ → Prop} (P : β → Prop) {x : Id β} {k : β → Id γ} (h : P (Id.run x)) (hk : ∀ s, P s → Q (Id.run (k s))) :
    Q (Id.run (x >>= k)) := hk _ h

variable {α : Type} [Num α]

private theorem q1joined {join : CoordinateOperation α → Option (CoordinateOperation α)} (cands : Array (CoordinateOperation α)) (f : CoordinateOperation α → Array (CoordinateOperation α) → Except (FactoryError) (ForInStep (Array (CoordinateOperation α))))
    (hf : ∀ x s, f x s = match join x with | some o => .ok (.yield (s.push o)) | none => .ok (.yield s)) :
    Q1Ok (fun l => ∀ o ∈ l, ∃ x ∈ cands, join x = some o) (forIn cands #[] f) := by
  refine q1loop (P := fun l => ∀ o ∈ l, ∃ x ∈ cands, join x = some o) cands _ _ (fun o ho => absurd (Array.mem_toList_iff.mpr ho) List.not_mem_nil) ?_
  intro x hx s hs
  rw [hf]
  cases h : join x with
  | none => exact q1ok hs
  | some o =>
    refine q1ok ?_
    intro o' ho
    rcases Array.mem_push.mp ho with ho | rfl
    · exact hs o' ho
    · exact ⟨x, hx, h⟩

/-- From a geocentric CRS, each way through a pivot is the exact conversion to the geographic CRS of the same datum followed by one of the candidates from
there; the other way round it is the inverse of what the same search gives back to front. -/
theorem q1_geographic_geocentric_pivot (r : Unit → Gen.crs.ignf_definition.Cycle α) (s : CoordinateOperationFactory) (source target : Crs α) (rule : geodetic_ops.BallparkRule)
    (context : CoordinateOperationContext α) :
    ∀ l, CoordinateOperationFactory.geographic_geocentric_pivot.once r s source target rule context = .ok (some l) →
      (∀ x, source = .Geodetic (.Geocentric x) → ∃ middle conversion found, geodetic_ops.geocentric_intermediate source = .ok middle
        ∧ geodetic_ops.geographic_geocentric_conversion source middle = .ok conversion
        ∧ (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates s middle target context = .ok found
        ∧ ∀ o ∈ l, ∃ second ∈ found, (r ()).part0.iso19111_compound_compute_metadata #[.Conversion conversion, second] context = some o)
      ∧ ((∀ x, source ≠ .Geodetic (.Geocentric x)) → ∃ back, (r ()).part1.iso19111_factory_CoordinateOperationFactory_geographic_geocentric_pivot s target source rule context = .ok back
        ∧ l = (back.getD default).map CoordinateOperation.inverse) := by
  intro l
  suffices Q1Ok (fun o => o = some l → _) (CoordinateOperationFactory.geographic_geocentric_pivot.once r s source target rule context) from fun h => this _ h rfl
  unfold CoordinateOperationFactory.geographic_geocentric_pivot.once
  refine q1ite (fun _ => q1pure (fun h => by cases h)) (fun _ => ?_)
  extract_lets -underBinder g1 g2 g3 g4
  by_cases geo : ∃ x, source = .Geodetic (.Geocentric x)
  · obtain ⟨x, rfl⟩ := geo
    have e1 : g1 = true := rfl
    refine q1ite (fun _ => q1pure (fun h => by cases h)) (fun _ => ?_)
    refine q1ite (fun k => absurd e1 k) (fun _ => ?_)
    refine q1bind fun middle hm => q1bind fun conv hc => ?_
    refine q1bind fun found hk => q1bind fun out ho => q1pure ?_
    intro e
    rw [← Option.some.inj e]
    refine ⟨fun x _ => ⟨middle, conv, found, hm, hc, hk, ?_⟩, fun n => absurd rfl (n x)⟩
    refine q1joined (join := fun x => (r ()).part0.iso19111_compound_compute_metadata #[.Conversion conv, x] context) found _ ?_ _ ho
    intro x s
    dsimp only
    cases (r ()).part0.iso19111_compound_compute_metadata #[.Conversion conv, x] context <;> rfl
  · have e1 : g1 = false := by
      dsimp only [g1]
      split
      · exact absurd ⟨_, rfl⟩ geo
      · rfl
    refine q1ite (fun _ => q1pure (fun h => by cases h)) (fun _ => ?_)
    refine q1ite (fun _ => ?_) (fun k => absurd (by rw [e1]; decide) k)
    refine q1bind fun back hb => q1pure ?_
    intro e
    rw [← Option.some.inj e]
    exact ⟨fun x h => absurd ⟨x, h⟩ geo, fun _ => ⟨back, hb, rfl⟩⟩

/-- When a way must be given between a geocentric and a geographic CRS: one operation on the same datum; else, from the geocentric one, the exact conversion
followed by a candidate, and from the geographic one the inverses of the way back. Any other pair gets the forced ballpark. -/
theorem q1_forced_geodetic_operations (r : Unit → Gen.crs.ignf_definition.Cycle α) (s : CoordinateOperationFactory) (source target : Crs α)
    (context : CoordinateOperationContext α) :
    ∀ l, CoordinateOperationFactory.forced_geodetic_operations.once r s source target context = .ok l →
      l = (r ()).part1.iso19111_factory_forced_ballpark_operations source target
        ∨ (∃ o, equiv.same_geodetic_datum source target = true ∧ geodetic_ops.forced_geographic_geocentric source target = .ok o ∧ l = #[o])
        ∨ (∃ back, (r ()).part1.iso19111_factory_CoordinateOperationFactory_forced_geodetic_operations s target source context = .ok back ∧ l = back.map CoordinateOperation.inverse)
        ∨ ∃ middle conversion found, geodetic_ops.geocentric_intermediate source = .ok middle
          ∧ geodetic_ops.geographic_geocentric_conversion source middle = .ok conversion
          ∧ (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates s middle target context = .ok found
          ∧ ∀ o ∈ l, ∃ second ∈ found, (r ()).part0.iso19111_compound_compute_metadata #[.Conversion conversion, second] context = some o := by
  show Q1Ok _ _
  unfold CoordinateOperationFactory.forced_geodetic_operations.once
  extract_lets -underBinder g1 g2
  refine q1ite (fun _ => q1pure (Or.inl rfl)) (fun _ => ?_)
  refine q1ite (fun _ => q1pure (Or.inl rfl)) (fun _ => ?_)
  refine q1ite (fun k => q1bind fun o ho => q1pure (Or.inr (Or.inl ⟨o, k, ho, rfl⟩))) (fun _ => ?_)
  refine q1ite (fun _ => q1bind fun back hb => q1pure (Or.inr (Or.inr (Or.inl ⟨back, hb, rfl⟩)))) (fun _ => ?_)
  refine q1bind fun middle hm => q1bind fun conv hc => ?_
  refine q1bind fun found hk => q1bind fun out ho => q1pure (Or.inr (Or.inr (Or.inr ⟨middle, conv, found, hm, hc, hk, ?_⟩)))
  refine q1joined (join := fun x => (r ()).part0.iso19111_compound_compute_metadata #[.Conversion conv, x] context) found _ ?_ _ ho
  intro x s
  dsimp only
  cases (r ()).part0.iso19111_compound_compute_metadata #[.Conversion conv, x] context <;> rfl

private def Q1St {σ : Type} (G : σ → Prop) : ForInStep σ → Prop
  | .done s => G s
  | .yield s => G s

private theorem q1loopS {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Q1Ok (Q1St P) (f x s)) : Q1Ok P (forIn a init f) :=
  q1loop a init f h0 fun x hx s hs t ht => by have := step x hx s hs t ht; cases t <;> exact this

/-- Every way through a member of an ensemble has its two CRSs, or is a chain of operations; and what changes the datum in it is never a ballpark: neither
the operation between the member and the target, nor the one before it in a chain. -/
theorem q1_through_a_member (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α) :
    ∀ l, ensemble_to_other_geodetic.once r source target context = .ok l → ∀ o ∈ l,
      (∃ op o', op.has_ballpark_transformation = false ∧ o = with_endpoints_of o' source target ∧ (o' = op ∨ o' = set_interpolation_of op source
          ∨ ∃ last ctx, (r ()).part0.iso19111_compound_compute_metadata #[op, last] ctx = some o' ∨ (r ()).part0.iso19111_compound_compute_metadata #[set_interpolation_of op source, last] ctx = some o'))
        ∨ ∃ steps ctx first op, (r ()).part0.iso19111_compound_compute_metadata steps ctx = some o ∧ first ∈ steps ∧ op ∈ steps
          ∧ first.has_ballpark_transformation = false ∧ op.has_ballpark_transformation = false := by
  show Q1Ok _ _
  obtain ⟨G, eG⟩ : ∃ G : Array (CoordinateOperation α) → Prop, G = fun l => ∀ o ∈ l,
      (∃ op o', op.has_ballpark_transformation = false ∧ o = with_endpoints_of o' source target ∧ (o' = op ∨ o' = set_interpolation_of op source
          ∨ ∃ last ctx, (r ()).part0.iso19111_compound_compute_metadata #[op, last] ctx = some o' ∨ (r ()).part0.iso19111_compound_compute_metadata #[set_interpolation_of op source, last] ctx = some o'))
        ∨ ∃ steps ctx first op, (r ()).part0.iso19111_compound_compute_metadata steps ctx = some o ∧ first ∈ steps ∧ op ∈ steps
          ∧ first.has_ballpark_transformation = false ∧ op.has_ballpark_transformation = false := ⟨_, rfl⟩
  refine q1weaken (P := G) ?_ (fun l h => by rw [eG] at h; exact h)
  have nil : G #[] := by rw [eG]; intro c hc; exact absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil
  have direct : ∀ l op o', G l → op.has_ballpark_transformation = false → (o' = op ∨ o' = set_interpolation_of op source
      ∨ ∃ last ctx, (r ()).part0.iso19111_compound_compute_metadata #[op, last] ctx = some o' ∨ (r ()).part0.iso19111_compound_compute_metadata #[set_interpolation_of op source, last] ctx = some o') →
      G (l.push (with_endpoints_of o' source target)) := by
    intro l op o' hl hb h
    rw [eG] at hl ⊢
    intro o ho
    rcases Array.mem_push.mp ho with ho | rfl
    · exact hl o ho
    · exact Or.inl ⟨op, o', hb, rfl, h⟩
  have chain : ∀ l steps ctx first op o, G l → (r ()).part0.iso19111_compound_compute_metadata steps ctx = some o → first ∈ steps → op ∈ steps →
      first.has_ballpark_transformation = false → op.has_ballpark_transformation = false → G (l.push o) := by
    intro l steps ctx first op o hl h h1 h2 h3 h4
    rw [eG] at hl ⊢
    intro o' ho
    rcases Array.mem_push.mp ho with ho | rfl
    · exact hl o' ho
    · exact Or.inr ⟨steps, ctx, first, op, h, h1, h2, h3, h4⟩
  clear eG
  unfold ensemble_to_other_geodetic.once
  cases ensemble_of source with
  | none => exact q1pure nil
  | some ensemble =>
    dsimp -zeta only
    split
    · extract_lets -underBinder guarded guarded1 ctx authority factory is3 frame1 frame2 new0
      refine q1bind fun out ho => q1pure ?_
      refine q1loopS (P := G) _ _ _ nil ?_ out ho
      intro iteration _ s hs
      extract_lets -underBinder new1 middle
      refine q1bind fun out ho => q1pure ?_
      refine q1loopS (P := G) _ _ _ hs ?_ out ho
      intro member _ s hs
      split
      · split
        · extract_lets -underBinder new2 jpA
          have jpA_ok : ∀ u, Q1Ok (Q1St G) (jpA u) := by
            intro u
            dsimp -zeta only [jpA]
            split
            · refine q1bind fun crss hcrs => ?_
              extract_lets -underBinder crss'
              refine q1bind fun out ho => q1pure ?_
              refine q1loopS (P := G) _ _ _ hs ?_ out ho
              intro geog _ s hs
              extract_lets -underBinder -merge new3 ops0 last0 jpB
              have jpB_ok : ∀ u ops last, Q1Ok (Q1St G) (jpB u ops last) := by
                intro u ops last
                dsimp -zeta only [jpB]
                extract_lets -underBinder jpC
                have jpC_ok : ∀ u ops last, Q1Ok (Q1St G) (jpC u ops last) := by
                  intro u ops last
                  dsimp -zeta only [jpC]
                  refine q1ite (fun _ => ?_) (fun _ => ?_)
                  · refine q1bind fun out ho => q1pure ?_
                    refine q1loopS (P := G) _ _ _ hs ?_ out ho
                    intro op hop s hs
                    have nob : op.has_ballpark_transformation = false := by simpa using (Array.mem_filter.mp hop).2
                    extract_lets -underBinder new4 op0 jpD
                    have jpD_ok : ∀ u o, (o = op ∨ o = set_interpolation_of op source) → Q1Ok (Q1St G) (jpD u o) := by
                      intro u o ho
                      dsimp -zeta only [jpD]
                      extract_lets -underBinder jpE
                      have jpE_ok : ∀ u o', (o' = op ∨ o' = set_interpolation_of op source
                          ∨ ∃ last ctx, (r ()).part0.iso19111_compound_compute_metadata #[op, last] ctx = some o' ∨ (r ()).part0.iso19111_compound_compute_metadata #[set_interpolation_of op source, last] ctx = some o') →
                          Q1Ok (Q1St G) (jpE u o') := fun u o' h => q1pure (direct _ op o' hs nob h)
                      clear_value jpE
                      split
                      · rename_i before _
                        cases hj : (r ()).part0.iso19111_compound_compute_metadata #[o, before] ctx with
                        | none => exact q1pure hs
                        | some joined =>
                          refine jpE_ok () joined (Or.inr (Or.inr ⟨before, ctx, ?_⟩))
                          rcases ho with rfl | rfl
                          · exact Or.inl hj
                          · exact Or.inr hj
                      · exact jpE_ok () o (ho.elim Or.inl (fun h => Or.inr (Or.inl h)))
                    clear_value jpD
                    exact q1ite (fun _ => jpD_ok () _ (Or.inr rfl)) (fun _ => jpD_ok () _ (Or.inl rfl))
                  · extract_lets -underBinder -merge fc0 fo0 jpF
                    have jpF_ok : ∀ u fc fo, Q1Ok (Q1St G) (jpF u fc fo) := by
                      intro u fc fo
                      dsimp -zeta only [jpF]
                      extract_lets -underBinder jpG
                      have jpG_ok : ∀ u fc fo, Q1Ok (Q1St G) (jpG u fc fo) := by
                        intro u fc fo
                        dsimp -zeta only [jpG]
                        cases hf : Option.filter (fun op => !op.has_ballpark_transformation) (Rs.getO fo 0) with
                        | none => exact q1pure hs
                        | some first =>
                          have nob1 : first.has_ballpark_transformation = false := by simpa using (Option.filter_eq_some_iff.mp hf).2
                          refine q1bind fun out ho => q1pure ?_
                          refine q1loopS (P := G) _ _ _ hs ?_ out ho
                          intro op hop s hs
                          have nob : op.has_ballpark_transformation = false := by simpa using (Array.mem_filter.mp hop).2
                          dsimp only
                          split
                          · rename_i joined hj
                            exact q1pure (chain _ _ _ first op joined hs hj (by simp) (by simp) nob1 nob)
                          · exact q1pure hs
                      clear_value jpG
                      refine q1ite (fun _ => ?_) (fun _ => jpG_ok () _ _)
                      exact q1bind fun _ _ => jpG_ok () _ _
                    clear_value jpF
                    refine q1ite (fun _ => ?_) (fun _ => jpF_ok () _ _)
                    split
                    · refine q1bind fun _ _ => ?_
                      dsimp only
                      split
                      · exact q1bind fun _ _ => q1bind fun _ _ => jpF_ok () _ _
                      · exact jpF_ok () _ _
                    · exact jpF_ok () _ _
                clear_value jpC
                refine q1ite (fun _ => ?_) (fun _ => jpC_ok () _ _)
                exact q1bind fun _ _ => jpC_ok () _ _
              clear_value jpB
              refine q1ite (fun _ => ?_) (fun _ => jpB_ok () _ _)
              split
              · refine q1bind fun _ _ => ?_
                dsimp only
                split
                · exact q1bind fun _ _ => q1bind fun _ _ => jpB_ok () _ _
                · exact jpB_ok () _ _
              · exact jpB_ok () _ _
            · exact q1pure hs
          clear_value jpA
          refine q1ite (fun _ => q1pure hs) (fun _ => ?_)
          split
          · exact q1ite (fun _ => q1pure hs) (fun _ => jpA_ok ())
          · exact jpA_ok ()
        · exact q1pure hs
      · exact q1pure hs
    · exact q1pure nil

end ProjModel.Q1Ensemble
