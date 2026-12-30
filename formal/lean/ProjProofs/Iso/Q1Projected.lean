import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s19

/-! # `iso19111::factory`: a projected CRS found again in the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Projected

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

/-- A projected CRS found again in the registry is built, without error, for a row that the registry answered; one whose method has no EPSG code finds nothing. -/
theorem q1_create_projected_crs_from_existing (r : Unit → AuthorityFactory.create_compound_crs_from_existing.Cycle α) (f : AuthorityFactory α) (crs : ProjectedCRS α) :
    (epsg_code_of_identifiers (α := α) crs.deriving_conversion.method'.identifiers = 0 → AuthorityFactory.create_projected_crs_from_existing.once r f crs = #[])
      ∧ ∀ c ∈ AuthorityFactory.create_projected_crs_from_existing.once r f crs, ∃ sql params rows, f.db.text_rows sql params = .ok rows
        ∧ ∃ row ∈ rows, (f.child (Rs.idx row 0)).create_projected_crs (Rs.idx row 1) = .ok c := by
  constructor
  · intro h
    unfold AuthorityFactory.create_projected_crs_from_existing.once
    dsimp -zeta only
    extract_lets -underBinder a b d
    exact ite_eq_left h
  · obtain ⟨G, eG⟩ : ∃ G : Array (ProjectedCRS α) → Prop, G = fun l => ∀ c ∈ l, ∃ sql params rows, f.db.text_rows sql params = .ok rows
        ∧ ∃ row ∈ rows, (f.child (Rs.idx row 0)).create_projected_crs (Rs.idx row 1) = .ok c := ⟨_, rfl⟩
    suffices G (AuthorityFactory.create_projected_crs_from_existing.once r f crs) by rw [eG] at this; exact this
    have nil : G #[] := by rw [eG]; intro c hc; exact absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil
    let R : Id (Array (ProjectedCRS α)) → Prop := fun x => G (Id.run x)
    have none' : R (pure #[]) := nil
    have fork : ∀ {c : Prop} [Decidable c] {x y : Id (Array (ProjectedCRS α))}, (c → R x) → (¬ c → R y) → R (if c then x else y) := fun h1 h2 => q1if (P := R) h1 h2
    have grow : ∀ sql params rows, f.db.text_rows sql params = .ok rows → ∀ row ∈ rows, ∀ s, G s →
        ∀ found, (f.child (Rs.idx row 0)).create_projected_crs (Rs.idx row 1) = .ok found → G (s.push found) := by
      intro sql params rows h row hr s hs found hc
      rw [eG] at hs ⊢
      intro c hc'
      rcases Array.mem_push.mp hc' with hc' | rfl
      · exact hs c hc'
      · exact ⟨sql, params, rows, h, row, hr, hc⟩
    clear eG
    unfold AuthorityFactory.create_projected_crs_from_existing.once
    show R _
    extract_lets -underBinder conversion method method_code base candidates jpA
    have jpA_ok : ∀ u cand, R (jpA u cand) := by
      intro u cand
      dsimp -zeta only [jpA]
      extract_lets -underBinder unit
      cases he : base.ellipsoid with
      | none => exact none'
      | some e =>
        dsimp -zeta only
        extract_lets -underBinder semi sql params jpB
        have jpB_ok : ∀ u s p, R (jpB u s p) := by
          intro u s p
          dsimp -zeta only [jpB]
          extract_lets -underBinder sql1 params1 jpC sql2 params2
          have jpC_ok : ∀ u s p, R (jpC u s p) := by
            intro u s p
            dsimp -zeta only [jpC]
            extract_lets -underBinder h1 l1 p1 h2 l2 p2
            refine q1bindI (Q := G) (fun _ => True) trivial (fun st _ => ?_)
            extract_lets -underBinder a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 jpD
            have jpD_ok : ∀ u s p, R (jpD u s p) := by
              intro u s p
              dsimp -zeta only [jpD]
              extract_lets -underBinder res
              cases hq : f.db.text_rows s p with
              | error e => exact none'
              | ok rows =>
                dsimp -zeta only
                refine q1bindI (Q := G) G ?_ (fun st hst => ?_)
                · refine q1loopI (P := G) rows _ _ nil ?_
                  intro row hr s hs
                  dsimp only
                  by_cases hb : equiv.equivalent_name_bigger_differences (α := α) crs.name (Rs.idx row 2) = true
                  · rw [ite_eq_left hb]
                    have key := grow _ _ rows hq row hr s hs
                    generalize (f.child (Rs.idx row 0)).create_projected_crs (Rs.idx row 1) = z at key ⊢
                    cases z with
                    | error e => exact hs
                    | ok x => exact key x rfl
                  · rw [ite_eq_right hb]
                    exact hs
                · extract_lets -underBinder res1 q7 s8 jpE
                  have jpE_ok : ∀ u q s, R (jpE u q s) := by
                    intro u q s
                    dsimp -zeta only [jpE]
                    extract_lets -underBinder text s9 q9 mapping jpF
                    have jpF_ok : ∀ u q s, R (jpF u q s) := by
                      intro u q s
                      dsimp -zeta only [jpF]
                      extract_lets -underBinder jpG
                      have jpG_ok : ∀ u q s, R (jpG u q s) := by
                        intro u q s
                        dsimp -zeta only [jpG]
                        extract_lets -underBinder jpH
                        have jpH_ok : ∀ u q s, R (jpH u q s) := by
                          intro u q s
                          dsimp -zeta only [jpH]
                          extract_lets -underBinder s10 jpI
                          have jpI_ok : ∀ u q s, R (jpI u q s) := by
                            intro u q s
                            dsimp -zeta only [jpI]
                            extract_lets -underBinder more jpJ
                            have jpJ_ok : ∀ u l, G l → R (jpJ u l) := by
                              intro u l hl
                              dsimp -zeta only [jpJ]
                              extract_lets -underBinder jpK
                              have jpK_ok : ∀ u l, G l → R (jpK u l) := fun u l h => h
                              clear_value jpK
                              refine fork (fun _ => ?_) (fun _ => jpK_ok () _ hl)
                              refine q1bindI (Q := G) G ?_ (fun st hst => jpK_ok () _ hst)
                              cases hm : f.db.text_rows s q with
                              | error e =>
                                have : more = #[] := by dsimp only [more]; rw [hm]; rfl
                                rw [this]
                                exact q1loopI (P := G) #[] _ _ hl (fun x hx => absurd (Array.mem_toList_iff.mpr hx) List.not_mem_nil)
                              | ok rows' =>
                                have : more = rows' := by dsimp only [more]; rw [hm]; rfl
                                rw [this]
                                refine q1loopI (P := G) rows' _ _ hl ?_
                                intro row hr s hs
                                dsimp only
                                have key := grow _ _ rows' hm row hr s hs
                                generalize (f.child (Rs.idx row 0)).create_projected_crs (Rs.idx row 1) = z at key ⊢
                                cases z with
                                | error e => exact hs
                                | ok x => exact key x rfl
                            clear_value jpJ
                            refine fork (fun _ => ?_) (fun _ => jpJ_ok () _ hst)
                            refine q1bindI (Q := G) G ?_ (fun st hst => jpJ_ok () _ hst)
                            refine q1loopI (P := G) rows _ _ hst ?_
                            intro row hr s hs
                            dsimp only
                            have key := grow _ _ rows hq row hr s hs
                            generalize (f.child (Rs.idx row 0)).create_projected_crs (Rs.idx row 1) = z at key ⊢
                            cases z with
                            | error e => exact hs
                            | ok x => exact key x rfl
                          clear_value jpI
                          exact fork (fun _ => jpI_ok () _ _) (fun _ => jpI_ok () _ _)
                        clear_value jpH
                        cases esri_method conversion method.name' method_code with
                        | none => exact jpH_ok () _ _
                        | some esri =>
                          dsimp -zeta only
                          extract_lets -underBinder s11 pattern easting jpX
                          have jpX_ok : ∀ u p, R (jpX u p) := by
                            intro u p
                            dsimp -zeta only [jpX]
                            extract_lets -underBinder latitude jpY
                            have jpY_ok : ∀ u p, R (jpY u p) := fun u p => jpH_ok () _ _
                            clear_value jpY latitude
                            cases latitude <;> exact jpY_ok () _
                          clear_value jpX easting
                          cases easting <;> exact jpX_ok () _
                      clear_value jpG
                      split <;> exact jpG_ok () _ _
                    clear_value jpF
                    split
                    · dsimp only
                      split <;> exact jpF_ok () _ _
                    · exact jpF_ok () _ _
                  clear_value jpE
                  refine fork (fun _ => hst) (fun _ => ?_)
                  refine fork (fun _ => ?_) (fun _ => jpE_ok () _ _)
                  exact jpE_ok () _ _
            clear_value jpD
            refine fork (fun _ => ?_) (fun _ => jpD_ok () _ _)
            exact q1bindI (Q := G) (fun _ => True) trivial (fun st _ => jpD_ok () _ _)
          clear_value jpC
          exact fork (fun _ => jpC_ok () _ _) (fun _ => jpC_ok () _ _)
        clear_value jpB
        refine fork (fun _ => ?_) (fun _ => jpB_ok () _ _)
        exact jpB_ok () _ _
    clear_value jpA
    refine fork (fun _ => none') (fun _ => ?_)
    clear_value candidates base
    cases base with
    | Geographic g =>
      dsimp only
      cases geographic_with_other_axis_order g <;> exact jpA_ok () _
    | _ => exact jpA_ok () _

end ProjModel.Q1Projected
