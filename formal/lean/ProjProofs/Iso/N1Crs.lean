import ProjProofs.LemmasC
import ProjProofs.Iso.M2Database
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the CRSs and the operations built from a row of the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Crs

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

/-- What is known of the value of a computation when it does not fail. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

theorem Ok.bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Ok P (k v)) : Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

theorem Ok.pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

theorem Ok.ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Ok P x) (h2 : ¬ c → Ok P y) :
    Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

/-- A loop that keeps `P` and never stops early. -/
def Stays {σ : Type} (P : σ → Prop) (t : ForInStep σ) : Prop := ∃ s, t = .yield s ∧ P s

theorem Ok.loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Ok (Stays P) (f x s)) : Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  obtain ⟨s', rfl, h⟩ := step _ (Array.getElem_mem hi) s hs t ht
  exact h

theorem Ok.next {ε σ : Type} {P : σ → Prop} {s : σ} (h : P s) : Ok (Stays P) (Pure.pure (ForInStep.yield s) : Except ε _) :=
  Ok.pure ⟨s, rfl, h⟩

variable {α : Type} [Num α]

theorem mapError_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- An identification that carries a name, and as its only identifier the authority and the code asked for when neither is empty. -/
def Wears (i : Identified α) (f : AuthorityFactory α) (code name : String) (deprecated : Cell α) : Prop :=
  i.name = name ∧ i.deprecated = deprecated.flag ∧ (f.authority ≠ "" → code ≠ "" → i.identifiers = #[Identifier.new (α := α) f.authority code])

theorem wears {f : AuthorityFactory α} {code name remarks table : String} {deprecated : Cell α} {i : Identified α}
    (h : f.properties code name deprecated remarks table = .ok i) : Wears i f code name deprecated := by
  obtain ⟨a, b, _, _, c⟩ := M2.properties_spec f code name remarks table deprecated i h
  exact ⟨a, b, c⟩

/-- The CRS that a pair of cells names, or none when there is no authority. -/
def Names (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (auth code : String) (c : Option (Crs α)) : Prop :=
  (auth = "" ∧ c = none) ∨ (auth ≠ "" ∧ ∃ crs, c = some crs ∧ (r ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (f.child auth) code = .ok crs)

/-- A transformation of the registry: its name, the code asked for, the source and the target its row names, and the parameters read. -/
def TransformationOf (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code name : String) (deprecated : Cell α)
    (source target : String × String) (parameters : Array (Parameter α)) (t : Transformation α) : Prop :=
  Wears t.identified f code name deprecated ∧ Names r f source.1 source.2 t.source ∧ Names r f target.1 target.2 t.target
    ∧ t.parameters = parameters ∧ t.inverted = false

theorem finish_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α)
    (code table name description method_auth method_code method_name source_auth source_code target_auth target_code : String)
    (accuracy : Cell α) (version : String) (deprecated : Cell α) (parameters : Array (Parameter α)) (interpolation : Option (Crs α))
    (motion : PointMotion) :
    Ok (fun t => TransformationOf r f code name deprecated (source_auth, source_code) (target_auth, target_code) parameters t
        ∧ t.interpolation = interpolation ∧ t.accuracy = accuracy_of accuracy)
      (AuthorityFactory.finish_transformation.once r f code table name description method_auth method_code method_name source_auth source_code
        target_auth target_code accuracy version deprecated parameters interpolation motion) := by
  unfold AuthorityFactory.finish_transformation.once
  dsimp only
  refine Ok.ite (fun a => ?_) (fun a => Ok.bind (fun s hs => ?_)) <;> refine Ok.ite (fun b => ?_) (fun b => Ok.bind (fun t ht => ?_))
    <;> refine Ok.bind (fun i hi => Ok.pure ⟨⟨wears hi, ?_, ?_, rfl, rfl⟩, rfl, rfl⟩)
  all_goals first
    | exact Or.inl ⟨by simpa using a, rfl⟩
    | exact Or.inl ⟨by simpa using b, rfl⟩
    | exact Or.inr ⟨by simpa using a, _, rfl, hs⟩
    | exact Or.inr ⟨by simpa using b, _, rfl, ht⟩

/-- A transformation made of a row goes from the CRS that the row names as its source to the one it names as its target, under the code asked
for, with the parameters it was given. -/
theorem n1_finish_transformation (f : AuthorityFactory α)
    (code table name description method_auth method_code method_name source_auth source_code target_auth target_code : String)
    (accuracy : Cell α) (version : String) (deprecated : Cell α) (parameters : Array (Parameter α)) (interpolation : Option (Crs α))
    (motion : PointMotion) :
    Ok (fun t => TransformationOf (Gen.crs.ignf_definition.deep Rs.loopFuel) f code name deprecated (source_auth, source_code) (target_auth, target_code) parameters t
        ∧ t.interpolation = interpolation ∧ t.accuracy = accuracy_of accuracy)
      (f.finish_transformation code table name description method_auth method_code method_name source_auth source_code
        target_auth target_code accuracy version deprecated parameters interpolation motion) :=
  finish_once _ f code table name description method_auth method_code method_name source_auth source_code target_auth target_code accuracy
    version deprecated parameters interpolation motion

/-- The parameters of a Helmert transformation begin with the three translations of the row and, when the row has a rotation, the three
rotations and the scale difference, in that order, in the units the row names. -/
def HelmertParameters (f : AuthorityFactory α) (row : Array (Cell α)) (parameters : Array (Parameter α)) : Prop :=
  ∃ x y z ut first rest, (f.child (Rs.idx row 13).text).create_unit_of_measure (Rs.idx row 14).text = .ok ut
    ∧ helmert_parameter "X-axis translation" "8605" (Rs.idx row 10) ut = .ok x
    ∧ helmert_parameter "Y-axis translation" "8606" (Rs.idx row 11) ut = .ok y
    ∧ helmert_parameter "Z-axis translation" "8607" (Rs.idx row 12) ut = .ok z
    ∧ parameters = #[x, y, z] ++ first ++ rest
    ∧ (((Rs.idx row 15).empty = true ∧ first = #[]) ∨ ((Rs.idx row 15).empty = false ∧ ∃ rx ry rz s ur us, first = #[rx, ry, rz, s]
      ∧ (f.child (Rs.idx row 18).text).create_unit_of_measure (Rs.idx row 19).text = .ok ur
      ∧ helmert_parameter "X-axis rotation" "8608" (Rs.idx row 15) ur = .ok rx ∧ helmert_parameter "Y-axis rotation" "8609" (Rs.idx row 16) ur = .ok ry
      ∧ helmert_parameter "Z-axis rotation" "8610" (Rs.idx row 17) ur = .ok rz ∧ helmert_parameter "Scale difference" "8611" (Rs.idx row 20) us = .ok s))

/-- The transformation that a row of `helmert_transformation` says: from the source to the target of the row, under the code asked for. -/
def HelmertOf (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code : String) (t : Transformation α) : Prop :=
  ∃ sql row, f.one sql code = .ok row ∧ TransformationOf r f code (Rs.idx row 0).text (Rs.idx row 45)
    ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) t.parameters t ∧ HelmertParameters f row t.parameters

theorem HelmertParameters.push {f : AuthorityFactory α} {row : Array (Cell α)} {l : Array (Parameter α)} (h : HelmertParameters f row l) (p : Parameter α) :
    HelmertParameters f row (l.push p) := by
  obtain ⟨x, y, z, ut, first, rest, u, a, b, c, e, d⟩ := h
  exact ⟨x, y, z, ut, first, rest.push p, u, a, b, c, by rw [e, Array.append_push], d⟩

theorem helmert_once (r r' : Unit → Gen.crs.ignf_definition.Cycle α)
    (fin : ∀ f code table a b c d e g h i j k l m n o p, (r ()).part1.iso19111_factory_AuthorityFactory_finish_transformation f code table a b c d e g h i j k l m n o p
      = AuthorityFactory.finish_transformation.once r' f code table a b c d e g h i j k l m n o p)
    (f : AuthorityFactory α) (code : String) :
    Ok (HelmertOf r' f code)
      (AuthorityFactory.helmert.once r f code) := by
  unfold AuthorityFactory.helmert.once
  refine Ok.bind (fun row hr => Ok.bind (fun ut hu => Ok.bind (fun x hx => Ok.bind (fun y hy => Ok.bind (fun z hz => ?_)))))
  extract_lets start t0 rates close none' more t1 t2
  have close_ok : ∀ u p, HelmertParameters f row p → Ok (HelmertOf r' f code) (close u p) := by
    intro u p hp
    dsimp only [close]
    rw [fin]
    intro t ht
    have := (finish_once r' f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ht).1
    exact ⟨_, row, hr, ⟨this.1, this.2.1, this.2.2.1, rfl, this.2.2.2.2⟩, by rw [this.2.2.2.1]; exact hp⟩
  have more_ok : ∀ u p, HelmertParameters f row p → Ok (HelmertOf r' f code) (more u p) := by
    intro u p hp
    clear_value close rates
    dsimp -zeta only [more]
    extract_lets last
    have last_ok : ∀ u e, Ok (HelmertOf r' f code) (last u e) := by
      intro u e
      dsimp only [last]
      refine Ok.ite (fun _ => ?_) (fun _ => ?_)
      · refine Ok.bind (fun _ _ => Ok.bind (fun _ _ => Ok.bind (fun _ _ => Ok.bind (fun a _ => Ok.bind (fun b _ => Ok.bind (fun c _ => Ok.bind (fun d _ =>
          Ok.bind (fun e' _ => Ok.bind (fun g _ => Ok.bind (fun i _ => ?_))))))))))
        have h7 := (((((((hp.push a).push b).push c).push d).push e').push g).push i)
        split
        · exact Ok.bind (fun j _ => close_ok () _ (h7.push j))
        · exact close_ok () _ h7
      · split
        · exact Ok.bind (fun j _ => close_ok () _ (hp.push j))
        · refine Ok.ite (fun _ => ?_) (fun _ => close_ok () _ hp)
          exact Ok.bind (fun _ _ => Ok.bind (fun a _ => Ok.bind (fun b _ => Ok.bind (fun c _ => close_ok () _ (((hp.push a).push b).push c)))))
    clear_value last
    refine Ok.ite (fun _ => ?_) (fun _ => Ok.bind (fun u _ => ?_))
    · exact last_ok () none'
    · exact last_ok () (some u)
  refine Ok.ite (fun n => ?_) (fun n => more_ok () _ ⟨x, y, z, ut, #[], #[], hu, hx, hy, hz, rfl, Or.inl ⟨by simpa using n, rfl⟩⟩)
  refine Ok.bind (fun ur hur => Ok.bind (fun rx h1 => Ok.bind (fun ry h2 => Ok.bind (fun rz h3 => ?_))))
  have seven : ∀ us s, helmert_parameter "Scale difference" "8611" (Rs.idx row 20) us = .ok s →
      HelmertParameters f row ((((start.push rx).push ry).push rz).push s) := fun us s h4 =>
    ⟨x, y, z, ut, #[rx, ry, rz, s], #[], hu, hx, hy, hz, rfl, Or.inr ⟨by simpa using n, rx, ry, rz, s, ur, us, rfl, hur, h1, h2, h3, h4⟩⟩
  exact Ok.ite (fun _ => Ok.bind (fun s h4 => more_ok () _ (seven _ s h4)))
    (fun _ => Ok.bind (fun us _ => Ok.bind (fun s h4 => more_ok () _ (seven _ s h4))))

/-- A Helmert transformation of the registry goes from the source its row names to the target its row names, and its parameters begin with the
three translations and, when the row has a rotation, the three rotations and the scale, in that order and in the units of the row. -/
theorem n1_helmert (f : AuthorityFactory α) (code : String) :
    Ok (HelmertOf (Gen.crs.ignf_definition.deep 999999) f code)
      (f.helmert code) :=
  helmert_once (Gen.crs.ignf_definition.deep (999999 + 1)) (Gen.crs.ignf_definition.deep 999999)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) f code

end ProjModel.N1Crs
