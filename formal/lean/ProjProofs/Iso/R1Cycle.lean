import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: what the registry gives for a code, for any answer of the database -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.R1Cycle

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private def R1Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

private theorem r1bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → R1Ok P (k v)) : R1Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

private theorem r1pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : R1Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem r1ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → R1Ok P x) (h2 : ¬ c → R1Ok P y) :
    R1Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem r1map_error {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

private theorem r1map {ε β γ : Type} {f : β → γ} {x : Except ε β} {v : γ} (h : Except.map f x = .ok v) : ∃ b, x = .ok b ∧ v = f b := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem r1okOr {ε β : Type} {o : Option β} {e : ε} {v : β} (h : Rs.okOr o e = .ok v) : o = some v := by
  cases o <;> cases h; rfl

variable {α : Type} [Num α]

private abbrev R1deep (α : Type) [Num α] := Gen.crs.ignf_definition.deep (α := α)

/-- A geodetic CRS under the name, the mark of deprecation and the code of a row of the registry. -/
def R1Named (f : AuthorityFactory α) (code name : String) (deprecated : Cell α) (c : GeodeticCRS α) : Prop :=
  c.name = name ∧ (Crs.Geodetic c).is_deprecated = deprecated.flag
    ∧ (f.authority ≠ "" → code ≠ "" → c.identifiers = #[Identifier.new (α := α) f.authority code])

private theorem r1own {f : AuthorityFactory α} {code name remarks table : String} {deprecated : Cell α} {i : Identified α}
    (h : f.properties code name deprecated remarks table = .ok i) :
    i.name = name ∧ i.deprecated = deprecated.flag ∧ (f.authority ≠ "" → code ≠ "" → i.identifiers = #[Identifier.new (α := α) f.authority code]) := by
  unfold AuthorityFactory.properties at h
  obtain ⟨d, _, h⟩ := LotC.bind_eq_ok h
  cases h
  refine ⟨?_, rfl, fun a b => ?_⟩
  · dsimp only [Identified.with_id, Identified.named, Id.run]; split <;> rfl
  · simp [Identified.with_id, Identified.named, Id.run, a, b]

private theorem r1with {f : AuthorityFactory α} {code name : String} {deprecated : Cell α} {i : Identified α}
    (h : i.name = name ∧ i.deprecated = deprecated.flag ∧ (f.authority ≠ "" → code ≠ "" → i.identifiers = #[Identifier.new (α := α) f.authority code]))
    (g : GeodeticCRS α) : R1Named f code name deprecated (with_identified g i) := by
  cases g <;> exact h

private theorem r1text (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code text name : String) (deprecated : Cell α) (remarks : String) :
    R1Ok (R1Named f code name deprecated) (AuthorityFactory.expand_geodetic_text.once r f code text name deprecated remarks) := by
  unfold AuthorityFactory.expand_geodetic_text.once
  refine r1bind fun own ho => r1bind fun object hp => ?_
  have ho := r1own ho
  dsimp only
  split
  · rename_i b
    refine r1bind fun g hg => ?_
    intro c h
    have h := r1okOr h
    have := r1with ho g
    revert h
    cases g <;> (intro h; cases h; exact this)
  · intro c h
    obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.mp (r1okOr h)
    rw [← e]; exact r1with ho g

private theorem r1fromtext (n : ℕ) (f : AuthorityFactory α) (code text name : String) (deprecated : Cell α) (remarks : String) :
    R1Ok (R1Named f code name deprecated) (AuthorityFactory.geodetic_crs_from_text.once (R1deep α (n + 1)) f code text name deprecated remarks) := by
  unfold AuthorityFactory.geodetic_crs_from_text.once
  refine r1ite (fun _ v hv => by cases hv) (fun _ => ?_)
  exact r1text (R1deep α n) f code text name deprecated remarks

/-- A geodetic CRS that the registry keeps as a text (WKT, PROJ or a code) comes out under the name, the code and the mark of deprecation of its row,
whatever the text says of itself, also when the text is a bound CRS. -/
theorem r1_geodetic_crs_from_text (f : AuthorityFactory α) (code text name : String) (deprecated : Cell α) (remarks : String) (c : GeodeticCRS α)
    (h : f.geodetic_crs_from_text code text name deprecated remarks = .ok c) : R1Named f code name deprecated c :=
  r1fromtext 999999 f code text name deprecated remarks c h

private theorem r1geodetic (n : ℕ) (f : AuthorityFactory α) (code : String) (filter : GeodeticFilter) :
    R1Ok (fun c => ∃ sql row, f.one sql code = .ok row ∧ R1Named f code (Rs.idx row 0).text (Rs.idx row 7) c)
      (AuthorityFactory.geodetic_crs.once (R1deep α (n + 2)) f code filter) := by
  unfold AuthorityFactory.geodetic_crs.once
  extract_lets -underBinder sql0 rest
  have rest_ok : ∀ u sql, R1Ok (fun c => ∃ sql row, f.one sql code = .ok row ∧ R1Named f code (Rs.idx row 0).text (Rs.idx row 7) c) (rest u sql) := by
    intro u sql
    dsimp -zeta only [rest]
    refine r1bind fun row hr => ?_
    have hr := r1map_error hr
    dsimp only
    refine r1ite (fun _ => ?_) (fun _ => ?_)
    · intro c hc
      refine ⟨_, row, hr, ?_⟩
      exact r1fromtext n f code _ _ _ _ c hc
    · refine r1bind fun cs hcs => r1bind fun d hd => ?_
      split <;> refine r1bind fun own ho => ?_ <;> (have ho := r1own ho) <;> split <;>
        first
          | exact r1pure ⟨_, row, hr, ho⟩
          | (intro v hv; cases hv)
  split
  · exact rest_ok () _
  · exact rest_ok () _

/-- Asking the registry for a geodetic CRS gives the one of the code asked for: there is a row for this authority and this code, and the CRS wears the
name of the row, its mark of deprecation and this code as its only identifier, whether the row has columns or a text. -/
theorem r1_create_geodetic_crs (f : AuthorityFactory α) (code : String) (c : GeodeticCRS α) (h : f.create_geodetic_crs code = .ok c) :
    ∃ sql row, f.one sql code = .ok row ∧ R1Named f code (Rs.idx row 0).text (Rs.idx row 7) c :=
  r1geodetic 999997 f code .Any c h

/-- What the kind of an operation must be, for the type its row says. -/
def R1Kind (type : String) (o : CoordinateOperation α) : Prop :=
  (type = "conversion" ∧ ∃ c, o = .Conversion c)
    ∨ ((type = "helmert_transformation" ∨ type = "grid_transformation") ∧ ∃ t, o = .Transformation t)
    ∨ type = "other_transformation" ∨ (type = "concatenated_operation" ∧ ∃ c, o = .Concatenated c)

private theorem r1operation (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code : String) (steps : ConcatenatedSteps) (grids : AlternativeGridNames) :
    R1Ok (fun o => ∃ sql row, f.one sql code = .ok row ∧ R1Kind (Rs.idx row 0).text o)
      (AuthorityFactory.create_coordinate_operation_typed.once r f code steps grids "") := by
  unfold AuthorityFactory.create_coordinate_operation_typed.once
  have e : ("".isEmpty = true) := rfl
  dsimp only
  rw [ite_eq_left e]
  refine r1bind fun row hr => ?_
  have hr := r1map_error hr
  generalize ht : (Rs.idx row 0).text = type
  suffices k : R1Ok (R1Kind (α := α) type) _ from fun o ho => ⟨_, row, hr, ht ▸ k o ho⟩
  split
  · exact r1bind (fun c _ => r1pure (Or.inl ⟨rfl, c, rfl⟩))
  · intro v hv
    obtain ⟨b, _, hb⟩ := r1map hv
    exact Or.inr (Or.inl ⟨Or.inl rfl, b, hb⟩)
  · intro v hv
    refine Or.inr (Or.inl ⟨Or.inr rfl, ?_⟩)
    refine (?_ : R1Ok (fun v => ∃ t, v = CoordinateOperation.Transformation t) (AuthorityFactory.with_proj_grid_names f grids _)) v hv
    unfold AuthorityFactory.with_proj_grid_names
    refine r1ite (fun _ v hv => by obtain ⟨b, _, hb⟩ := r1map hv; exact ⟨b, hb⟩) (fun _ => r1bind (fun o ho => ?_))
    obtain ⟨t, _, rfl⟩ := r1map ho
    refine r1bind (fun x _ => ?_)
    cases x with
    | some y => exact r1pure ⟨y, rfl⟩
    | none => exact r1pure ⟨t, rfl⟩
  · intro v hv; exact Or.inr (Or.inr (Or.inl rfl))
  · refine r1ite (fun e => ?_) (fun _ v hv => by cases hv)
    intro v hv
    obtain ⟨b, _, hb⟩ := r1map hv
    exact Or.inr (Or.inr (Or.inr ⟨rfl, b, hb⟩))
  · intro v hv; cases hv

/-- An operation asked for by its code exists in the registry, and is of the kind that its row says: a conversion, a transformation or a chain. A type
that is none of the five known ones gives an error. A search that meets the code of an operation reads it in the same way, in the database of the
search and with the authority of the code. The kind is not said for the type `other_transformation`. -/
theorem r1_create_coordinate_operation :
    (∀ (f : AuthorityFactory α) (code : String) (grids : AlternativeGridNames) (o : CoordinateOperation α), f.create_coordinate_operation code grids = .ok o →
        ∃ sql row, f.one sql code = .ok row ∧ R1Kind (Rs.idx row 0).text o)
      ∧ ∀ (context : CoordinateOperationContext α) (authority code : String) (o : CoordinateOperation α), registered_operation context authority code = .ok o →
        ∃ sql row, (AuthorityFactory.create context.db authority).one sql code = .ok row ∧ R1Kind (Rs.idx row 0).text o :=
  ⟨fun f code grids o h => r1operation (R1deep α 999999) f code .Allow grids o h,
    fun context authority code o h => r1operation (R1deep α 999998) (AuthorityFactory.create context.db authority) code .Allow .Proj o h⟩

end ProjModel.R1Cycle
