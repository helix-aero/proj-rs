import ProjModel.Gen.iso19111.projfam.s05
import Mathlib.Tactic
import Lean.Elab.Tactic

/-! # `iso19111::projstring`: the projected CRS of a PROJ string -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Projected

open ProjModel Gen.iso19111 Gen.iso19111.projstring

variable {α : Type} [Num α]

private def R2Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

private theorem r2i_bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : R2Ens x P)
    (hk : ∀ a, P a → R2Ens (k a) Q) : R2Ens (x >>= k) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => exact hk a (h a rfl) r e

private theorem r2i_any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, R2Ens (k a) Q) :
    R2Ens (x >>= k) Q := r2i_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

private theorem r2i_pure {a : β} {Q : β → Prop} (h : Q a) : R2Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

private theorem r2i_throw {e : ε} {Q : β → Prop} : R2Ens (throw e : Except ε β) Q := by
  intro r e; cases e

private theorem r2i_let {A : Type} {B : A} {F : A → Except ε β} {Q : β → Prop} (P : A → Prop) (hB : P B) (h : ∀ j, P j → R2Ens (F j) Q) :
    R2Ens (let j := B; F j) Q := h B hB

private theorem r2i_throw_bind {e : ε} {k : β → Except ε γ} {Q : γ → Prop} : R2Ens ((throw e : Except ε β) >>= k) Q := by
  intro r e; cases e

private theorem r2i_self {x : Except ε β} : R2Ens x fun r => x = .ok r := fun _ h => h

private theorem r2i_list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : List ι → σ → Prop) (d : List ι) (s : σ)
    (h0 : I d s) (step : ∀ i ∈ l, ∀ d s, I d s → R2Ens (f i s) fun r => ∃ t, r = .yield t ∧ I (d ++ [i]) t) :
    R2Ens (forIn l s f) (I (d ++ l)) := by
  induction l generalizing s d with
  | nil => simpa using r2i_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine r2i_bind (step i List.mem_cons_self d s h0) ?_
    rintro _ ⟨t, rfl, ht⟩
    have := ih (d ++ [i]) t ht fun j hj => step j (List.mem_cons_of_mem _ hj)
    simpa using this

private theorem r2i_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : List ι → σ → Prop) (s : σ)
    (h0 : I [] s) (step : ∀ i ∈ l, ∀ d s, I d s → R2Ens (f i s) fun r => ∃ t, r = .yield t ∧ I (d ++ [i]) t) :
    R2Ens (forIn l s f) (I l.toList) := by
  rw [← Array.forIn_toList]
  exact r2i_list l.toList f I [] s h0 fun i hi => step i (Array.mem_toList_iff.1 hi)

private theorem r2i_ite {c : Prop} [Decidable c] {a b : Except ε β} {Q : β → Prop} (ha : c → R2Ens a Q) (hb : ¬c → R2Ens b Q) :
    R2Ens (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

end ens

private def r2_split (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
  match e.consumeMData with
  | .app (.app f x) q => some (f, x.consumeMData, q)
  | _ => none

open Lean Meta Elab Tactic in
local elab "r2_let" x:ident h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, y, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE _ t v b _ := y | throwError "not a let"
  let rest ← withLocalDeclD x.getId t fun j => do
    withLocalDeclD h.getId (← mkEq j v) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let next ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 next v (← mkEqRefl v))
  let (_, m) ← next.mvarId!.introNP 2
  replaceMainGoal [m]

open Lean Meta Elab Tactic in
local elab "r2_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  replaceMainGoal [← g.change (mkApp2 f x.headBeta q) (checkDefEq := false)]

open Lean Meta Elab Tactic in
local elab "r2_jp" p:(ppSpace colGt term:max)? : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE n t v b _ := x | throwError "not a let"
  let given ← p.mapM fun s => do elabTermEnsuringType s (← mkArrow t (mkSort .zero))
  let all (j : Expr) : MetaM Expr := match given with
    | some p => return (mkApp p j).headBeta
    | none => forallTelescope t fun xs _ => do
      if xs.isEmpty then throwError "not a function"
      mkForallFVars xs (mkApp2 f (mkAppN j xs).headBeta q)
  let first ← mkFreshExprSyntheticOpaqueMVar (← all v)
  let rest ← withLocalDeclD n t fun j => do
    withLocalDeclD `keep (← all j) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let second ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 second v first)
  replaceMainGoal [first.mvarId!, second.mvarId!]

open Lean Meta Elab Tactic in
local elab "r2_match" : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  match ← reduceMatcher? x with
  | .reduced z => replaceMainGoal [← g.change (mkApp2 f z.headBeta q) (checkDefEq := false)]
  | _ => throwError "stuck"

private theorem r2_or {β : Type} {x y : Option β} {P : β → Prop} (hx : ∀ m, x = some m → P m) (hy : ∀ m, y = some m → P m) :
    ∀ m, x.or y = some m → P m := by
  intro m h
  cases x with
  | none => exact hy m (by simpa using h)
  | some a => exact hx m (by simpa using h)

private theorem r2_okOr {β ε : Type} {x : Option β} {e : ε} {v : β} (h : Rs.okOr x e = .ok v) : x = some v := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

variable (α) in
/-- The methods a PROJ name is looked for in. -/
def r2_methods : Array parammap.MethodMap := parammap.PROJECTION_METHODS (α := α) ++ parammap.OTHER_METHODS (α := α)

/-- The parameter `q` is the one of the table entry `param`: its name and code, and the number written in the string, or the default
when the string has none; a linear value is in metres in the string and in `unit` in the CRS. -/
def R2Value (proj : String) (toks : Array (String × String)) (unit : model.UnitOfMeasure α) (param : parammap.ParamMap)
    (q : model.Parameter α) : Prop :=
  ∃ x : α, ((∃ text, param_token (α := α) toks (param.proj_name.getD "") = some text ∧
      (if param.unit = .Angular then angular_value text else (Rs.parseF text : Except Unit α).toOption) = some x) ∨
    (param_token (α := α) toks (param.proj_name.getD "") = none ∧ x = parameter_default proj param toks)) ∧
  q = model.Conversion.parameter param.wkt2_name (epsg_identifier (α := α) param.epsg_code).1 (epsg_identifier (α := α) param.epsg_code).2
    (match param.unit with
      | .Angular => model.ParameterValue.angle x
      | .Scale => model.ParameterValue.scale x
      | _ => .Measure { value := x / unit.conversion_to_si, unit := unit })

/-- What a string without `+proj=utm` gives. `proj` and `toks` are the name and the keys once `method_spelling` read them. -/
def R2FromProj (tokens : Array (String × String)) (crs : model.Crs α) : Prop :=
  ∃ (proj : String) (toks : Array (String × String)) (d : model.GeodeticReferenceFrame α) (unit : model.UnitOfMeasure α),
    bound_import.build_unit tokens "units" "to_meter" = .ok unit ∧
    (named_ellipsoid_datum "bessel" none = .ok d ∨ datum_from_proj tokens = .ok d) ∧
    method_spelling (token (α := α) tokens "proj") tokens (proj_crs.grid_datum d tokens).ellipsoid' = .ok (proj, toks) ∧
    ((token (α := α) toks "type" = "crs" ∧ is_pj_list_name (α := α) proj = true ∧
      (derived_geographic_ob_tran toks = .ok (some crs) ∨
        derived_geographic_ob_tran (α := α) toks = .ok none ∧ proj_based_projected toks = .ok crs)) ∨
     ∃ (method : parammap.MethodMap) (p : model.ProjectedCRS α), crs = .Projected p ∧ method ∈ r2_methods α ∧
      (method.proj_name = some proj ∨ method.epsg_code = 1024 ∧ (proj_crs.pseudo_mercator (α := α) tokens).isSome = true) ∧
      p.conversion.method = model.OperationMethod.named_code method.wkt2_name (epsg_identifier (α := α) method.epsg_code).1
        (epsg_identifier (α := α) method.epsg_code).2 ∧
      List.Forall₂ (R2Value proj toks
        (if proj_crs.pseudo_mercator (α := α) tokens = some .Web then model.UnitOfMeasure.metre else unit)) method.params.toList
        p.conversion.parameters.toList ∧
      (proj ≠ "topocentric" → p.implicit_cs = true ∧
        ((proj_crs.pseudo_mercator (α := α) tokens = some .Web ∧ p.base = .Geographic model.GeographicCRS.epsg_4326) ∨
          ∃ g, p.base = .Geographic g ∧ g.datum = some (proj_crs.grid_datum d tokens))))

private theorem r2_projected (rec' : Unit → projfam.utm_projected.Cycle α) (tokens : Array (String × String))
    (hu : token (α := α) tokens "proj" ≠ "utm") :
    R2Ens (projected_from_proj_string.once rec' tokens) (R2FromProj tokens) := by
  delta projected_from_proj_string.once
  refine r2i_ite (fun h => absurd h hu) fun _ => ?_
  refine r2i_bind r2i_self ?_
  intro unit hunit
  r2_let unit hunit'
  subst hunit'
  refine r2i_any fun height => ?_
  r2_let height hheight
  r2_let kro hkro
  r2_let d0 hd0
  r2_jp (fun j => ∀ d, (named_ellipsoid_datum "bessel" none = .ok d ∨ datum_from_proj tokens = .ok d) → R2Ens (j () d) (R2FromProj tokens))
  · intro d hd
    r2_beta
    r2_let d hd1
    subst hd1
    r2_let datum hdatum
    r2_let pseudo hpseudo
    r2_let tm htm
    refine r2i_bind r2i_self ?_
    intro q hsp
    split
    rename_i proj toks
    r2_let proj hproj
    subst hproj
    r2_let toks htoks
    subst htoks
    r2_let lat0 hlat0
    r2_let latts hlatts
    r2_let scale hscale
    r2_jp
    · intro _
      generalize htab : (parammap.PROJECTION_METHODS (α := α) ++ parammap.OTHER_METHODS (α := α)) = table
      have hr : table = r2_methods α := by rw [← htab, r2_methods]
      clear htab
      r2_let methods hmethods
      have hm : ∀ m ∈ methods, m ∈ r2_methods α ∧ m.proj_name = some proj := by
        rw [hmethods]
        intro m hm
        have := Array.mem_filter.1 hm
        exact ⟨hr ▸ this.1, by simpa using this.2⟩
      clear hmethods
      r2_let covers hcovers
      r2_let aux haux
      r2_let pm hpm
      have hp : ∀ m, pm = some m → m ∈ r2_methods α ∧ m.epsg_code = 1024 ∧ pseudo.isSome = true := by
        rw [hpm]
        intro m hm
        cases pseudo with
        | none => cases hm
        | some x =>
          have hm : Array.find? _ _ = some m := hm
          exact ⟨hr ▸ Array.mem_of_find?_eq_some hm, by simpa using Array.find?_some hm, rfl⟩
      clear hpm
      r2_let forced hforced
      have hf : ∀ m, forced = some m → (m ∈ r2_methods α ∧ m.epsg_code = 1024 ∧ pseudo.isSome = true) ∨ m ∈ methods := by
        rw [hforced, haux]
        refine r2_or (r2_or (r2_or (fun m h => .inl (hp m h)) fun m h => .inr (Array.mem_of_find?_eq_some h)) ?_)
          fun m h => .inr (Array.mem_of_find?_eq_some h)
        intro m h
        obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
        exact .inr (Array.mem_of_find?_eq_some h)
      clear hforced
      r2_let only honly
      have ho : ∀ m, only = some m → m ∈ methods := by
        rw [honly]
        intro m h
        dsimp only at h
        split at h
        · rename_i hc
          cases h
          have h1 : 0 < methods.size := by omega
          have : Rs.idx methods 0 = methods[0] := by simp [Rs.idx, Array.getD, h1]
          rw [this]
          exact Array.getElem_mem h1
        · cases h
      clear honly
      generalize hsel : Option.or (Option.or forced only) _ = sel
      have hs : ∀ m, sel = some m → m ∈ r2_methods α ∧ (m.proj_name = some proj ∨ m.epsg_code = 1024 ∧ pseudo.isSome = true) := by
        rw [← hsel]
        refine r2_or (r2_or ?_ fun m h => ?_) fun m h => ?_
        · intro m h
          rcases hf m h with h | h
          · exact ⟨h.1, .inr h.2⟩
          · exact ⟨(hm m h).1, .inl (hm m h).2⟩
        · exact ⟨(hm m (ho m h)).1, .inl (hm m (ho m h)).2⟩
        · have h := Array.mem_of_find?_eq_some h
          exact ⟨(hm m h).1, .inl (hm m h).2⟩
      clear hsel hf ho hp hm
      cases sel with
      | none =>
        r2_match
        refine r2i_ite (fun hc => ?_) (fun _ => r2i_throw)
        refine r2i_bind r2i_self ?_
        intro o ho
        rw [hdatum] at hsp
        cases o with
        | none => exact fun r e => ⟨proj, toks, d, unit, hunit, hd, hsp, .inl ⟨hc.1, hc.2, .inr ⟨ho, e⟩⟩⟩
        | some v =>
          intro r e
          cases e
          exact ⟨proj, toks, d, unit, hunit, hd, hsp, .inl ⟨hc.1, hc.2, .inl ho⟩⟩
      | some method =>
        obtain ⟨hmem, hname⟩ := hs method rfl
        clear hs
        r2_match
        r2_let web hweb
        r2_let punit hpunit
        have hpunit : punit = if proj_crs.pseudo_mercator (α := α) tokens = some .Web then model.UnitOfMeasure.metre else unit := by
          rw [hpunit, hweb, hpseudo]
          by_cases hw : proj_crs.pseudo_mercator (α := α) tokens = some .Web <;> simp [hw]
        r2_let ps0 hps0
        refine r2i_bind (r2i_array _ _ (fun d s => List.Forall₂ (R2Value proj toks punit) d s.toList) _ (by rw [hps0]; exact .nil) ?_) ?_
        · intro param _ done s hs
          r2_beta
          r2_let ps hps
          r2_let key hkey
          r2_let dflt hdflt
          r2_jp (fun j => ∀ x, ((∃ text, param_token (α := α) toks (param.proj_name.getD "") = some text ∧
                (if param.unit = .Angular then angular_value text else (Rs.parseF text : Except Unit α).toOption) = some x) ∨
              (param_token (α := α) toks (param.proj_name.getD "") = none ∧ x = parameter_default proj param toks)) →
            R2Ens (j () x) fun r => ∃ t : Array (model.Parameter α), r = .yield t ∧ List.Forall₂ (R2Value proj toks punit) (done ++ [param]) t.toList)
          · intro x hx
            r2_beta
            dsimp only
            refine r2i_pure ⟨_, rfl, ?_⟩
            rw [Array.toList_push, hps]
            exact List.rel_append hs (.cons ⟨x, hx, rfl⟩ .nil)
          · intro j hj
            split
            · rename_i text ht
              r2_let read hread
              refine r2i_bind r2i_self ?_
              intro x hx
              refine hj _ (.inl ⟨text, hkey ▸ ht, ?_⟩)
              rw [← hread]
              exact r2_okOr hx
            · rename_i ht
              exact hj _ (.inr ⟨hkey ▸ ht, rfl⟩)
        · intro ps hps
          r2_beta
          r2_let ps1 hps1
          rw [← hps1] at hps
          split
          rename_i ms mc hid
          r2_let conv hconv
          r2_let conv1 hconv1
          r2_jp (fun j => ∀ c : model.Conversion α, c.method = conv.method → c.parameters = conv.parameters → R2Ens (j () c) (R2FromProj tokens))
          · intro c hc1 hc2
            r2_beta
            refine r2i_any fun t16 => ?_
            refine r2i_any fun t17 => ?_
            r2_let base hbase
            r2_let name hname1
            have fin : ∀ p : model.ProjectedCRS α, p.conversion = c → (proj ≠ "topocentric" → p.implicit_cs = true ∧
                ((proj_crs.pseudo_mercator (α := α) tokens = some .Web ∧ p.base = .Geographic model.GeographicCRS.epsg_4326) ∨
                  ∃ g, p.base = .Geographic g ∧ g.datum = some (proj_crs.grid_datum d tokens))) → R2FromProj tokens (.Projected p) := by
              intro p h1 h2
              refine ⟨proj, toks, d, unit, hunit, hd, hdatum ▸ hsp, .inr ⟨method, p, rfl, hmem, hpseudo ▸ hname, ?_, ?_, h2⟩⟩
              · rw [h1, hc1, hconv, hid]; rfl
              · rw [h1, hc2, hconv, ← hpunit]; exact hps
            refine r2i_ite (fun ht => ?_) (fun ht => ?_)
            · refine r2i_bind r2i_self ?_
              intro p hp
              refine r2i_pure (fin p ?_ fun h => absurd ht h)
              unfold topocentric_crs at hp
              dsimp only at hp
              generalize model.CartesianCS.create_allowing_mixed_units (α := α) _ = q at hp
              cases q with
              | error _ => cases hp
              | ok q => cases hp; rfl
            · skip
              r2_jp
              · intro _ cs
                r2_let cs hcs
                refine r2i_ite (fun hw => ?_) (fun hw => ?_)
                · refine r2i_pure (fin _ rfl fun _ => ⟨rfl, .inl ⟨?_, rfl⟩⟩)
                  rw [hweb, hpseudo] at hw
                  simpa using hw
                · refine r2i_pure (fin _ rfl fun _ => ⟨rfl, .inr ⟨base, rfl, ?_⟩⟩)
                  rw [hbase, hdatum]
              · intro j hj
                split
                · exact r2i_any fun _ => hj _ _
                · exact r2i_any fun _ => hj _ _
          · intro j hj
            refine r2i_ite (fun _ => ?_) (fun _ => ?_)
            · exact hj _ (by rw [hconv1]) (by rw [hconv1])
            · exact hj _ (by rw [hconv1]) (by rw [hconv1])
    · intro j hj
      refine r2i_ite (fun _ => r2i_throw_bind) (fun _ => hj _)
  · intro j hj
    refine r2i_ite (fun _ => ?_) (fun _ => ?_)
    · refine r2i_bind r2i_self ?_
      intro d hd
      exact hj _ (.inl hd)
    · refine r2i_bind r2i_self ?_
      intro d hd
      exact hj _ (.inr hd)

/-- Every CRS read from a string without `+proj=utm`: a method of the tables under this PROJ name (or the pseudo-Mercator one), its
parameters all there, in the order of the table, each with the number written or its default; the base is WGS 84 for the web Mercator,
else has the datum of the string. Else, with `+type=crs` and a name of the PROJ list, what the PROJ-based readers give. -/
theorem r2_projected_from_proj_string (tokens : Array (String × String)) (hu : token (α := α) tokens "proj" ≠ "utm") (crs : model.Crs α)
    (h : projected_from_proj_string tokens = .ok crs) : R2FromProj tokens crs :=
  r2_projected _ tokens hu crs h

end ProjModel.R2Projected
