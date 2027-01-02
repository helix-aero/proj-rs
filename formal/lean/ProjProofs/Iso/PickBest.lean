import ProjProofs.LemmasC
import ProjProofs.Iso.ChoiceSelect
import ProjModel.Gen.iso19111.select.s16

/-! # `iso19111::select`: what comes with the pipeline picked for two CRS names -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.select

open LotC

private abbrev Op := Gen.iso19111.model.CoordinateOperation ℝ
private abbrev Ranked := Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ

/-- Every answer `x` can give satisfies `P`. -/
private def Post {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ b, x = .ok b → P b

private theorem post_bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {f : β → Except ε γ}
    (h : ∀ a, x = .ok a → Post P (f a)) : Post P (x >>= f) := fun b e => by
  obtain ⟨a, ha, e⟩ := bind_eq_ok e
  exact h a ha b e

private theorem post_pure {ε β : Type} {P : β → Prop} {a : β} (h : P a) : Post P (pure a : Except ε β) := fun b e => by
  cases e; exact h

private theorem post_ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β}
    (hx : c → Post P x) (hy : ¬c → Post P y) : Post P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- `sort` only hands back candidates of its input (or the default one for an index out of range). -/
private theorem mem_sort (cs : Array Ranked) (p : Ranked) (h : p ∈ sort cs) : p = default ∨ p ∈ cs := by
  have e : ∀ (o : Array ℤ) (i : Array Ranked),
      (forIn o i (fun k r => ForInStep.yield (r.push (Rs.idx cs k))) : Id _) = i ++ o.map (Rs.idx cs) := by
    intro o i
    change forIn o i (fun k r => (pure (ForInStep.yield (r.push (Rs.idx cs k))) : Id _)) = _
    rw [Array.forIn_pure_yield_eq_foldl, Array.foldl_push_eq_append]
    try rfl
    all_goals simp
  unfold sort at h
  simp only [id_run, id_pure, id_bind, e, Array.empty_append] at h
  obtain ⟨k, _, rfl⟩ := Array.mem_map.mp h
  change cs.getD k.toNat default = default ∨ cs.getD k.toNat default ∈ cs
  rw [Array.getD_eq_getD_getElem?]
  cases x : cs[k.toNat]? with
  | none => exact Or.inl rfl
  | some y => exact Or.inr (Array.mem_of_getElem? x)

/-- The candidates the selection ranks are kept by the filter and carry their own characteristics. -/
private theorem mem_block {ε : Type} {x : Except ε (Array Op)} {q : Op → Bool} {f : Op → Characteristics ℝ}
    {arr : Array Ranked}
    (h : (x >>= fun ops => (forIn (ops.filter q) (#[] : Array Ranked)
        (fun o r => (pure (ForInStep.yield (r.push (o, f o))) : Except ε _))) >>= fun r => pure (sort r)) = .ok arr) :
    ∀ p ∈ arr, p = default ∨ (q p.1 = true ∧ p.2 = f p.1) := by
  obtain ⟨ops, _, h⟩ := bind_eq_ok h
  simp only [Array.forIn_pure_yield_eq_foldl, pure_bind, Array.foldl_push_eq_append, Array.empty_append] at h
  cases h
  intro p hp
  rcases mem_sort _ _ hp with d | m
  · exact Or.inl d
  · obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp m
    exact Or.inr ⟨(Array.mem_filter.mp ho).2, rfl⟩

private theorem mem_find {ε : Type} {l : Array Ranked} {q : Ranked → Bool} {e : ε} {x : Ranked}
    (h : Rs.okOr (l.find? q) e = .ok x) : x ∈ l := by
  cases f : l.find? q with
  | none => rw [f] at h; cases h
  | some y => rw [f] at h; cases h; exact Array.mem_of_find?_eq_some f

private theorem mem_first {ε : Type} {l : Array Ranked} {e : ε} {x : Ranked}
    (h : Rs.okOr (Rs.getO l 0) e = .ok x) : x ∈ l := by
  cases f : Rs.getO l 0 with
  | none => rw [f] at h; cases h
  | some y =>
    rw [f] at h; cases h
    unfold Rs.getO at f
    exact Array.mem_of_getElem? f

private theorem mem_rerun {a b : Array Ranked} {q : Ranked → Bool} {x : Ranked} (h : x ∈ a.filter q ++ b) :
    x ∈ a ∨ x ∈ b :=
  (Array.mem_append.mp h).imp (fun m => (Array.mem_filter.mp m).1) id

/-- `(op, c)` is a candidate of the pair `s`, `t`: the filter keeps `op`, and `c` is what `characteristics` says of it
for this pair. -/
def Candidate (filter : CandidateFilter ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ) (s t : Gen.iso19111.model.Crs ℝ)
    (op : Gen.iso19111.model.CoordinateOperation ℝ) (c : Characteristics ℝ) : Prop :=
  filter.keeps op = true ∧
    ∃ availability extents, c = characteristics op db s t availability Gen.iso19111.factory.AlternativeGridNames.Proj extents

/-- What the answer `b` says about the operation `op`, ranked with the characteristics `c`. -/
def Honest (only : OnlyBest) (b : BestOperation ℝ) (op : Gen.iso19111.model.CoordinateOperation ℝ) (c : Characteristics ℝ)
    (db : Gen.iso19111.factory.DatabaseContext ℝ) : Prop :=
  match b with
  | .Pipeline definition _ name accuracy ballpark =>
    (∃ grids, proj_grids (α := ℝ) op db = .ok grids ∧ grids.all (fun g => Gen.gridpath.known_available (α := ℝ) g) = true) ∧
      c.exportable = true ∧ export_operation op db = .ok definition ∧ name = c.name ∧ ballpark = c.approx ∧
      accuracy = (if c.accuracy ≥ (0.0 : ℝ) then some c.accuracy else none) ∧ (only ≠ .On → c.grids_available = true)
  | .MissingGrid message =>
    ∃ grids, proj_grids (α := ℝ) op db = .ok grids ∧ grids.all (fun g => Gen.gridpath.known_available (α := ℝ) g) = false ∧
      message = missing_grid_message (α := ℝ) c.name grids
  | .Refused message =>
    only = .On ∧ ∃ grids, proj_grids (α := ℝ) op db = .ok grids ∧
      grids.all (fun g => Gen.gridpath.known_available (α := ℝ) g) = false ∧ message = missing_grid_message (α := ℝ) c.name grids

/-- The database and the two CRS the names give, then a candidate of that pair that the answer is honest about. The
second alternative of the last clause is the default candidate, which the model reads out of range: it has no pipeline. -/
def Chose (source target : String) (only : OnlyBest) (filter : CandidateFilter ℝ) (chosen : Chosen ℝ) : Prop :=
  ∃ db s t, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
    Gen.iso19111.json.create_from_user_input (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) source) db = .ok s ∧
    Gen.iso19111.json.create_from_user_input (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) target) db = .ok t ∧
    ∃ op c, Honest only chosen.best op c db ∧ (c.exportable = true → Candidate filter db s t op c)

attribute [local irreducible] Gen.iso19111.json.create_from_user_input Gen.iso19111.factory.DatabaseContext.create
  Gen.iso19111.factory.add_type_crs_if_needed proj_grids export_operation missing_grid_message

set_option maxHeartbeats 2000000 in
/-- A pipeline from `best_operation_filtered` comes with all its grids at hand and with the name, accuracy (never a
negative one) and ballpark mark of one candidate of the named pair, which the filter keeps. A missing-grid or refusal
message lists the grids of an operation lacking one, which is a candidate of the pair when its characteristics are
exportable. A refusal happens only under `only_best`. -/
theorem best_operation_filtered_spec (source target : String) (only : OnlyBest) (filter : CandidateFilter ℝ) (authority : String)
    (chosen : Chosen ℝ) (h : best_operation_filtered source target only filter authority = .ok chosen) :
    Chose source target only filter chosen := by
  have avail : ∀ (l : Array Ranked) (msg : Gen.iso19111.model.FactoryError) x,
      Rs.okOr (l.find? (fun y => y.2.grids_available)) msg = .ok x → x.2.grids_available = true := by
    intro l msg x e
    cases f : l.find? (fun y => y.2.grids_available) with
    | none => rw [f] at e; cases e
    | some y =>
      rw [f] at e
      cases e
      exact (Array.find?_eq_some_iff_append.mp f).1
  refine (?_ : Post (Chose source target only filter) _) chosen h
  unfold best_operation_filtered
  refine post_bind (fun db hdb => ?_)
  try dsimp only
  refine post_bind (fun s hs => ?_)
  try dsimp only
  refine post_bind (fun t ht => ?_)
  unfold Chose
  cases only
  all_goals
    repeat' (first
      | (refine post_pure ?_)
      | (refine post_bind (fun _ _ => ?_))
      | (refine post_ite (fun _ => ?_) (fun _ => ?_))
      | (dsimp only)
      | split)
  all_goals (try (have bad := ‹(throw _ : Except Gen.iso19111.model.FactoryError _) = Except.ok _›; cases bad; done))
  all_goals
    refine ⟨db, s, t, hdb, hs, ht, ?_⟩
    have hp := ‹proj_grids _ _ = Except.ok _›
    have hq := ‹Rs.okOr _ _ = Except.ok _›
    dsimp only at hq
    refine ⟨Prod.fst (‹Ranked›), Prod.snd (‹Ranked›), ?honest, ?member⟩
    case member =>
      intro exportable
      first
        | have mem := mem_find hq
        | have mem := mem_first hq
      have own : ∀ x : Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ, x.2.exportable = true →
          (x = default ∨ Candidate filter db s t x.1 x.2) → Candidate filter db s t x.1 x.2 := by
        rintro x e (d | m)
        · rw [d] at e; cases e
        · exact m
      refine own _ exportable ?_
      try rcases mem_rerun mem with mem | mem
      all_goals
        refine (mem_block (ε := Gen.iso19111.model.FactoryError) (q := fun o => filter.keeps o)
          (by assumption) _ mem).imp id (fun k => ⟨k.1, _, _, k.2⟩)
    case honest =>
      first
        | (refine ⟨_, hp, Bool.eq_false_iff.mpr ‹¬(Array.all _ _) = true›, rfl⟩)
        | (rename_i refused; exact ⟨refused.1, _, hp, Bool.eq_false_iff.mpr ‹¬(Array.all _ _) = true›, rfl⟩)
        | (have he := not_not.mp ‹¬¬Characteristics.exportable _ = true›
           have hx := ‹export_operation _ _ = Except.ok _›
           refine ⟨⟨_, hp, not_not.mp ‹¬¬(Array.all _ _) = true›⟩, he, hx, rfl, rfl, ?_, fun ne => ?_⟩
           · first
               | exact (if_pos (of_decide_eq_true (by assumption))).symm
               | exact (if_neg (fun c => absurd (decide_eq_true c) (by assumption))).symm
           · first
               | exact absurd rfl ne
               | exact avail _ _ _ hq)

/-- The returned definition is the export of an operation whose grids are at hand and which is within the accuracy and
ballpark limits of the filter (`get_accuracy` and `has_ballpark_transformation` are opaque in the model). -/
theorem best_pipeline_filtered_within (source target : String) (only : OnlyBest) (filter : CandidateFilter ℝ)
    (definition : String) (lf : Bool) (name : String) (accuracy : Option ℝ) (ballpark : Bool)
    (h : best_pipeline_filtered source target only filter = .ok (.Pipeline definition lf name accuracy ballpark)) :
    ∃ db op, export_operation op db = .ok definition ∧
      (∃ grids, proj_grids (α := ℝ) op db = .ok grids ∧ grids.all (fun g => Gen.gridpath.known_available (α := ℝ) g) = true) ∧
      (∀ limit, filter.accuracy = some limit → limit ≠ 0 →
        0 ≤ Gen.iso19111.compound.get_accuracy op ∧ Gen.iso19111.compound.get_accuracy op ≤ limit) ∧
      (filter.ballpark = .Forbidden → op.has_ballpark_transformation = false) := by
  unfold best_pipeline_filtered best_pipeline_filtered_with_authority at h
  cases e : best_operation_filtered source target only filter "" with
  | error x => rw [e] at h; cases h
  | ok chosen =>
    rw [e] at h
    have hb : chosen.best = .Pipeline definition lf name accuracy ballpark := by
      simpa [Except.map] using h
    obtain ⟨db, s, t, _, _, _, op, c, honest, cand⟩ := best_operation_filtered_spec _ _ _ _ _ _ e
    rw [hb] at honest
    obtain ⟨grids, exportable, text, _⟩ := honest
    have k := keeps_spec filter op (cand exportable).1
    exact ⟨db, op, text, grids, k.1, k.2⟩

/-- `best_pipeline` hands out only the export of a candidate of the named pair whose grids are all at hand; otherwise it
is an error, never a pipeline with a grid missing. -/
theorem best_pipeline_spec (source target definition : String) (lf : Bool)
    (h : best_pipeline (α := ℝ) source target = .ok (definition, lf)) :
    ∃ db s t op c, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
      Gen.iso19111.json.create_from_user_input (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) source) db = .ok s ∧
      Gen.iso19111.json.create_from_user_input (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) target) db = .ok t ∧
      Candidate (CandidateFilter.NONE (α := ℝ)) db s t op c ∧ export_operation op db = .ok definition ∧
      c.grids_available = true ∧
      ∃ grids, proj_grids (α := ℝ) op db = .ok grids ∧ grids.all (fun g => Gen.gridpath.known_available (α := ℝ) g) = true := by
  unfold best_pipeline at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold best_pipeline_with best_pipeline_with_authority at hb
  cases e : best_operation_filtered (α := ℝ) source target .Off (CandidateFilter.NONE (α := ℝ)) "" with
  | error x => rw [e] at hb; cases hb
  | ok chosen =>
    rw [e] at hb
    have eb : chosen.best = b := by simpa [Except.map] using hb
    obtain ⟨db, s, t, hdb, hs, ht, op, c, honest, cand⟩ := best_operation_filtered_spec _ _ _ _ _ _ e
    rw [eb] at honest
    cases b with
    | MissingGrid m => cases h
    | Refused m => cases h
    | Pipeline d l n a bp =>
      cases h
      obtain ⟨grids, exportable, text, _, _, _, avail⟩ := honest
      exact ⟨db, s, t, op, c, hdb, hs, ht, cand exportable, text, avail (by decide), grids⟩

end ProjModel.Gen.iso19111.select
