import ProjProofs.Core.EngineFrame

/-! # `+units`, `+vunits`, and what `Frame::from_params` keeps of the offsets, the scale and the units -/

set_option linter.all false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace ProjModel.Gen.engine.ParamG5

open LotC ellipsoid

/-- The metres in one unit, as `+units=NAME` reads them. -/
noncomputable def unitTable : List (String × ℝ) :=
  [("km", 1000), ("m", 1), ("dm", 1 / 10), ("cm", 1 / 100), ("mm", 1 / 1000), ("kmi", 1852),
    ("in", 254 / 10000), ("ft", 3048 / 10000), ("yd", 9144 / 10000), ("mi", 1609344 / 1000),
    ("fath", 18288 / 10000), ("ch", 201168 / 10000), ("link", 201168 / 1000000), ("us-in", 100 / 3937),
    ("us-ft", 1200 / 3937), ("us-yd", 3600 / 3937), ("us-ch", 79200 / 3937), ("us-mi", 6336000 / 3937),
    ("ind-yd", 91439523 / 100000000), ("ind-ft", 30479841 / 100000000), ("ind-ch", 2011669506 / 100000000)]

private theorem find_key (name : String) (l : List (String × ℝ)) (nd : (l.map Prod.fst).Nodup) (v : ℝ)
    (h : (name, v) ∈ l) : l.find? (fun x => decide (x.1 = name)) = some (name, v) := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with e | e
    · subst e; simp
    · have : x.1 ≠ name := fun c => nd.1 (List.mem_map.mpr ⟨(name, v), e, c.symm⟩)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih nd.2 e

/-- With the units key written, the factor is the table's value of the name, `+to_meter` is not read, and a
name outside the table is refused. -/
theorem linear_unit_named (p : Params) (uk mk name : String) (h : Params.text (α := ℝ) p uk = some name) :
    (∀ v, linear_unit (α := ℝ) p uk mk = .ok v ↔ (name, v) ∈ unitTable) ∧
      ((∃ v, linear_unit (α := ℝ) p uk mk = .ok v) ↔ name ∈ unitTable.map Prod.fst) := by
  have nd : (unitTable.map Prod.fst).Nodup := by
    simp only [unitTable, List.map_cons, List.map_nil]; decide
  have pos : ∀ x ∈ unitTable, 0 < x.2 := by
    simp only [unitTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    norm_num
  have eq : linear_unit (α := ℝ) p uk mk =
      match unitTable.find? (fun x => decide (x.1 = name)) with
      | some x => .ok x.2
      | none => .error (CreateError.illegal (α := ℝ) ("Invalid value for " ++ uk)) := by
    have tab : (#[("km", (1000.0 : ℝ)), ("m", 1.0), ("dm", 0.1), ("cm", 0.01), ("mm", 0.001), ("kmi", 1852.0),
        ("in", 0.0254), ("ft", 0.3048), ("yd", 0.9144), ("mi", 1609.344), ("fath", 1.8288), ("ch", 20.1168),
        ("link", 0.201168), ("us-in", (100.0 : ℝ) / 3937.0), ("us-ft", (1200.0 : ℝ) / 3937.0),
        ("us-yd", (3600.0 : ℝ) / 3937.0), ("us-ch", (79200.0 : ℝ) / 3937.0), ("us-mi", (6336000.0 : ℝ) / 3937.0),
        ("ind-yd", 0.91439523), ("ind-ft", 0.30479841), ("ind-ch", 20.11669506)] : Array (String × ℝ))
        = unitTable.toArray := by
      simp only [unitTable]
      norm_num
    unfold linear_unit
    simp only [h, tab, List.find?_toArray]
    cases hf : unitTable.find? (fun x => decide (x.1 = name)) with
    | none => simp [Rs.okOr, bind, Except.bind]
    | some x =>
      have hx := pos x (List.mem_of_find?_eq_some hf)
      simp [Rs.okOr, bind, Except.bind, pure, Except.pure, hx, show (0.0 : ℝ) = 0 by norm_num]
  have some_iff : ∀ v, linear_unit (α := ℝ) p uk mk = .ok v ↔ (name, v) ∈ unitTable := by
    intro v
    rw [eq]
    constructor
    · intro hv
      cases hf : unitTable.find? (fun x => decide (x.1 = name)) with
      | none => rw [hf] at hv; cases hv
      | some x =>
        rw [hf] at hv
        cases hv
        have h1 := List.mem_of_find?_eq_some hf
        have h2 : x.1 = name := by simpa using List.find?_some hf
        rw [← h2]; exact h1
    · intro hm
      rw [find_key name _ nd v hm]
  refine ⟨some_iff, ?_⟩
  constructor
  · rintro ⟨v, hv⟩
    exact List.mem_map.mpr ⟨_, (some_iff v).mp hv, rfl⟩
  · intro hm
    obtain ⟨⟨n, v⟩, hmm, e⟩ := List.mem_map.mp hm
    simp only at e
    subst e
    exact ⟨v, (some_iff v).mpr hmm⟩

/-- Only `+to_meter` written: it is read as a ratio, and accepted exactly when the ratio is positive. -/
theorem linear_unit_ratio (p : Params) (uk mk raw : String) (h : Params.text (α := ℝ) p uk = none)
    (h' : Params.text (α := ℝ) p mk = some raw) (v : ℝ) :
    linear_unit (α := ℝ) p uk mk = .ok v ↔ meter_ratio (α := ℝ) raw mk = .ok v ∧ 0 < v := by
  unfold linear_unit
  simp only [h, h']
  cases hr : meter_ratio (α := ℝ) raw mk with
  | error e => simp [bind, Except.bind]
  | ok x =>
    by_cases hx : 0 < x
    · simp only [bind, Except.bind, pure, Except.pure, show (0.0 : ℝ) = 0 by norm_num]
      simp only [gt_iff_lt, hx, not_true_eq_false, if_false, Except.ok.injEq]
      exact ⟨fun e => ⟨e, e ▸ hx⟩, fun e => e.1⟩
    · simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        show (0.0 : ℝ) = 0 by norm_num]
      simp only [gt_iff_lt, hx, not_false_eq_true, if_true, reduceCtorEq, Except.ok.injEq, false_iff]
      rintro ⟨e, hv⟩
      exact hx (e ▸ hv)

end ProjModel.Gen.engine.ParamG5
