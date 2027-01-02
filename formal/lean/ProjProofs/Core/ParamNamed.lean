import ProjProofs.Core.EngineRadii

/-! # `+ellps=NAME`: the whole table of named ellipsoids -/

set_option linter.all false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace ProjModel.Gen.engine.ParamG5

open LotC ellipsoid

/-- The shape number of a row is usable: an inverse flattening above 1, or a semi-minor axis in `(0, a]`. -/
def RowOk (r : String × String × ℝ × ℝ × Bool) : Prop :=
  0 < r.2.2.1 ∧ (if r.2.2.2.2 = true then 1 < r.2.2.2.1 else 0 < r.2.2.2.1 ∧ r.2.2.2.1 ≤ r.2.2.1)

/-- Every row of the table is usable. -/
theorem rows_ok : ∀ r ∈ (PJ_ELLPS (α := ℝ)).toList, RowOk r := by
  unfold PJ_ELLPS
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, RowOk,
    if_true, Bool.false_eq_true, if_false]
  norm_num

private theorem names_nodup : ((PJ_ELLPS (α := ℝ)).toList.map Prod.fst).Nodup := by
  unfold PJ_ELLPS
  simp only [List.map_cons, List.map_nil]
  decide

private theorem find_row (r : String × String × ℝ × ℝ × Bool) (h : r ∈ (PJ_ELLPS (α := ℝ)).toList) :
    (PJ_ELLPS (α := ℝ)).find? (fun x => decide (x.1 = r.1)) = some r := by
  rw [← Array.find?_toList]
  have gen : ∀ l : List (String × String × ℝ × ℝ × Bool), (l.map Prod.fst).Nodup → r ∈ l →
      l.find? (fun x => decide (x.1 = r.1)) = some r := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x t ih =>
      intro nd hm
      rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.mp hm with e | e
      · subst e; simp
      · have : x.1 ≠ r.1 := fun c => nd.1 (c ▸ List.mem_map_of_mem e)
        rw [List.find?_cons_of_neg (by simpa using this)]
        exact ih nd.2 e
  exact gen _ names_nodup h

/-- A listed name is never refused: the ellipsoid has the row's semi-major axis, and its semi-minor axis is
`a (1 - 1/rf)` for a row given by inverse flattening, and the listed `b` for a row given by `b`. -/
theorem named_row (name long : String) (a s : ℝ) (rf : Bool)
    (h : (name, long, a, s, rf) ∈ (PJ_ELLPS (α := ℝ)).toList) :
    ∃ o, named_ellipsoid (α := ℝ) name = .ok o ∧ o.Valid ∧ o.a = a ∧
      Ellipsoid.b o = if rf = true then a * (1 - 1 / s) else s := by
  have ok := rows_ok _ h
  simp only [RowOk] at ok
  obtain ⟨ha, hs⟩ := ok
  have hf := find_row _ h
  simp only at hf
  have build : ∀ es q : ℝ, 0 ≤ q → q ≤ 1 → 0 < q → 1 - es = q ^ 2 →
      ∃ o, Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es a es) = .ok o ∧ o.Valid ∧ o.a = a ∧
        Ellipsoid.b o = a * q := by
    intro es q q0 q1 qp hq
    have h0 : 0 ≤ es := by nlinarith
    have h1 : es < 1 := by nlinarith [sq_pos_of_pos qp]
    obtain ⟨o, ho⟩ := (Ellipsoid.try_from_a_es_spec a es).2.mpr ⟨ha, h0, h1⟩
    obtain ⟨v, hoa, hoes⟩ := (Ellipsoid.try_from_a_es_spec a es).1 _ ho
    refine ⟨o, by rw [ho]; rfl, v, hoa, ?_⟩
    have : (1 - o.f) ^ 2 = q ^ 2 := by rw [← hq, ← hoes, v.es_f]; ring
    have hof : 1 - o.f = q := (sq_eq_sq₀ (by linarith [v.f1]) q0).mp this
    rw [← hof]
    simp [Ellipsoid.b, hoa, show (1.0 : ℝ) = 1 by norm_num]
  unfold named_ellipsoid
  simp only [hf]
  cases rf with
  | true =>
    simp only [if_true] at hs ⊢
    have s0 : 0 < s := by linarith
    have hx : 0 < 1 / s := by positivity
    have hx1 : 1 / s < 1 := by rw [div_lt_one (by linarith)]; exact hs
    simp only [show (1.0 : ℝ) = 1 by norm_num, show (2.0 : ℝ) = 2 by norm_num]
    exact build _ (1 - 1 / s) (by linarith) (by linarith) (by linarith) (by ring)
  | false =>
    simp only [Bool.false_eq_true, if_false] at hs ⊢
    obtain ⟨s0, sle⟩ := hs
    by_cases c : a = s
    · simp only [num_eq, if_pos c, show (0.0 : ℝ) = 0 by norm_num]
      obtain ⟨o, h1, h2, h3, h4⟩ := build 0 1 zero_le_one le_rfl one_pos (by ring)
      exact ⟨o, h1, h2, h3, by rw [h4, mul_one, c]⟩
    · simp only [num_eq, if_neg c, show (2.0 : ℝ) = 2 by norm_num]
      have hq : 1 - (a - s) / a = s / a := by field_simp; ring
      have q1 : s / a ≤ 1 := by rw [div_le_one ha]; exact sle
      have qp : 0 < s / a := by positivity
      obtain ⟨o, h1, h2, h3, h4⟩ := build ((a - s) / a * (2 - (a - s) / a)) (s / a) qp.le q1 qp
        (by rw [← hq]; ring)
      exact ⟨o, h1, h2, h3, by rw [h4]; field_simp⟩

/-- A name that is not in the table is refused, so the table is exactly what `+ellps` accepts. -/
theorem named_iff (name : String) :
    (∃ o, named_ellipsoid (α := ℝ) name = .ok o) ↔ name ∈ (PJ_ELLPS (α := ℝ)).toList.map Prod.fst := by
  constructor
  · rintro ⟨o, h⟩
    cases hf : (PJ_ELLPS (α := ℝ)).find? (fun x => decide (x.1 = name)) with
    | none =>
      unfold named_ellipsoid at h
      rw [show (PJ_ELLPS (α := ℝ)).find? (fun (id', _, _, _, _) => decide (id' = name)) = none from hf] at h
      cases h
    | some r =>
      have hm : r ∈ (PJ_ELLPS (α := ℝ)).toList := by
        rw [← Array.find?_toList] at hf
        exact List.mem_of_find?_eq_some hf
      have hp := Array.find?_some hf
      exact List.mem_map.mpr ⟨r, hm, by simpa using hp⟩
  · intro h
    obtain ⟨⟨n, long, a, s, rf⟩, hm, e⟩ := List.mem_map.mp h
    simp only at e
    subst e
    obtain ⟨o, ho, -⟩ := named_row n long a s rf hm
    exact ⟨o, ho⟩

end ProjModel.Gen.engine.ParamG5
