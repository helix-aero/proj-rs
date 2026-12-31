import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.bound_import.s02

/-! # A vertical CRS written in a PROJ string keeps the size of its unit -/

namespace ProjModel.X5Vertical

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

/-- The name `id` is in the table of the PROJ strings that are read, with the size `size` within `1e-12`, relative. -/
def X5Named (id : String) (size : ℝ) : Prop :=
  ∃ row, (Gen.iso19111.bound_import.LINEAR_UNITS (α := ℝ)).find? (fun (row : (String × ℝ × String × Int)) => decide (row.1 = id)) =
    some row ∧ |row.2.1 - size| ≤ 1e-12 * size

/-- The two tables of linear units agree: each name that is written is a name that is read, for the same size. -/
theorem x5_unit_names_agree : ∀ r ∈ (Gen.projections.conversions.named_units (α := ℝ)).toList, r.linear = true →
    r.id' ≠ "" ∧ 0 < r.factor ∧ X5Named r.id' r.factor := by
  simp only [Gen.projections.conversions.named_units, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    Bool.false_eq_true, forall_true_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by norm_num, _, by simp [Gen.iso19111.bound_import.LINEAR_UNITS]; rfl, by norm_num [abs_le]⟩

/-- A key and its value as a word of a PROJ string. -/
def X5Word (p : String × String) : String := if p.2 = "" then "+" ++ p.1 else "+" ++ p.1 ++ "=" ++ p.2

private theorem x5_linear (row : String × ℝ × String × Int) :
    (Gen.iso19111.bound_import.linear_unit (α := ℝ) row).factor = row.2.1 ∧
      (Gen.iso19111.bound_import.linear_unit (α := ℝ) row).kind = .Linear := by
  obtain ⟨a, b, c, d⟩ := row
  unfold Gen.iso19111.bound_import.linear_unit
  by_cases h : d = 0 <;> simp [h, Id.run, UnitOfMeasure.new, pure]

/-- The PROJ string of a vertical CRS without geoid reads back as a vertical CRS whose unit has the same size. -/
theorem x5_vertical_string_reads_back (crs : VerticalCRS ℝ) (x : ProjExtras ℝ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000)
    (hx : x.geoid_grid = none) (hk : crs.coordinate_system.axis.unit.kind = .Linear)
    (hu : 0 < crs.coordinate_system.axis.unit.factor)
    (hn : proj_unit_name crs.coordinate_system.axis.unit = none →
      ∃ y, (Rs.parseF (Gen.iso19111.pipeline.g15 (α := ℝ) crs.coordinate_system.axis.unit.factor) : Except Unit ℝ) = .ok y ∧
        |y - crs.coordinate_system.axis.unit.factor| ≤ ε * crs.coordinate_system.axis.unit.factor) :
    ∃ words out, vertical_proj crs x = Rs.join (words.map X5Word) " " ∧
      Gen.iso19111.bound_import.vertical_from_units words = .ok (some (.Vertical out)) ∧
      out.coordinate_system.axis.direction = "up" ∧ out.coordinate_system.axis.unit.kind = .Linear ∧
      |out.coordinate_system.axis.unit.factor - crs.coordinate_system.axis.unit.factor| ≤
        (2 * ε + 2e-10) * crs.coordinate_system.axis.unit.factor := by
  set u := crs.coordinate_system.axis.unit with hu'
  have text : ∀ k v : String, v ≠ "" → "+" ++ k ++ "=" ++ v = (match proj_unit_name u with
      | some name => "+vunits=" ++ name | none => "+vto_meter=" ++ Gen.iso19111.pipeline.g15 (α := ℝ) u.factor) →
      vertical_proj crs x = Rs.join ((#[(k, v), ("no_defs", ""), ("type", "crs")] : Array (String × String)).map X5Word) " " := by
    intro k v hv ht
    have : X5Word (k, v) = (match proj_unit_name u with
      | some name => "+vunits=" ++ name | none => "+vto_meter=" ++ Gen.iso19111.pipeline.g15 (α := ℝ) u.factor) := by
      rw [← ht]; simp [X5Word, hv]
    unfold vertical_proj
    simp only [hx, Id.run, pure_bind]
    have m : (#[(k, v), ("no_defs", ""), ("type", "crs")] : Array (String × String)).map X5Word =
        #[X5Word (k, v), "+no_defs", "+type=crs"] := by simp [X5Word]
    rw [m, this]
    rfl
  have fin : ∀ words w, Gen.iso19111.bound_import.build_unit (α := ℝ) words "vunits" "vto_meter" = .ok w →
      token (α := ℝ) words "proj" = "" → Gen.iso19111.bound_import.has_vertical_unit (α := ℝ) words = true →
      ∃ out, Gen.iso19111.bound_import.vertical_from_units words = .ok (some (.Vertical out)) ∧
        out.coordinate_system.axis.direction = "up" ∧ out.coordinate_system.axis.unit = w := by
    intro words w hw hp hv
    refine ⟨Gen.iso19111.bound_import.unknown_vertical "unknown" w, ?_, rfl, rfl⟩
    unfold Gen.iso19111.bound_import.vertical_from_units
    simp [hw, hp, hv, bind, Except.bind, pure, Except.pure]
  rcases hname : proj_unit_name u with _ | id
  · obtain ⟨y, hy, ey⟩ := hn hname
    set txt := Gen.iso19111.pipeline.g15 (α := ℝ) u.factor with htxt
    have ne : txt ≠ "" := by
      intro h
      rw [h] at hy
      have : (Rs.parseF "" : Except Unit ℝ) = .error () := rfl
      rw [this] at hy; cases hy
    have ey' := abs_le.1 ey
    have py : 0 < y := by nlinarith
    have built : ∃ w, Gen.iso19111.bound_import.build_unit (α := ℝ) #[("vto_meter", txt), ("no_defs", ""), ("type", "crs")] "vunits" "vto_meter" =
        .ok w ∧ w.kind = .Linear ∧ |w.factor - u.factor| ≤ (2 * ε + 2e-10) * u.factor := by
      have t1 : token (α := ℝ) #[("vto_meter", txt), ("no_defs", ""), ("type", "crs")] "vunits" = "" := by simp [token]
      have t2 : token (α := ℝ) #[("vto_meter", txt), ("no_defs", ""), ("type", "crs")] "vto_meter" = txt := by simp [token]
      have z : ¬ Num.eq y (0.0 : ℝ) := by norm_num [num_ofScientific, num_eq, py.ne']
      unfold Gen.iso19111.bound_import.build_unit
      rcases hf : (Gen.iso19111.bound_import.LINEAR_UNITS (α := ℝ)).find? (fun (row : (String × ℝ × String × Int)) =>
          decide ((Num.abs (row.2.1 - y)) < ((1.0e-10 : ℝ) * y))) with _ | row <;> have hf' := hf <;> simp only [num_abs] at hf'
      · refine ⟨UnitOfMeasure.new "unknown" y .Linear, ?_, rfl, ?_⟩
        · simp [t1, t2, ne, hy, hf', z, bind, Except.bind, pure, Except.pure, String.isEmpty_iff, Except.mapError]
        · show |y - u.factor| ≤ _
          refine ey.trans ?_
          nlinarith
      · refine ⟨Gen.iso19111.bound_import.linear_unit row, ?_, (x5_linear row).2, ?_⟩
        · simp [t1, t2, ne, hy, hf', z, bind, Except.bind, pure, Except.pure, String.isEmpty_iff, Except.mapError]
        · rw [(x5_linear row).1]
          have := Array.find?_some hf
          have := of_decide_eq_true this
          change |row.2.1 - y| < _ at this
          norm_num at this
          have := abs_lt.1 this
          rw [abs_le]
          constructor <;> nlinarith
    obtain ⟨w, b1, b2, b3⟩ := built
    obtain ⟨out, o1, o2, o3⟩ := fin _ w b1 (by simp [token]) (by simp [Gen.iso19111.bound_import.has_vertical_unit, token, ne])
    exact ⟨_, out, text "vto_meter" txt ne (by rw [hname]; rfl), o1, o2, by rw [o3]; exact b2, by rw [o3]; exact b3⟩
  · have found : ∃ r ∈ (Gen.projections.conversions.named_units (α := ℝ)).toList, r.id' = id ∧
        r.linear = true ∧ |r.factor - u.factor| < 1e-10 * u.factor := by
      unfold proj_unit_name UnitOfMeasure.kind' at hname
      rw [hk] at hname
      simp only at hname
      unfold Gen.projections.conversions.linear_proj_unit at hname
      rw [← Array.findSome?_toList] at hname
      obtain ⟨r, hr, hc⟩ := List.exists_of_findSome?_eq_some hname
      split at hc
      · rename_i c
        cases hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        refine ⟨r, hr, rfl, c.1, ?_⟩
        have := c.2
        change |r.factor - u.factor| < _ * |u.factor| at this
        rw [abs_of_pos hu] at this
        norm_num at this ⊢
        exact this
      · cases hc
    obtain ⟨r, hr, rfl, hl, near⟩ := found
    obtain ⟨ne, pr, row, hrow, close⟩ := x5_unit_names_agree r hr hl
    have built : Gen.iso19111.bound_import.build_unit (α := ℝ) #[("vunits", r.id'), ("no_defs", ""), ("type", "crs")] "vunits" "vto_meter" =
        .ok (Gen.iso19111.bound_import.linear_unit row) := by
      unfold Gen.iso19111.bound_import.build_unit
      have t1 : token (α := ℝ) #[("vunits", r.id'), ("no_defs", ""), ("type", "crs")] "vunits" = r.id' := by simp [token]
      have t2 : token (α := ℝ) #[("vunits", r.id'), ("no_defs", ""), ("type", "crs")] "vto_meter" = "" := by simp [token]
      simp [t1, t2, ne, hrow, Rs.okOr, bind, Except.bind, pure, Except.pure, String.isEmpty_iff]
    obtain ⟨out, o1, o2, o3⟩ := fin _ _ built (by simp [token]) (by simp [Gen.iso19111.bound_import.has_vertical_unit, token, ne])
    refine ⟨_, out, text "vunits" r.id' ne (by rw [hname]; rfl), o1, o2, by rw [o3]; exact (x5_linear row).2, ?_⟩
    rw [o3, (x5_linear row).1]
    have a := abs_lt.1 near
    have b := abs_le.1 close
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h0 hu.le]

/-- The clause `+units=` or `+to_meter=` written for the unit of a projected CRS, alone among words that name no unit, reads
back as a linear unit of the same size. -/
theorem x5_units_clause_reads_back (u : UnitOfMeasure ℝ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000) (hu : 0 < u.factor)
    (hn : Gen.projections.conversions.linear_proj_unit u.factor = none →
      ∃ y, (Rs.parseF (Gen.iso19111.pipeline.g15 (α := ℝ) u.factor) : Except Unit ℝ) = .ok y ∧ |y - u.factor| ≤ ε * u.factor) :
    ∃ k v, linear_unit_clause u = X5Word (k, v) ∧ ∀ before after : Array (String × String),
      (∀ p ∈ before ++ after, p.1 ≠ "units" ∧ p.1 ≠ "to_meter") →
      ∃ w, Gen.iso19111.bound_import.build_unit (before ++ #[(k, v)] ++ after) "units" "to_meter" = .ok w ∧ w.kind = .Linear ∧
        |w.factor - u.factor| ≤ (2 * ε + 2e-10) * u.factor := by
  have alone : ∀ (k v key : String) (before after : Array (String × String)), (∀ p ∈ before ++ after, p.1 ≠ "units" ∧ p.1 ≠ "to_meter") →
      key = "units" ∨ key = "to_meter" → token (α := ℝ) (before ++ #[(k, v)] ++ after) key = if k = key then v else "" := by
    intro k v key before after h hk
    have none_of : ∀ l : Array (String × String), (∀ p ∈ l, p.1 ≠ "units" ∧ p.1 ≠ "to_meter") →
        l.find? (fun ((name, _) : (String × String)) => decide (name = key)) = none := by
      intro l hl
      rw [Array.find?_eq_none]
      intro p hp
      have := hl p hp
      rcases hk with rfl | rfl <;> simp [this.1, this.2]
    unfold token
    rw [Array.find?_append, Array.find?_append, none_of before (fun p hp => h p (by simp [hp])), none_of after (fun p hp => h p (by simp [hp]))]
    by_cases e : k = key <;> simp [e]
  rcases hname : Gen.projections.conversions.linear_proj_unit u.factor with _ | id
  · obtain ⟨y, hy, ey⟩ := hn hname
    obtain ⟨txt, htxt⟩ : ∃ txt, txt = Gen.iso19111.pipeline.g15 (α := ℝ) u.factor := ⟨_, rfl⟩
    rw [← htxt] at hy
    have ne : txt ≠ "" := by
      intro h
      rw [h] at hy
      have : (Rs.parseF "" : Except Unit ℝ) = .error () := rfl
      rw [this] at hy; cases hy
    have ey' := abs_le.1 ey
    have py : 0 < y := by nlinarith
    have z : ¬ Num.eq y (0.0 : ℝ) := by norm_num [num_ofScientific, num_eq, py.ne']
    refine ⟨"to_meter", txt, ?_, fun before after h => ?_⟩
    · have c : UnitOfMeasure.conversion_to_si (α := ℝ) u = u.factor := rfl
      unfold linear_unit_clause
      rw [c, hname, htxt]
      simp only [X5Word, ← htxt, ne, ite_false]
      rfl
    have t1 := alone "to_meter" txt "units" before after h (Or.inl rfl)
    have t2 := alone "to_meter" txt "to_meter" before after h (Or.inr rfl)
    norm_num at t1 t2
    rcases hf : (Gen.iso19111.bound_import.LINEAR_UNITS (α := ℝ)).find? (fun (row : (String × ℝ × String × Int)) =>
        decide ((Num.abs (row.2.1 - y)) < ((1.0e-10 : ℝ) * y))) with _ | row <;> have hf' := hf <;> simp only [num_abs] at hf'
    · refine ⟨UnitOfMeasure.new "unknown" y .Linear, ?_, rfl, ?_⟩
      · unfold Gen.iso19111.bound_import.build_unit
        simp [t1, t2, ne, hy, hf', z, bind, Except.bind, pure, Except.pure, String.isEmpty_iff, Except.mapError]
      · show |y - u.factor| ≤ _
        refine ey.trans ?_
        nlinarith
    · refine ⟨Gen.iso19111.bound_import.linear_unit row, ?_, (x5_linear row).2, ?_⟩
      · unfold Gen.iso19111.bound_import.build_unit
        simp [t1, t2, ne, hy, hf', z, bind, Except.bind, pure, Except.pure, String.isEmpty_iff, Except.mapError]
      · rw [(x5_linear row).1]
        have := Array.find?_some hf
        have := of_decide_eq_true this
        change |row.2.1 - y| < _ at this
        norm_num at this
        have := abs_lt.1 this
        rw [abs_le]
        constructor <;> nlinarith
  · have found : ∃ r ∈ (Gen.projections.conversions.named_units (α := ℝ)).toList, r.id' = id ∧
        r.linear = true ∧ |r.factor - u.factor| < 1e-10 * u.factor := by
      have hname := hname
      unfold Gen.projections.conversions.linear_proj_unit at hname
      rw [← Array.findSome?_toList] at hname
      obtain ⟨r, hr, hc⟩ := List.exists_of_findSome?_eq_some hname
      split at hc
      · rename_i c
        cases hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        refine ⟨r, hr, rfl, c.1, ?_⟩
        have := c.2
        change |r.factor - u.factor| < _ * |u.factor| at this
        rw [abs_of_pos hu] at this
        norm_num at this ⊢
        exact this
      · cases hc
    obtain ⟨r, hr, rfl, hl, near⟩ := found
    obtain ⟨ne, pr, row, hrow, close⟩ := x5_unit_names_agree r hr hl
    refine ⟨"units", r.id', ?_, fun before after h => ⟨Gen.iso19111.bound_import.linear_unit row, ?_, (x5_linear row).2, ?_⟩⟩
    · have c : UnitOfMeasure.conversion_to_si (α := ℝ) u = u.factor := rfl
      unfold linear_unit_clause
      rw [c, hname]
      simp only [X5Word, ne, ite_false]
      rfl
    · have t1 := alone "units" r.id' "units" before after h (Or.inl rfl)
      have t2 := alone "units" r.id' "to_meter" before after h (Or.inr rfl)
      norm_num at t1 t2
      unfold Gen.iso19111.bound_import.build_unit
      simp [t1, t2, ne, hrow, Rs.okOr, bind, Except.bind, pure, Except.pure, String.isEmpty_iff]
    · rw [(x5_linear row).1]
      have a := abs_lt.1 near
      have b := abs_le.1 close
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg h0 hu.le]

end ProjModel.X5Vertical
