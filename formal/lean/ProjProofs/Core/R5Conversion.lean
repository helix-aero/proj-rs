import ProjProofs.LemmasC
import ProjModel.Gen.crs.s01

/-! # The parameters of a conversion, as the base writes them -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Conversion

open LotC Gen.crs

variable {α : Type} [Num α]

/-- The place `slot` of the row holds this code, this value, and this authority and code of a unit. -/
def r5_reads (row : Gen.outside.Row α) (slot code : Int) (value : α) (auth unit : Option String) : Prop :=
  column_i64_opt (α := α) row (1 + slot * 4) = .ok (some code) ∧ column_f64_opt (α := α) row (1 + slot * 4 + 1) = .ok (some value) ∧
    column_text_opt (α := α) row (1 + slot * 4 + 2) = .ok auth ∧ column_text_opt (α := α) row (1 + slot * 4 + 3) = .ok unit

/-- The unit of a parameter is the one the base gives for the authority and the code of its place, and there is none unless both are there. -/
def r5_unit (c : Gen.outside.Connection α) (p : RawParam α) (auth unit : Option String) : Prop :=
  (∃ a u, auth = some a ∧ unit = some u ∧ unit_of (α := α) c a u = .ok (p.unit_type, p.conv, p.unit_name)) ∨
    ((auth = none ∨ unit = none) ∧ p.unit_type = "" ∧ p.conv = none ∧ p.unit_name = "")

private theorem r5_first_row {T : Type} [Inhabited T] {c : Gen.outside.Connection α} {sql : String} {ps : Array (Gen.outside.ValueRef α)}
    {read : Gen.outside.Row α → Except Gen.outside.SqlError T} {v : T} (h : c.query_row sql ps read = .ok v) :
    ∃ rows row, c.ask sql ps = .ok rows ∧ Rs.getO rows 0 = some row ∧ read row = .ok v := by
  unfold Gen.outside.Connection.query_row at h
  obtain ⟨rows, h1, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · next row hr => exact ⟨rows, row, h1, hr, h⟩
  · cases h

/-- The method and the parameters of a conversion are those of the first row the base answers for its code: seven parameters at most, each with the code, the value and the unit of one and the
same place of the row, never those of two places; and no place with a code and a value is passed over. -/
theorem r5_conversion_row (c : Gen.outside.Connection α) (code : String) (method : Int) (ps : Array (RawParam α))
    (h : conversion_row (α := α) c code = .ok (method, ps)) :
    ∃ sql rows row, c.ask sql #[.Text (Rs.bytes code)] = .ok rows ∧ Rs.getO rows 0 = some row ∧ column_i64 (α := α) row 0 = .ok method ∧ ps.size ≤ 7 ∧
      (∀ p ∈ ps, ∃ slot auth unit, 0 ≤ slot ∧ slot < 7 ∧ r5_reads row slot p.code p.value auth unit ∧ r5_unit c p auth unit) ∧
      ∀ slot n v, 0 ≤ slot → slot < 7 → column_i64_opt (α := α) row (1 + slot * 4) = .ok (some n) → column_f64_opt (α := α) row (1 + slot * 4 + 1) = .ok (some v) →
        ∃ p ∈ ps, p.code = n ∧ p.value = v := by
  unfold conversion_row at h
  obtain ⟨⟨m, slots⟩, hq, h⟩ := bind_eq_ok h
  obtain ⟨rows, row, h1, h2, h3⟩ := r5_first_row hq
  obtain ⟨m', hm, h3⟩ := bind_eq_ok h3
  obtain ⟨slots', hslots, h3⟩ := bind_eq_ok h3
  cases h3
  have places : slots.size ≤ 7 ∧ (∀ q ∈ slots, ∃ slot, 0 ≤ slot ∧ slot < 7 ∧ r5_reads row slot q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      ∀ slot n v, 0 ≤ slot → slot < 7 → column_i64_opt (α := α) row (1 + slot * 4) = .ok (some n) → column_f64_opt (α := α) row (1 + slot * 4 + 1) = .ok (some v) →
        ∃ q ∈ slots, q.1 = n ∧ q.2.1 = v := by
    refine range_inv_e 0 7 (by decide) #[] slots _
      (fun i (s : Array (Int × α × Option String × Option String)) => (s.size : Int) ≤ i ∧ (∀ q ∈ s, ∃ slot, 0 ≤ slot ∧ slot < 7 ∧ r5_reads row slot q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
        ∀ slot n v, 0 ≤ slot → slot < i → column_i64_opt (α := α) row (1 + slot * 4) = .ok (some n) → column_f64_opt (α := α) row (1 + slot * 4 + 1) = .ok (some v) →
          ∃ q ∈ s, q.1 = n ∧ q.2.1 = v) (fun (s : Array (Int × α × Option String × Option String)) => s.size ≤ 7 ∧ (∀ q ∈ s, ∃ slot, 0 ≤ slot ∧ slot < 7 ∧ r5_reads row slot q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
        ∀ slot n v, 0 ≤ slot → slot < 7 → column_i64_opt (α := α) row (1 + slot * 4) = .ok (some n) → column_f64_opt (α := α) row (1 + slot * 4 + 1) = .ok (some v) →
          ∃ q ∈ s, q.1 = n ∧ q.2.1 = v) ?_ ?_ ?_ hslots
    · exact ⟨by simp, fun q hq => by simp at hq, fun slot n v a b => by omega⟩
    · rintro s ⟨a, b, d⟩; exact ⟨by omega, b, d⟩
    · rintro i s t i0 i1 ⟨a, b, d⟩ ht
      obtain ⟨o1, k1, ht⟩ := bind_eq_ok ht
      cases o1 with
      | none =>
        cases ht
        refine ⟨by omega, b, fun slot n v s0 s1 e1 e2 => ?_⟩
        by_cases q : slot = i
        · subst q; rw [k1] at e1; cases e1
        · exact d slot n v s0 (by omega) e1 e2
      | some n1 =>
        obtain ⟨o2, k2, ht⟩ := bind_eq_ok ht
        cases o2 with
        | none =>
          cases ht
          refine ⟨by omega, b, fun slot n v s0 s1 e1 e2 => ?_⟩
          by_cases q : slot = i
          · subst q; rw [k2] at e2; cases e2
          · exact d slot n v s0 (by omega) e1 e2
        | some v1 =>
          obtain ⟨o3, k3, ht⟩ := bind_eq_ok ht
          obtain ⟨o4, k4, ht⟩ := bind_eq_ok ht
          cases ht
          refine ⟨by simp; omega, fun q hq => ?_, fun slot n v s0 s1 e1 e2 => ?_⟩
          · rcases Array.mem_push.1 hq with hq | rfl
            · exact b q hq
            · exact ⟨i, i0, i1, k1, k2, k3, k4⟩
          · by_cases q : slot = i
            · subst q
              rw [k1] at e1; rw [k2] at e2
              cases e1; cases e2
              exact ⟨_, Array.mem_push_self, rfl, rfl⟩
            · obtain ⟨x, hx, r⟩ := d slot n v s0 (by omega) e1 e2
              exact ⟨x, Array.mem_push_of_mem _ hx, r⟩
  obtain ⟨p1, p2, p3⟩ := places
  dsimp only at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases h
  have made : ps.size = slots.size ∧ ∀ i (hi : i < ps.size) (hj : i < slots.size), ps[i].code = slots[i].1 ∧ ps[i].value = slots[i].2.1 ∧ r5_unit c ps[i] slots[i].2.2.1 slots[i].2.2.2 := by
    refine array_inv_e slots #[] ps _ (fun n (s : Array (RawParam α)) => s.size = n ∧ ∀ i (hi : i < s.size) (hj : i < slots.size),
        s[i].code = slots[i].1 ∧ s[i].value = slots[i].2.1 ∧ r5_unit c s[i] slots[i].2.2.1 slots[i].2.2.2)
      (fun (s : Array (RawParam α)) => s.size = slots.size ∧ ∀ i (hi : i < s.size) (hj : i < slots.size),
        s[i].code = slots[i].1 ∧ s[i].value = slots[i].2.1 ∧ r5_unit c s[i] slots[i].2.2.1 slots[i].2.2.2) ⟨rfl, fun i hi => absurd hi (by simp)⟩ (fun _ h => h) ?_ hr
    rintro n hn s t ⟨a, b⟩ ht
    have grow : ∀ p : RawParam α, p.code = slots[n].1 → p.value = slots[n].2.1 → r5_unit c p slots[n].2.2.1 slots[n].2.2.2 →
        (s.push p).size = n + 1 ∧ ∀ i (hi : i < (s.push p).size) (hj : i < slots.size),
          (s.push p)[i].code = slots[i].1 ∧ (s.push p)[i].value = slots[i].2.1 ∧ r5_unit c (s.push p)[i] slots[i].2.2.1 slots[i].2.2.2 := by
      intro p e1 e2 e3
      refine ⟨by simp [a], fun i hi hj => ?_⟩
      by_cases q : i < s.size
      · rw [Array.getElem_push_lt q]; exact b i q hj
      · have : i = n := by simp at hi; omega
        subst this
        have e : (s.push p)[i] = p := by simp [Array.getElem_push, a]
        rw [e]; exact ⟨e1, e2, e3⟩
    split at ht
    · rename_i x y e
      obtain ⟨ex, ey⟩ := Prod.mk.inj e
      obtain ⟨⟨u1, u2, u3⟩, k, ht⟩ := bind_eq_ok ht
      cases ht
      exact grow _ rfl rfl (.inl ⟨x, y, ex, ey, k⟩)
    · rename_i no
      cases ht
      refine grow _ rfl rfl (.inr ⟨?_, rfl, rfl, rfl⟩)
      cases e1 : slots[n].2.2.1 with
      | none => exact .inl rfl
      | some x =>
        cases e2 : slots[n].2.2.2 with
        | none => exact .inr rfl
        | some y => exact (no x y (by rw [e1, e2])).elim
  refine ⟨_, rows, row, h1, h2, hm, by rw [made.1]; exact p1, fun p hp => ?_, fun slot n v s0 s1 e1 e2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hp
    have hj : i < slots.size := by rw [← made.1]; exact hi
    obtain ⟨m1, m2, m3⟩ := made.2 i hi hj
    obtain ⟨slot, s0, s1, r⟩ := p2 _ (Array.getElem_mem hj)
    exact ⟨slot, _, _, s0, s1, by rw [m1, m2]; exact r, m3⟩
  · obtain ⟨q, hq, q1, q2⟩ := p3 slot n v s0 s1 e1 e2
    obtain ⟨i, hj, rfl⟩ := Array.getElem_of_mem hq
    have hi : i < ps.size := by rw [made.1]; exact hj
    obtain ⟨m1, m2, _⟩ := made.2 i hi hj
    exact ⟨_, Array.getElem_mem hi, m1.trans q1, m2.trans q2⟩

end ProjModel.R5Conversion
