import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.crs_ops.s02

/-! # Loops that change each element of a list: units of the axes, `+approx` on each step -/

namespace ProjModel.M8EachAxis

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.crs_ops

/-- A loop over the indices of a list that rewrites element after element is a `map`, and what the step keeps, the loop
keeps. -/
theorem each {σ β ρ : Type} [Inhabited β] (get : σ → Array β) (rest : σ → ρ) (g : β → β) (init : σ)
    (f : Int → σ → Id (ForInStep σ)) (n : Int) (hn : n = Int.ofNat (get init).size)
    (step : ∀ i s, 0 ≤ i → i < n → ∃ s', f i s = .yield s' ∧ get s' = Rs.setIdx (get s) i (g (Rs.idx (get s) i))
      ∧ rest s' = rest s) :
    get (Id.run (forIn (Rs.rangeI 0 n) init f)) = (get init).map g
      ∧ rest (Id.run (forIn (Rs.rangeI 0 n) init f)) = rest init := by
  subst hn
  refine LotC.range_inv 0 (Int.ofNat (get init).size) (Int.natCast_nonneg _) init f
    (fun i s => (get s).size = (get init).size ∧ rest s = rest init
      ∧ ∀ k (h : k < (get init).size), (get s)[k]? = some (if (k : ℤ) < i then g (get init)[k] else (get init)[k]))
    (fun s => get s = (get init).map g ∧ rest s = rest init) ?_ ?_ ?_
  · refine ⟨rfl, rfl, fun k h => ?_⟩
    rw [ite_eq_right (by omega)]; simp [h]
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨?_, h2⟩
    apply Array.ext (by simp [h1])
    intro k hk _
    have h := h3 k (h1 ▸ hk)
    rw [ite_eq_left (by have := h1 ▸ hk; exact Int.ofNat_lt.2 this)] at h
    rw [Array.getElem?_eq_getElem hk] at h
    simpa using h
  · rintro i s i0 i1 ⟨h1, h2, h3⟩
    obtain ⟨s', e, e1, e2⟩ := step i s i0 i1
    refine Or.inr ⟨s', e, ?_, e2.trans h2, ?_⟩
    · rw [e1]; simp [Rs.setIdx, h1]
    · intro k hk
      have hi : i.toNat < (get init).size := by change i < ((get init).size : ℤ) at i1; omega
      rw [e1]
      unfold Rs.setIdx
      rw [Array.getElem?_setIfInBounds]
      by_cases c : i.toNat = k
      · subst c
        have h := h3 _ hi
        rw [ite_eq_right (by omega)] at h
        rw [ite_eq_left rfl, ite_eq_left (by rw [h1]; exact hi), ite_eq_left (by omega)]
        congr 2
        unfold Rs.idx
        rw [Array.getD_eq_getD_getElem?, h]; rfl
      · rw [ite_eq_right c, h3 k hk]
        congr 1
        by_cases d : (k : ℤ) < i
        · rw [ite_eq_left d, ite_eq_left (by omega)]
        · rw [ite_eq_right d, ite_eq_right (by omega)]

variable {α : Type} [Num α]

theorem replace_eq (a : Axis α) (u : UnitOfMeasure α) :
    replace_linear_axis a u = if a.unit.kind = UnitKind.Linear then { a with unit := u } else a := by
  unfold replace_linear_axis
  by_cases h : a.unit.kind = UnitKind.Linear <;> simp only [h, ite_true, ite_false] <;> rfl

/-- `geographic_angular_unit`: every angular axis takes the unit, every other axis (the height) stays, the datum and
the name stay, and the identifiers go: the CRS is no longer the one of the database. -/
theorem m8_geographic_angular_unit (c : GeographicCRS α) (u : UnitOfMeasure α) :
    geographic_angular_unit c u = { c with
      identified := { c.identified with identifiers := #[] },
      coordinate_system := { c.coordinate_system with
        axes := c.coordinate_system.axes.map fun a => if a.unit.kind = UnitKind.Angular then { a with unit := u } else a } } := by
  have h := each (fun s : GeographicCRS α => s.coordinate_system.axes)
    (fun s => (s.identified, s.datum, s.ensemble, s.coordinate_system.identified, s.implicit_cs))
    (fun a => if a.unit.kind = UnitKind.Angular then { a with unit := u } else a) c
    (fun t s => if (Rs.idx s.coordinate_system.axes t).unit.kind = UnitKind.Angular then
        .yield { s with coordinate_system := { s.coordinate_system with axes := Rs.setIdx s.coordinate_system.axes t { (Rs.idx s.coordinate_system.axes t) with unit := u } } }
      else .yield s) _ rfl (by
      intro i s h0 h1
      by_cases k : (Rs.idx s.coordinate_system.axes i).unit.kind = UnitKind.Angular
      · simp only [k, ite_true]; exact ⟨_, rfl, rfl, rfl⟩
      · simp only [k, ite_false]
        refine ⟨_, rfl, ?_, rfl⟩
        unfold Rs.setIdx Rs.idx
        apply Array.ext (by simp)
        intro j hj hj'
        rw [Array.getElem_setIfInBounds]
        split
        · next e => subst e; simp [hj]
        · rfl)
  obtain ⟨h1, h2⟩ := h
  have e : geographic_angular_unit c u = (fun s : GeographicCRS α => { s with identified := { s.identified with identifiers := #[] } })
      (Id.run (forIn (Rs.rangeI 0 (Int.ofNat c.coordinate_system.axes.size)) c (fun t s => if (Rs.idx s.coordinate_system.axes t).unit.kind = UnitKind.Angular then
        .yield { s with coordinate_system := { s.coordinate_system with axes := Rs.setIdx s.coordinate_system.axes t { (Rs.idx s.coordinate_system.axes t) with unit := u } } }
      else .yield s))) := by
    unfold geographic_angular_unit
    rfl
  rw [e]
  generalize Id.run _ = r at h1 h2 ⊢
  obtain ⟨a, b, d, ⟨f, g⟩, k⟩ := r
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h2
  subst h1
  rfl

/-- `geographic_linear_unit`: only the ellipsoidal height, whose unit is a length, takes the new unit. -/
theorem m8_geographic_linear_unit (c : GeographicCRS α) (u : UnitOfMeasure α) :
    geographic_linear_unit c u = { c with
      identified := { c.identified with identifiers := #[] },
      coordinate_system := { c.coordinate_system with
        axes := c.coordinate_system.axes.map fun a => if a.unit.kind = UnitKind.Linear then { a with unit := u } else a } } := by
  obtain ⟨h1, h2⟩ := each (fun s : GeographicCRS α => s.coordinate_system.axes)
    (fun s => (s.identified, s.datum, s.ensemble, s.coordinate_system.identified, s.implicit_cs))
    (fun a => replace_linear_axis a u) c
    (fun t s => .yield { s with coordinate_system := { s.coordinate_system with axes := Rs.setIdx s.coordinate_system.axes t (replace_linear_axis (Rs.idx s.coordinate_system.axes t) u) } })
    _ rfl (fun i s h0 h1 => ⟨_, rfl, rfl, rfl⟩)
  have e : geographic_linear_unit c u = (fun s : GeographicCRS α => { s with identified := { s.identified with identifiers := #[] } })
      (Id.run (forIn (Rs.rangeI 0 (Int.ofNat c.coordinate_system.axes.size)) c (fun t s =>
        .yield { s with coordinate_system := { s.coordinate_system with axes := Rs.setIdx s.coordinate_system.axes t (replace_linear_axis (Rs.idx s.coordinate_system.axes t) u) } }))) := rfl
  rw [e]
  generalize Id.run _ = r at h1 h2 ⊢
  obtain ⟨a, b, d, ⟨f, g⟩, k⟩ := r
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h2
  subst h1
  simp only [replace_eq]

theorem cartesian_eq (c : CartesianCS α) (u : UnitOfMeasure α) :
    cartesian_with_unit c u = { c with axes := c.axes.map fun a => if a.unit.kind = UnitKind.Linear then { a with unit := u } else a } := by
  obtain ⟨h1, h2⟩ := each (fun s : CartesianCS α => s.axes) (fun s => s.identified)
    (fun a => replace_linear_axis a u) c
    (fun t s => .yield { s with axes := Rs.setIdx s.axes t (replace_linear_axis (Rs.idx s.axes t) u) })
    _ rfl (fun i s h0 h1 => ⟨_, rfl, rfl, rfl⟩)
  have e : cartesian_with_unit c u = Id.run (forIn (Rs.rangeI 0 (Int.ofNat c.axes.size)) c (fun t s =>
        .yield { s with axes := Rs.setIdx s.axes t (replace_linear_axis (Rs.idx s.axes t) u) })) := rfl
  rw [e]
  generalize Id.run _ = r at h1 h2 ⊢
  obtain ⟨a, b⟩ := r
  change b = _ at h1; change a = _ at h2
  subst h1 h2
  simp only [replace_eq]

/-- `engineering_linear_unit`: the linear axes of a Cartesian or vertical system take the unit; a system of another
type is left as it was; the name, the datum and the identifiers stay. -/
theorem m8_engineering_linear_unit (c : EngineeringCRS α) (u : UnitOfMeasure α) :
    (∀ cs, c.coordinate_system = .Cartesian cs → engineering_linear_unit c u = .Engineering { c with
        coordinate_system := .Cartesian { cs with
          axes := cs.axes.map fun a => if a.unit.kind = UnitKind.Linear then { a with unit := u } else a } })
      ∧ (∀ cs, c.coordinate_system = .Vertical cs → engineering_linear_unit c u = .Engineering { c with
        coordinate_system := .Vertical { cs with
          axis := if cs.axis.unit.kind = UnitKind.Linear then { cs.axis with unit := u } else cs.axis } })
      ∧ ((∀ cs, c.coordinate_system ≠ .Cartesian cs) → (∀ cs, c.coordinate_system ≠ .Vertical cs) →
        engineering_linear_unit c u = .Engineering c) := by
  obtain ⟨a, b, s⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · intro cs h; change s = _ at h; subst h
    rw [← cartesian_eq]; rfl
  · intro cs h; change s = _ at h; subst h
    rw [← replace_eq]; rfl
  · intro h g
    cases s with
    | Cartesian cs => exact absurd rfl (h cs)
    | Vertical cs => exact absurd rfl (g cs)
    | _ => rfl

open Gen.iso19111.pipeline in
/-- What `ingest_proj_string` appends: the steps read from the text; with approximate Transverse Mercator asked for,
each of them through `mark_approx`. The steps already there stay in front, untouched. -/
theorem m8_ingest_proj_string (f : PipelineFormatter) (text : String) :
    (PipelineFormatter.ingest_proj_string (α := α) f text).steps =
        f.steps ++ (if f.tmerc = TmercExport.Approximate
          then (parse_proj_string (α := α) text f.globals).1.map
            (PipelineFormatter.mark_approx (α := α) { f with globals := (parse_proj_string (α := α) text f.globals).2 })
          else (parse_proj_string (α := α) text f.globals).1)
      ∧ (PipelineFormatter.ingest_proj_string (α := α) f text).globals = (parse_proj_string (α := α) text f.globals).2 := by
  by_cases h : f.tmerc = TmercExport.Approximate
  · have e : PipelineFormatter.ingest_proj_string (α := α) f text = { f with
        globals := (parse_proj_string (α := α) text f.globals).2,
        steps := f.steps ++ Id.run (forIn (Rs.rangeI 0 (Int.ofNat (parse_proj_string (α := α) text f.globals).1.size))
          (parse_proj_string (α := α) text f.globals).1 (fun t s => .yield (Rs.setIdx s t (PipelineFormatter.mark_approx (α := α)
            { f with globals := (parse_proj_string (α := α) text f.globals).2 } (Rs.idx s t))))) } := by
      unfold PipelineFormatter.ingest_proj_string
      simp only [h, ite_true]; rfl
    rw [e, ite_eq_left h]
    refine ⟨congrArg (f.steps ++ ·) ?_, rfl⟩
    exact (each (fun s : Array Step => s) (fun _ => ()) (PipelineFormatter.mark_approx (α := α) { f with globals := (parse_proj_string (α := α) text f.globals).2 })
      (parse_proj_string (α := α) text f.globals).1 _ _ rfl (fun i s _ _ => ⟨_, rfl, rfl, rfl⟩)).1
  · have e : PipelineFormatter.ingest_proj_string (α := α) f text = { f with
        globals := (parse_proj_string (α := α) text f.globals).2,
        steps := f.steps ++ (parse_proj_string (α := α) text f.globals).1 } := by
      unfold PipelineFormatter.ingest_proj_string
      simp only [h, ite_false]; rfl
    rw [e, ite_eq_right h]
    exact ⟨rfl, rfl⟩

end ProjModel.M8EachAxis
