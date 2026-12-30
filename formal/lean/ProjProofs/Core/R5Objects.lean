import ProjProofs.LemmasC
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.proj_export.s16
import ProjModel.Gen.crs.s01

/-! # What a public object writes, how it moves many points, the axes the base gives -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Objects

open LotC

variable {α : Type} [Num α]

attribute [local irreducible] Gen.iso19111.json.create_from_user_input Gen.iso19111.normalize.normalize_for_visualization Gen.iso19111.factory.DatabaseContext.create

/-- What can be written of an object, in WKT or in PROJJSON, for every object. A CRS: the one its text is read as, for an object made of one CRS or a PROJ text with `type=crs`. An
operation: for a pair of CRS only, the one chosen, in the order of axes of a map. A PROJ text without `type=crs` has nothing to write, nor has anything when the database cannot be opened. -/
theorem r5_exportable (p : Gen.proj.Proj α) (x : Gen.proj.proj_export.Exportable α) (db : Gen.iso19111.factory.DatabaseContext α) :
    Gen.proj.proj_export.exportable_of (α := α) p = some (x, db) ↔ Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧
      (((p.body = .Single ∨ ((∃ op, p.body = .Native op) ∧ Gen.proj.proj_export.has_crs_token (α := α) p.definition = true)) ∧
          ∃ crs, Gen.iso19111.json.create_from_user_input (α := α) p.definition db = .ok crs ∧ x = .Crs crs) ∨
        ∃ pair op, p.body = .Iso pair ∧ Gen.iso19111.normalize.normalize_for_visualization (α := α) (pair.chosen' (α := α)) = some op ∧ x = .Operation op) := by
  unfold Gen.proj.proj_export.exportable_of
  cases hd : Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | ok d =>
    have crs : ∀ (s : Prop) (hs : s), ((Gen.iso19111.json.create_from_user_input (α := α) p.definition d).toOption.bind fun crs => some (Gen.proj.proj_export.Exportable.Crs crs, d)) = some (x, db) ↔
        (.ok d : Except Gen.iso19111.model.FactoryError _) = .ok db ∧ s ∧ ∃ crs, Gen.iso19111.json.create_from_user_input (α := α) p.definition db = .ok crs ∧ x = .Crs crs := by
      intro s hs
      cases hc : Gen.iso19111.json.create_from_user_input (α := α) p.definition d with
      | error e =>
        refine ⟨fun h => (by cases h), fun ⟨h1, _, c, h2, _⟩ => ?_⟩
        rw [← Except.ok.inj h1, hc] at h2; cases h2
      | ok c =>
        constructor
        · intro h
          have h := Option.some.inj h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          exact ⟨by rw [h2], hs, c, by rw [← h2, hc], h1.symm⟩
        · rintro ⟨h1, _, c', h2, h3⟩
          have h1 := Except.ok.inj h1
          rw [← h1, hc] at h2
          rw [h3, ← h1, Except.ok.inj h2]
          rfl
    cases hb : p.body with
    | Single =>
      refine Iff.trans (crs True trivial) ?_
      simp
    | Native op =>
      cases ht : Gen.proj.proj_export.has_crs_token (α := α) p.definition with
      | true =>
        refine Iff.trans (crs True trivial) ?_
        simp
      | false =>
        constructor
        · intro h; cases h
        · rintro ⟨_, ⟨h | ⟨_, h⟩, _⟩ | ⟨_, _, h, _⟩⟩ <;> cases h
    | Iso pair =>
      cases hn : Gen.iso19111.normalize.normalize_for_visualization (α := α) (pair.chosen' (α := α)) with
      | none =>
        have e : (do let normalized ← Gen.iso19111.normalize.normalize_for_visualization (α := α) (pair.chosen' (α := α))
                     return (← some (Gen.proj.proj_export.Exportable.Operation normalized, d)) : Option _) = none := by rw [hn]; rfl
        constructor
        · intro h
          have h := e.symm.trans h
          cases h
        · rintro ⟨_, ⟨h | ⟨⟨_, h⟩, _⟩, _⟩ | ⟨q, o, h, k, _⟩⟩
          · cases h
          · cases h
          · cases h; rw [hn] at k; cases k
      | some o =>
        have e : (do let normalized ← Gen.iso19111.normalize.normalize_for_visualization (α := α) (pair.chosen' (α := α))
                     return (← some (Gen.proj.proj_export.Exportable.Operation normalized, d)) : Option _) = some (.Operation o, d) := by rw [hn]; rfl
        constructor
        · intro h
          have h := Option.some.inj (e.symm.trans h)
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact ⟨congrArg _ h2, .inr ⟨pair, o, rfl, hn, h1.symm⟩⟩
        · rintro ⟨h0, ⟨h | ⟨⟨_, h⟩, _⟩, _⟩ | ⟨q, o', h, k, hx⟩⟩
          · cases h
          · cases h
          · cases h
            rw [hn] at k
            have k := Option.some.inj k
            refine Eq.trans e ?_
            rw [hx, k, Except.ok.inj h0]

/-- One place of a list of points after a conversion: a place that had failed is left as it is, a point that is converted takes its new value, one that is refused keeps its own and its
error is noted. -/
def r5_after {β ε : Type} (run : β → Except ε β) (c : β) (f : Option ε) : β × Option ε :=
  match f with
  | some e => (c, some e)
  | none => match run c with | .ok o => (o, none) | .error e => (c, some e)

private theorem r5_each (run : Gen.engine.Coord α → Except Gen.engine.TransformError (Gen.engine.Coord α)) (coords : Array (Gen.engine.Coord α))
    (failed : Array (Option Gen.engine.TransformError)) (hs : coords.size = failed.size) (body : Int → Array (Gen.engine.Coord α) × Array (Option Gen.engine.TransformError) →
      Id (ForInStep (Array (Gen.engine.Coord α) × Array (Option Gen.engine.TransformError))))
    (hb : ∀ i s, body i s = ForInStep.yield (if (Rs.idx s.2 i).isNone = true then
      match run (Rs.idx s.1 i) with | .ok o => (Rs.setIdx s.1 i o, s.2) | .error e => (s.1, Rs.setIdx s.2 i (some e)) else s))
    (r : Array (Gen.engine.Coord α) × Array (Option Gen.engine.TransformError))
    (hr : Id.run (forIn (Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size))) (coords, failed) body) = r) :
    r.1.size = coords.size ∧ r.2.size = failed.size ∧ ∀ i : Int, 0 ≤ i → i < coords.size →
      (Rs.idx r.1 i, Rs.idx r.2 i) = r5_after run (Rs.idx coords i) (Rs.idx failed i) := by
  have m : Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size) = Int.ofNat coords.size := by
    rw [hs]; unfold Rs.imin; simp
  rw [m] at hr
  rw [← hr]
  refine range_inv 0 (Int.ofNat coords.size) (by simp) (coords, failed) body
    (fun n s => s.1.size = coords.size ∧ s.2.size = failed.size ∧ ∀ i : Int, 0 ≤ i → i < coords.size →
      (Rs.idx s.1 i, Rs.idx s.2 i) = if i < n then r5_after run (Rs.idx coords i) (Rs.idx failed i) else (Rs.idx coords i, Rs.idx failed i))
    (fun s => s.1.size = coords.size ∧ s.2.size = failed.size ∧ ∀ i : Int, 0 ≤ i → i < coords.size →
      (Rs.idx s.1 i, Rs.idx s.2 i) = r5_after run (Rs.idx coords i) (Rs.idx failed i)) ?_ ?_ ?_
  · exact ⟨rfl, rfl, fun i h _ => by rw [ite_eq_right (by omega)]⟩
  · rintro s ⟨a, b, c⟩
    exact ⟨a, b, fun i h h' => by rw [c i h h', ite_eq_left (by simpa using h')]⟩
  · rintro i s h0 h1 ⟨a, b, c⟩
    right
    refine ⟨_, hb i s, ?_⟩
    have h1' : i < coords.size := by simpa using h1
    have now := c i h0 h1'
    rw [ite_eq_right (by omega)] at now
    have now1 : Rs.idx s.1 i = Rs.idx coords i := congrArg Prod.fst now
    have now2 : Rs.idx s.2 i = Rs.idx failed i := congrArg Prod.snd now
    have other : ∀ j : Int, 0 ≤ j → j < coords.size → j ≠ i → (Rs.idx s.1 j, Rs.idx s.2 j) =
        if j < i + 1 then r5_after run (Rs.idx coords j) (Rs.idx failed j) else (Rs.idx coords j, Rs.idx failed j) := by
      intro j j0 j1 jn
      rw [c j j0 j1]
      by_cases k : j < i
      · rw [ite_eq_left k, ite_eq_left (by omega)]
      · rw [ite_eq_right k, ite_eq_right (by omega)]
    rw [now1, now2]
    cases hf : Rs.idx failed i with
    | some e =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      refine ⟨a, b, fun j j0 j1 => ?_⟩
      by_cases jn : j = i
      · subst jn
        rw [ite_eq_left (by omega), now, hf]; rfl
      · exact other j j0 j1 jn
    | none =>
      simp only [Option.isNone_none, ite_true]
      cases hc : run (Rs.idx coords i) with
      | ok o =>
        refine ⟨by simpa using a, b, fun j j0 j1 => ?_⟩
        dsimp only
        rw [idx_setIdx _ _ _ _ h0 j0 (by omega)]
        by_cases jn : j = i
        · subst jn
          rw [ite_eq_left rfl, ite_eq_left (by omega), now2, hf]
          unfold r5_after
          rw [hc]
        · rw [ite_eq_right (Ne.symm jn)]; exact other j j0 j1 jn
      | error e =>
        refine ⟨a, by simpa using b, fun j j0 j1 => ?_⟩
        dsimp only
        rw [idx_setIdx _ _ _ _ h0 j0 (by omega)]
        by_cases jn : j = i
        · subst jn
          rw [ite_eq_left rfl, ite_eq_left (by omega), now1, hf]
          unfold r5_after
          rw [hc]
        · rw [ite_eq_right (Ne.symm jn)]; exact other j j0 j1 jn

/-- Many points at once are the same points one by one, for an object made from a PROJ text whose step has no way of its own to take many points (such as `longlat`): a place that had failed is not touched, a point refused keeps its value and its error is noted, and the lists keep their length. -/
theorem r5_trans_batch (p : Gen.proj.Proj α) (op : Gen.engine.Operation α) (hp : p.body = .Native op)
    (hf : op.step.forward_batch = op.step.forward_batch' (α := α)) (hi : op.step.inverse_batch = op.step.inverse_batch' (α := α))
    (coords : Array (Gen.engine.Coord α)) (failed : Array (Option Gen.engine.TransformError)) (hs : coords.size = failed.size) (way : Gen.proj.Direction) :
    let r := p.trans_batch (α := α) coords way failed
    r.1.size = coords.size ∧ r.2.size = failed.size ∧ ∀ i : Int, 0 ≤ i → i < coords.size →
      (Rs.idx r.1 i, Rs.idx r.2 i) = r5_after (fun c => p.trans_coord (α := α) c way) (Rs.idx coords i) (Rs.idx failed i) := by
  intro r
  have hr : p.trans_batch (α := α) coords way failed = r := rfl
  clear_value r
  unfold Gen.proj.Proj.trans_batch at hr
  unfold Gen.proj.Proj.trans_coord
  rw [hp] at hr ⊢
  cases way with
  | Forward =>
    change op.step.forward_batch coords failed = r at hr
    rw [hf] at hr
    unfold Gen.engine.Step.forward_batch' at hr
    refine r5_each op.step.forward coords failed hs _ ?_ r hr
    intro i s
    dsimp only
    split
    · split <;> rename_i h <;> rw [h] <;> rfl
    · rfl
  | Inverse =>
    change op.step.inverse_batch coords failed = r at hr
    rw [hi] at hr
    unfold Gen.engine.Step.inverse_batch' at hr
    refine r5_each op.step.inverse coords failed hs _ ?_ r hr
    intro i s
    dsimp only
    split
    · split <;> rename_i h <;> rw [h] <;> rfl
    · rfl

/-- The axes of a system of coordinates are the rows the base answers for it, in their order, each read as the kind its name and its direction say; one row that cannot be read or is of no
known kind refuses the whole, and so does a system without a row. -/
theorem r5_axes_of (c : Gen.outside.Connection α) (auth code : String) (l : Array Gen.crs.AxisKind) (h : Gen.crs.axes_of (α := α) c auth code = .ok l) :
    l ≠ #[] ∧ ∃ sql statement read, ∃ rows : Array (Except Gen.outside.SqlError (String × String)), c.prepare (α := α) sql = .ok statement ∧
      statement.query_map (α := α) #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] read = .ok rows ∧ rows.size = l.size ∧
      ∀ i (hi : i < l.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧ Gen.crs.classify_axis (α := α) name orientation = some l[i] := by
  unfold Gen.crs.axes_of at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨rows, hrows, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  dsimp only at h
  have key : r.size = rows.size ∧ ∀ i (hi : i < r.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧
      Gen.crs.classify_axis (α := α) name orientation = some r[i] := by
    refine array_inv_e rows #[] r _ (fun n s => s.size = n ∧ ∀ i (hi : i < s.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧
      Gen.crs.classify_axis (α := α) name orientation = some s[i]) (fun s => s.size = rows.size ∧ ∀ i (hi : i < s.size), ∃ name orientation, rows[i]? = some (.ok (name, orientation)) ∧
      Gen.crs.classify_axis (α := α) name orientation = some s[i]) ⟨rfl, fun i hi => absurd hi (by simp)⟩ (fun s hs => hs) ?_ hr
    rintro i hi s t ⟨hs1, hs2⟩ ht
    obtain ⟨⟨name, orientation⟩, h1, ht⟩ := bind_eq_ok ht
    obtain ⟨kind, h2, ht⟩ := bind_eq_ok ht
    cases ht
    have h2' : Gen.crs.classify_axis (α := α) name orientation = some kind := by
      revert h2
      cases Gen.crs.classify_axis (α := α) name orientation with
      | none => intro e; cases e
      | some x => intro e; cases e; rfl
    refine ⟨by simp [hs1], fun j hj => ?_⟩
    by_cases hj' : j < s.size
    · obtain ⟨n, o, k1, k2⟩ := hs2 j hj'
      exact ⟨n, o, k1, by rw [k2]; simp [Array.getElem_push, hj']⟩
    · have : j = i := by simp at hj; omega
      subst this
      refine ⟨name, orientation, ?_, by rw [h2']; simp [Array.getElem_push, hs1]⟩
      rw [Array.getElem?_eq_getElem hi, h1]
  split at h
  · cases h
  · next hne =>
    cases h
    exact ⟨fun e => hne (by rw [e]; rfl), _, st, _, rows, hst, hrows, key.1.symm, key.2⟩

end ProjModel.R5Objects
