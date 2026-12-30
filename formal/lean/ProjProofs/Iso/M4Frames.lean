import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt.s16

/-! # The frames and the coordinate systems the WKT writer writes: every node opened is closed

The first part is the one of `M4Nodes`, over the same `Keeps`: two proof files of a lot do not import each other. -/

namespace ProjModel.M4Frames

open ProjModel Gen.iso19111 Gen.iso19111.wkt

variable {α : Type} [Num α]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `g` is `f` with text added at its end, and perhaps the marks "this node has a child"; the open nodes, the
identifiers to write, the units and all the settings are those of `f`. -/
def Keeps (f g : WktFormatter α) : Prop :=
  ∃ (s : String) (c : Array Bool), c.size = f.stack_has_child.size ∧
    g = { f with result := f.result ++ s, stack_has_child := c }

theorem Keeps.refl (f : WktFormatter α) : Keeps f f := ⟨"", f.stack_has_child, rfl, by simp⟩

theorem Keeps.trans {f g h : WktFormatter α} (a : Keeps f g) (b : Keeps g h) : Keeps f h := by
  obtain ⟨s, c, hc, rfl⟩ := a
  obtain ⟨t, d, hd, rfl⟩ := b
  exact ⟨s ++ t, d, hd.trans hc, by simp [String.append_assoc]⟩

theorem Keeps.known {f g h : WktFormatter α} (b : Keeps g h) (a : Keeps f g) : Keeps f h := a.trans b

theorem Keeps.append (f : WktFormatter α) (s : String) : Keeps f { f with result := f.result ++ s } :=
  ⟨s, f.stack_has_child, rfl, rfl⟩

theorem push_eq (a : String) (c : Char) : a.push c = a ++ String.singleton c := by
  apply String.toList_injective; simp

/-- `b` is `a` with text at the end. -/
def Longer (a b : String) : Prop := ∃ s, b = a ++ s

theorem Longer.refl (a : String) : Longer a a := ⟨"", by simp⟩
theorem Longer.push {a b : String} (h : Longer a b) (c : Char) : Longer a (b.push c) := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s ++ String.singleton c, by rw [push_eq, String.append_assoc]⟩
theorem Longer.append {a b : String} (h : Longer a b) (t : String) : Longer a (b ++ t) := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s ++ t, by rw [String.append_assoc]⟩

theorem size_setIdx {β : Type} (a : Array β) (i : Int) (v : β) : (Rs.setIdx a i v).size = a.size := by
  simp [Rs.setIdx]

theorem start_child_keeps (f : WktFormatter α) : Keeps f (WktFormatter.start_child (α := α) f) := by
  unfold WktFormatter.start_child
  simp only [Id.run, pure, bind]
  split
  · split
    · exact ⟨",", _, size_setIdx .., by rw [push_eq]; rfl⟩
    · refine ⟨"", _, ?_, by rw [String.append_empty]⟩
      exact size_setIdx ..
  · exact Keeps.refl f

theorem add_raw_keeps (f : WktFormatter α) (t : String) : Keeps f (WktFormatter.add_raw (α := α) f t) :=
  (start_child_keeps f).trans (Keeps.append _ t)

theorem add_number_keeps (f : WktFormatter α) (x : α) : Keeps f (WktFormatter.add_number (α := α) f x) :=
  (start_child_keeps f).trans (Keeps.append _ _)

/-- A quote is written twice. -/
def doubled (l : List Char) : List Char := l.flatMap fun c => if c = '"' then ['"', '"'] else [c]

/-- `add_quoted` writes the text between quotes, each quote of it doubled, after the comma `start_child` may write. -/
theorem add_quoted (f : WktFormatter α) (t : String) :
    WktFormatter.add_quoted (α := α) f t =
      { WktFormatter.start_child (α := α) f with
        result := (WktFormatter.start_child (α := α) f).result ++ String.ofList ('"' :: doubled t.toList ++ ['"']) } := by
  have key : ∀ (l : List Char) (g : WktFormatter α),
      (forIn l g fun ch g => (if ch = '"' then
          pure (ForInStep.yield { { g with result := g.result.push '"' } with result := (g.result.push '"').push ch })
        else pure (ForInStep.yield { g with result := g.result.push ch }) : Id (ForInStep (WktFormatter α)))) =
        pure { g with result := g.result ++ String.ofList (doubled l) } := by
    intro l
    induction l with
    | nil => intro g; simp [doubled]
    | cons c l ih =>
      intro g
      rw [List.forIn_cons]
      by_cases h : c = '"'
      · subst h
        simp only [↓reduceIte, pure_bind]
        rw [ih]
        simp only [doubled, List.flatMap_cons, ↓reduceIte]
        congr 2
        apply String.toList_injective
        simp
      · simp only [h, ↓reduceIte, pure_bind]
        rw [ih]
        simp only [doubled, List.flatMap_cons, h, ↓reduceIte]
        congr 2
        apply String.toList_injective
        simp
  unfold WktFormatter.add_quoted
  simp only [Rs.chars, List.forIn_toArray, Id.run]
  have k := key t.toList { WktFormatter.start_child (α := α) f with result := (WktFormatter.start_child (α := α) f).result.push '"' }
  simp only [pure, bind] at k ⊢
  rw [k]
  congr 1
  apply String.toList_injective
  simp

theorem add_quoted_keeps (f : WktFormatter α) (t : String) : Keeps f (WktFormatter.add_quoted (α := α) f t) := by
  rw [add_quoted]
  exact (start_child_keeps f).trans (Keeps.append _ _)

/-- `g` is `f` with one more node open: text at the end, one more level, one more entry on each stack, nothing else. -/
def Opened (f : WktFormatter α) (k : String) (g : WktFormatter α) : Prop :=
  Longer f.result g.result ∧ ∃ (c : Array Bool) (o h : Bool), c.size = f.stack_has_child.size ∧
    g = { f with result := g.result, indent_level := f.indent_level + 1, stack_has_child := c.push false,
                 stack_empty := f.stack_empty.push k.isEmpty, output_id := f.output_id.push o,
                 stack_has_id := f.stack_has_id.push h }

theorem ite_pred {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {a b : β} (h : P a) (k : P b) :
    P (if c then a else b) := by split <;> assumption

/-- `start_node` opens one node. -/
theorem start_node (f : WktFormatter α) (k : String) (i : NodeId) :
    Opened f k (WktFormatter.start_node (α := α) f k i) := by
  unfold WktFormatter.start_node WktFormatter.write_indent
  simp only [Id.run, pure]
  repeat' refine ite_pred (P := Opened f k) ?_ ?_
  all_goals
    refine ⟨?_, _, _, _, ?_, rfl⟩
    · dsimp only
      repeat first | with_reducible exact Longer.refl _ | with_reducible apply Longer.push | with_reducible apply Longer.append
    · first | rfl | exact size_setIdx ..

/-- **A node is closed as it was opened**: what is written inside keeps the open nodes, so `end_node` gives back the
state before `start_node`, with more text. -/
theorem node_keeps (f g : WktFormatter α) (k : String) (i : NodeId)
    (h : Keeps (WktFormatter.start_node (α := α) f k i) g) : Keeps f (WktFormatter.end_node (α := α) g) := by
  obtain ⟨⟨s, hs⟩, c, o, b, hc, e⟩ := start_node f k i
  rw [hs] at e
  rw [e] at h
  obtain ⟨t, d, hd, rfl⟩ := h
  simp only [Array.size_push] at hd
  unfold WktFormatter.end_node
  simp only [Id.run, pure, bind]
  have hs : d.pop.size = f.stack_has_child.size := by simp [hd, hc]
  split
  · exact ⟨s ++ t ++ "]", d.pop, hs, by simp [String.append_assoc, push_eq]⟩
  · exact ⟨s ++ t, d.pop, hs, by simp [String.append_assoc]⟩

/-! ## Step by step, on a state reached from `f` -/

theorem Keeps.quoted {f g : WktFormatter α} (h : Keeps f g) (t : String) : Keeps f (WktFormatter.add_quoted (α := α) g t) :=
  h.trans (add_quoted_keeps g t)
theorem Keeps.raw {f g : WktFormatter α} (h : Keeps f g) (t : String) : Keeps f (WktFormatter.add_raw (α := α) g t) :=
  h.trans (add_raw_keeps g t)
theorem Keeps.number {f g : WktFormatter α} (h : Keeps f g) (x : α) : Keeps f (WktFormatter.add_number (α := α) g x) :=
  h.trans (add_number_keeps g x)
theorem Keeps.node {f g h : WktFormatter α} {k : String} {i : NodeId}
    (b : Keeps (WktFormatter.start_node (α := α) g k i) h) (a : Keeps f g) :
    Keeps f (WktFormatter.end_node (α := α) h) := a.trans (node_keeps g h k i b)
theorem Keeps.ite {f a b : WktFormatter α} {c : Prop} [Decidable c] (h : Keeps f a) (k : Keeps f b) :
    Keeps f (if c then a else b) := by split <;> assumption

/-- The state in a step of a loop. -/
def out {β : Type} : ForInStep β → β
  | .yield b => b
  | .done b => b

theorem loop_keeps {β : Type} (l : Array β) (body : β → WktFormatter α → Id (ForInStep (WktFormatter α)))
    (h : ∀ x g, Keeps g (out (Id.run (body x g)))) (f : WktFormatter α) : Keeps f (Id.run (forIn l f body)) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing f with
  | nil => exact Keeps.refl f
  | cons x l ih =>
    rw [List.forIn_cons]
    have hx := h x f
    simp only [bind, Id.run] at hx ⊢
    generalize body x f = r at hx ⊢
    cases r with
    | done g => exact hx
    | yield g => exact hx.trans (ih g)

/-- The same loop, when the turns are known to keep the nodes for the elements of the array only. -/
theorem loop_keeps_mem {β : Type} (l : Array β) (body : β → WktFormatter α → Id (ForInStep (WktFormatter α)))
    (h : ∀ x ∈ l, ∀ g, Keeps g (out (Id.run (body x g)))) (f : WktFormatter α) :
    Keeps f (Id.run (forIn l f body)) := by
  rw [← Array.forIn_toList]
  replace h : ∀ x ∈ l.toList, ∀ g, Keeps g (out (Id.run (body x g))) := fun x hx => h x (Array.mem_toList_iff.mp hx)
  generalize l.toList = l at h ⊢
  induction l generalizing f with
  | nil => exact Keeps.refl f
  | cons x l ih =>
    rw [List.forIn_cons]
    have hx := h x (by simp) f
    replace ih := ih (h := fun y hy => h y (by simp [hy]))
    simp only [bind, Id.run] at hx ⊢
    generalize body x f = r at hx ⊢
    cases r with
    | done g => exact hx
    | yield g => exact hx.trans (ih g)

/-! ## The nodes the writer writes -/

/-- `UNIT[...]` and its forms: the node is closed and no setting changes, whatever the unit. -/
theorem export_unit (f : WktFormatter α) (u : model.UnitOfMeasure α) (k : Option String) :
    Keeps f (WktFormatter.export_unit (α := α) f u k) := by
  unfold WktFormatter.export_unit
  simp only [Id.run, pure]
  repeat first
    | with_reducible exact Keeps.refl _
    | with_reducible apply Keeps.quoted
    | with_reducible apply Keeps.raw
    | with_reducible apply Keeps.number
    | with_reducible apply Keeps.node
    | with_reducible apply Keeps.ite

theorem Keeps.unit {f g : WktFormatter α} (h : Keeps f g) (u : model.UnitOfMeasure α) (k : Option String) :
    Keeps f (WktFormatter.export_unit (α := α) g u k) := h.trans (export_unit g u k)

/-- A loop whose every turn keeps the open nodes keeps them. -/
theorem Keeps.loop {β : Type} {f g : WktFormatter α} (h : Keeps f g) (l : Array β)
    (body : β → WktFormatter α → Id (ForInStep (WktFormatter α)))
    (b : ∀ x g, Keeps g (out (Id.run (body x g)))) : Keeps f (forIn (m := Id) l g body) :=
  h.trans (loop_keeps l body b g)

theorem out_yield {β : Type} (b : β) : out (.yield b) = b := rfl
theorem out_done {β : Type} (b : β) : out (.done b) = b := rfl
theorem out_ite {β : Type} (c : Prop) [Decidable c] (a b : ForInStep β) :
    out (if c then a else b) = if c then out a else out b := by split <;> rfl

theorem Keeps.bind {f : WktFormatter α} {x : Id (WktFormatter α)} {k : WktFormatter α → Id (WktFormatter α)}
    (h : Keeps f x) (b : ∀ g : WktFormatter α, Keeps f g → Keeps f (k g)) : Keeps f (@Bind.bind Id _ _ _ x k) := b _ h

theorem Keeps.afterLoop {β : Type} {f g : WktFormatter α} {l : Array β}
    {body : β → WktFormatter α → Id (ForInStep (WktFormatter α))} {k : WktFormatter α → Id (WktFormatter α)}
    (b : ∀ x g, Keeps g (out (Id.run (body x g)))) (e : ∀ h : WktFormatter α, Keeps g h → Keeps f (k h)) :
    Keeps f (@Bind.bind Id _ _ _ (forIn (m := Id) l g body) k) := e _ (loop_keeps l body b g)

/-- Peels what was written last, down to the start of the function. -/
macro "peel" "[" ls:term,* "]" : tactic => do
  let alts ← ls.getElems.mapM fun l => `(tactic| with_reducible apply $l)
  `(tactic| repeat first
    | with_reducible exact Keeps.refl _
    | with_reducible assumption
    | with_reducible apply Keeps.quoted
    | with_reducible apply Keeps.raw
    | with_reducible apply Keeps.number
    | with_reducible apply Keeps.node
    | with_reducible apply Keeps.unit
    | with_reducible apply Keeps.ite
    | with_reducible apply Keeps.afterLoop
    | with_reducible apply Keeps.bind
    | (simp only [out_yield, out_done])
    | with_reducible refine Keeps.known (by with_reducible assumption) ?_
    | with_reducible apply Keeps.loop
    | (intro _ _; simp only [Id.run, out_ite, out_yield, out_done])
    | intro _ _
    $[| $alts:tactic]*
    | split)

/-- The identifiers of an object: each `ID[...]` or `AUTHORITY[...]` is closed. -/
theorem format_ids (f : WktFormatter α) (l : Array model.Identifier) :
    Keeps f (WktFormatter.format_ids (α := α) f l) := by
  unfold WktFormatter.format_ids
  simp only [Id.run, pure]
  apply Keeps.ite (Keeps.refl f)
  apply Keeps.loop (Keeps.refl f)
  intro x g
  simp only [Id.run, pure]
  repeat' split
  all_goals simp only [out]; peel []

theorem Keeps.ids {f g : WktFormatter α} (h : Keeps f g) (l : Array model.Identifier) :
    Keeps f (WktFormatter.format_ids (α := α) g l) := h.trans (format_ids g l)
/-- `ELLIPSOID[...]` or `SPHEROID[...]` is closed. -/
theorem export_ellipsoid_keeps (e : model.Ellipsoid α) (f : WktFormatter α) : Keeps f (export_ellipsoid (α := α) e f) := by
  unfold export_ellipsoid
  cases esri_alias (α := α) e.identified "ellipsoid" (WktFormatter.start_node (α := α) f
    (if f.wkt2 = true then "ELLIPSOID" else "SPHEROID") (node_from_ids (α := α) e.identified.identifiers)) <;>
    simp only [Id.run, pure] <;> peel [Keeps.ids]

theorem Keeps.ellipsoid {f g : WktFormatter α} (h : Keeps f g) (e : model.Ellipsoid α) :
    Keeps f (export_ellipsoid (α := α) e g) := h.trans (export_ellipsoid_keeps e g)

/-- `ENSEMBLE[...]`, with its members, its ellipsoid and its accuracy, is closed. -/
theorem export_ensemble_keeps (d : model.DatumEnsemble α) (f : WktFormatter α) :
    Keeps f (export_ensemble (α := α) d f) := by
  unfold export_ensemble
  cases d.accuracy_text <;> simp only [Id.run, pure] <;> peel [Keeps.ids, Keeps.ellipsoid]

theorem Keeps.ensemble {f g : WktFormatter α} (h : Keeps f g) (e : model.DatumEnsemble α) :
    Keeps f (export_ensemble (α := α) e g) := h.trans (export_ensemble_keeps e g)

/-! ## Frames -/

/-- `VDATUM[...]`, `VERT_DATUM[...]` and `DYNAMIC[...]` before it are closed. -/
theorem m4_export_vertical_datum (d : model.VerticalReferenceFrame α) (f : WktFormatter α) :
    Keeps f (export_vertical_datum (α := α) d f) := by
  unfold export_vertical_datum
  simp only [Id.run, pure]
  peel [Keeps.ids]

/-- The ensemble of a vertical CRS, as an ensemble or as a datum by the edition: every node is closed. -/
theorem m4_export_vertical_ensemble (d : model.DatumEnsemble α) (f : WktFormatter α) :
    Keeps f (export_vertical_ensemble (α := α) d f) := by
  unfold export_vertical_ensemble
  simp only [Id.run, pure]
  exact Keeps.ite (m4_export_vertical_datum _ f) (export_ensemble_keeps d f)

/-- `DATUM[...]`, with its ellipsoid, `TOWGS84`, its grids and its anchor, is closed, and so is `DYNAMIC[...]` before it. -/
theorem m4_export_geodetic_datum (d : model.GeodeticReferenceFrame α) (f : WktFormatter α) :
    Keeps f (export_geodetic_datum (α := α) d f) := by
  unfold export_geodetic_datum
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets f0 nm j5 j4 j3 j2 j1 t3 f1 t5 f2 j0
  have h5 : ∀ g0 g, Keeps f g0 →
      Keeps (WktFormatter.start_node (α := α) g0 "DATUM" (node_from_ids (α := α) d.identified.identifiers)) g →
      Keeps f (j5 () g) := by
    intro g0 g k hg; exact Keeps.node (hg.ids _) k
  have h4 : ∀ g0 g, Keeps f g0 →
      Keeps (WktFormatter.start_node (α := α) g0 "DATUM" (node_from_ids (α := α) d.identified.identifiers)) g →
      Keeps f (j4 () g) := by
    intro g0 g k hg; simp only [j4]; clear_value j5; repeat' split
    all_goals refine h5 g0 _ k ?_; peel []
  have h3 : ∀ g0 g, Keeps f g0 →
      Keeps (WktFormatter.start_node (α := α) g0 "DATUM" (node_from_ids (α := α) d.identified.identifiers)) g →
      Keeps f (j3 () g) := by
    intro g0 g k hg; simp only [j3]; clear_value j4 j5; repeat' split
    all_goals first | (refine h4 g0 _ k ?_; peel []) | (refine h5 g0 _ k ?_; peel [])
  have h2 : ∀ g0 g, Keeps f g0 →
      Keeps (WktFormatter.start_node (α := α) g0 "DATUM" (node_from_ids (α := α) d.identified.identifiers)) g →
      Keeps f (j2 () g) := by
    intro g0 g k hg; simp only [j2]; clear_value j3; repeat' split
    all_goals refine h3 g0 _ k ?_; peel []
  have h1 : ∀ g0, Keeps f g0 → Keeps f (j1 () g0) := by
    intro g0 k; simp only [j1]; clear_value j2 j3
    repeat' split
    all_goals first
      | (refine h2 g0 _ k ?_; peel [Keeps.ellipsoid])
      | (refine h3 g0 _ k ?_; peel [Keeps.ellipsoid])
  have h0 : ∀ g, Keeps (WktFormatter.start_node (α := α) f "DYNAMIC" .Absent) g → Keeps f (j0 () g) :=
    fun g k => h1 _ (Keeps.node k (Keeps.refl f))
  clear_value j0 j1
  repeat' split
  all_goals first
    | exact h1 _ (Keeps.refl f)
    | (refine h0 _ ?_; simp only [f2, t5, f1, t3, f0]; peel [])

/-- The ensemble written as a datum, where the edition has no ensembles: every node is closed. -/
theorem m4_export_ensemble_as_datum (d : model.DatumEnsemble α) (f : WktFormatter α) :
    Keeps f (export_ensemble_as_datum (α := α) d f) := by
  unfold export_ensemble_as_datum
  simp only [Id.run, pure]
  split
  · exact m4_export_geodetic_datum _ f
  · exact Keeps.refl f

/-- The frame of a geodetic CRS, datum or ensemble: every node is closed. With neither, nothing is written. -/
theorem m4_export_geodetic_anchor (d : Option (model.GeodeticReferenceFrame α)) (e : Option (model.DatumEnsemble α))
    (f : WktFormatter α) :
    Keeps f (export_geodetic_anchor (α := α) d e f) ∧ export_geodetic_anchor (α := α) none none f = f := by
  refine ⟨?_, rfl⟩
  unfold export_geodetic_anchor
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact m4_export_geodetic_datum _ f
    | exact m4_export_ensemble_as_datum _ f
    | exact export_ensemble_keeps _ f
    | exact Keeps.refl f

end ProjModel.M4Frames
