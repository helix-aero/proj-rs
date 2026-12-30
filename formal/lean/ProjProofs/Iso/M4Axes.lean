import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt.s16
import ProjModel.Gen.iso19111.wkt.niche.s05

/-! # The frames and the coordinate systems the WKT writer writes: every node opened is closed

The first part is the one of `M4Nodes`, over the same `Keeps`: two proof files of a lot do not import each other. -/

namespace ProjModel.M4Axes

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
theorem export_unit_keeps (f : WktFormatter α) (u : model.UnitOfMeasure α) (k : Option String) :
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
    Keeps f (WktFormatter.export_unit (α := α) g u k) := h.trans (export_unit_keeps g u k)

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

/-- `AXIS[...]`, with its meridian, its order, its unit, its bounds and their meaning, is closed. -/
theorem m4_export_axis (a : model.Axis α) (n : Int) (b : AxisAbbrev) (f : WktFormatter α) :
    Keeps f (export_axis (α := α) a n b f) := by
  unfold export_axis
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets f0 sa f1 o d4 ge en r3 j8 j7 j6 j5 j4 j3 r2 r1 r0 j2 la d3 j1 j0 c1 t3 c0 d2 d1 d0
  have h8 : ∀ g, Keeps o g → Keeps f (j8 () g) := fun g hg => Keeps.node hg (Keeps.refl f)
  have h7 : ∀ g, Keeps o g → Keeps f (j7 () g) := by
    intro g hg; simp only [j7]; repeat' split
    all_goals refine h8 _ ?_; peel []
  have h6 : ∀ g, Keeps o g → Keeps f (j6 () g) := by
    intro g hg; simp only [j6]; repeat' split
    all_goals refine h7 _ ?_; peel []
  have h5 : ∀ g, Keeps o g → Keeps f (j5 () g) := by
    intro g hg; simp only [j5]; repeat' split
    all_goals first | (refine h6 _ ?_; peel []) | (refine h8 _ ?_; peel [])
  have h4 : ∀ g, Keeps o g → Keeps f (j4 () g) := by
    intro g hg; simp only [j4]; repeat' split
    all_goals refine h5 _ ?_; peel []
  have h3 : ∀ g, Keeps o g → Keeps f (j3 () g) := by
    intro g hg; simp only [j3]; repeat' split
    all_goals refine h4 _ ?_; peel []
  have ho : Keeps o o := Keeps.refl o
  have h2 : ∀ s, Keeps f (j2 () s) := by
    intro s; simp only [j2]
    clear_value j3
    repeat' split
    all_goals refine h3 _ ?_; peel []
  have h0 : ∀ s, Keeps f (j0 () s) := by
    intro s; simp only [j0]; repeat' split
    all_goals exact h2 _
  clear_value j0 t3 c0
  repeat' split
  all_goals exact h0 _

theorem Keeps.axis {f g : WktFormatter α} (h : Keeps f g) (a : model.Axis α) (n : Int) (b : AxisAbbrev) :
    Keeps f (export_axis (α := α) a n b g) := h.trans (m4_export_axis a n b g)

theorem Keeps.wkt2 {f g : WktFormatter α} (h : Keeps f g) : g.wkt2 = f.wkt2 := by
  obtain ⟨s, c, -, rfl⟩ := h; rfl

/-- What is written while a unit rule is on top of the stack keeps the open nodes, once the rule is taken off. -/
theorem Keeps.rule {f g h : WktFormatter α} {b : Bool} (k : Keeps f g)
    (l : Keeps { g with output_unit := g.output_unit.push b } h) :
    Keeps f { h with output_unit := h.output_unit.pop } := by
  obtain ⟨s, c, hc, rfl⟩ := l
  refine k.trans ⟨s, c, hc, ?_⟩
  simp

/-- `CS[...]`, its axes and its unit: every node opened is closed, and the unit rule of the axes is taken off the stack. -/
theorem m4_export_cs (c : model.CoordinateSystem α) (f : WktFormatter α) : Keeps f (export_cs (α := α) c f) := by
  unfold export_cs
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets f0 axes su sa ab j2 j1 j0 t2 f1 t4 f2 t6 f3 t8 f4 t10 f5
  have h1 : ∀ B h : WktFormatter α, Keeps B { h with output_unit := h.output_unit.pop } →
      (B.wkt2 = true → ∀ k, Keeps B k → Keeps f (WktFormatter.end_node (α := α) k)) →
      (B.wkt2 = false → ∀ k, Keeps B k → Keeps f k) → Keeps f (j1 () h) := by
    intro B h k y n
    have e : h.wkt2 = B.wkt2 := k.wkt2
    simp only [j1, j2]
    split
    · rename_i w; exact y (e ▸ w) _ k
    · rename_i w; exact n (e ▸ Bool.eq_false_iff.mpr w) _ k
  have h0 : ∀ B g : WktFormatter α, Keeps B g →
      (B.wkt2 = true → ∀ k, Keeps B k → Keeps f (WktFormatter.end_node (α := α) k)) →
      (B.wkt2 = false → ∀ k, Keeps B k → Keeps f k) → Keeps f (j0 () g) := by
    intro B g k y n
    simp only [j0]
    have l := loop_keeps (axes.mapIdx fun k x => ((k : Int), x)) (fun x s => ForInStep.yield (export_axis (α := α) x.2
      (if s.wkt2 = true ∧ Int.ofNat axes.size > 1 then Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (x.1 + 1)) else 0) ab s))
      (fun x s => (Keeps.refl s).axis _ _ _)
      { g with output_unit := g.output_unit.push (g.wkt2 && (!su || !g.cs_unit_once)) }
    clear_value j1
    split
    · exact h1 B _ (Keeps.rule k (Keeps.unit l _ _)) y n
    · exact h1 B _ (Keeps.rule k l) y n
  have w : f4.wkt2 = f.wkt2 ∧ Keeps f f4 := by
    have : Keeps f f4 := by
      simp only [f4, t8, f3, t6, f2, t4, f1, t2, f0]
      peel []
    exact ⟨this.wkt2, this⟩
  split
  · exact Keeps.refl f
  · split
    · rename_i hw
      have hs : f5.wkt2 = true := by
        obtain ⟨-, c, o, h, -, e⟩ := start_node f4 "" NodeId.Absent
        show (WktFormatter.start_node (α := α) f4 "" NodeId.Absent).wkt2 = true
        rw [e]; exact w.1.trans hw
      exact h0 f5 f5 (Keeps.refl _) (fun _ k hk => Keeps.node hk w.2) (fun h => by rw [hs] at h; cases h)
    · rename_i hw
      exact h0 f f (Keeps.refl f) (fun h => absurd h hw) (fun _ k hk => hk)

/-- The axes of a CRS that is written with them in every edition: the rule for the axes is put back. -/
theorem m4_export_axes (c : model.CoordinateSystem α) (f : WktFormatter α) :
    Keeps f (niche.export_axes (α := α) c f) := by
  obtain ⟨s, d, hd, e⟩ := m4_export_cs c { f with output_axis := .Yes }
  refine ⟨s, d, hd, ?_⟩
  simp only [niche.export_axes, Id.run, pure, e]

end ProjModel.M4Axes
