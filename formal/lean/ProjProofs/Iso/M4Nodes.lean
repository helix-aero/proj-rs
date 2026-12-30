import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt.niche.s05

/-! # The writer of WKT: a node that is opened is closed

Between two states of the writer, `Keeps f g`: `g` has only more text at the end, the same number of open nodes, and
every setting of `f`. -/

namespace ProjModel.M4Nodes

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
theorem m4_add_quoted (f : WktFormatter α) (t : String) :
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
  rw [m4_add_quoted]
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
theorem m4_start_node (f : WktFormatter α) (k : String) (i : NodeId) :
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
theorem m4_node_keeps (f g : WktFormatter α) (k : String) (i : NodeId)
    (h : Keeps (WktFormatter.start_node (α := α) f k i) g) : Keeps f (WktFormatter.end_node (α := α) g) := by
  obtain ⟨⟨s, hs⟩, c, o, b, hc, e⟩ := m4_start_node f k i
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
    Keeps f (WktFormatter.end_node (α := α) h) := a.trans (m4_node_keeps g h k i b)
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
theorem m4_export_unit (f : WktFormatter α) (u : model.UnitOfMeasure α) (k : Option String) :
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
    Keeps f (WktFormatter.export_unit (α := α) g u k) := h.trans (m4_export_unit g u k)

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

/-- `SCOPE`, `AREA`, `BBOX`, `VERTICALEXTENT`, `TIMEEXTENT`: every node of a domain is closed. -/
theorem m4_export_domain (f : WktFormatter α) (d : model.ObjectDomain α) :
    Keeps f (WktFormatter.export_domain (α := α) f d) := by
  unfold WktFormatter.export_domain
  simp only [Id.run, pure]
  rcases d with ⟨scope, area, south, west, north, east, vertical, temporal⟩
  cases area <;> cases south <;> cases west <;> cases north <;> cases east <;> cases vertical <;> cases temporal <;>
    dsimp only <;> peel []

/-- The identifiers of an object: each `ID[...]` or `AUTHORITY[...]` is closed. -/
theorem m4_format_ids (f : WktFormatter α) (l : Array model.Identifier) :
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
    Keeps f (WktFormatter.format_ids (α := α) g l) := h.trans (m4_format_ids g l)
theorem Keeps.domain {f g : WktFormatter α} (h : Keeps f g) (d : model.ObjectDomain α) :
    Keeps f (WktFormatter.export_domain (α := α) g d) := h.trans (m4_export_domain g d)

/-- `USAGE`, the identifiers and `REMARK` at the end of an object: every node is closed. -/
theorem m4_base_usage (f : WktFormatter α) (d : model.Identified α) :
    Keeps f (WktFormatter.base_usage (α := α) f d) := by
  unfold WktFormatter.base_usage
  cases Rs.getO d.domains 0 <;> simp only [Id.run, pure] <;> peel [Keeps.domain, Keeps.ids]

theorem Keeps.usage {f g : WktFormatter α} (h : Keeps f g) (d : model.Identified α) :
    Keeps f (WktFormatter.base_usage (α := α) g d) := h.trans (m4_base_usage g d)

/-- `ANCHOR[...]` is closed. -/
theorem m4_export_anchor (f : WktFormatter α) (d : model.Identified α) :
    Keeps f (niche.export_anchor (α := α) d f) := by
  unfold niche.export_anchor
  cases d.anchor <;> simp only [Id.run, pure] <;> peel []

theorem Keeps.anchor {f g : WktFormatter α} (h : Keeps f g) (d : model.Identified α) :
    Keeps f (niche.export_anchor (α := α) d g) := h.trans (m4_export_anchor g d)

/-- `ELLIPSOID[...]` or `SPHEROID[...]` is closed. -/
theorem m4_export_ellipsoid (e : model.Ellipsoid α) (f : WktFormatter α) : Keeps f (export_ellipsoid (α := α) e f) := by
  unfold export_ellipsoid
  cases esri_alias (α := α) e.identified "ellipsoid" (WktFormatter.start_node (α := α) f
    (if f.wkt2 = true then "ELLIPSOID" else "SPHEROID") (node_from_ids (α := α) e.identified.identifiers)) <;>
    simp only [Id.run, pure] <;> peel [Keeps.ids]

/-- `PRIMEM[...]`, when it is written, is closed. -/
theorem m4_export_prime_meridian (m : model.PrimeMeridian α) (f : WktFormatter α) :
    Keeps f (export_prime_meridian (α := α) m f) := by
  unfold export_prime_meridian
  cases esri_alias (α := α) m.identified "prime_meridian" f <;> simp only [Id.run, pure] <;> peel [Keeps.ids]

/-- `EDATUM[...]` or `LOCAL_DATUM[...]` is closed. -/
theorem m4_export_engineering_datum (d : model.EngineeringDatum α) (f : WktFormatter α) :
    Keeps f (export_engineering_datum (α := α) d f) := by
  unfold export_engineering_datum
  cases model.EngineeringDatum.anchor_definition (α := α) d <;> simp only [Id.run, pure] <;> peel []

/-- `EXTENSION["PROJ4", ...]` is closed. -/
theorem m4_export_extension_proj4 (d : model.Identified α) (f : WktFormatter α) :
    Keeps f (export_extension_proj4 (α := α) d f) := by
  unfold export_extension_proj4
  cases d.extension_proj4 <;> simp only [Id.run, pure] <;> peel []

/-- `PDATUM[...]` is closed. -/
theorem m4_export_parametric_datum (d : niche.ParametricDatum α) (f : WktFormatter α) :
    Keeps f (niche.export_parametric_datum (α := α) d f) := by
  unfold niche.export_parametric_datum
  simp only [Id.run, pure]
  peel [Keeps.anchor]

/-- `TDATUM[...]`, with its calendar and its origin, is closed. -/
theorem m4_export_temporal_datum (d : niche.TemporalDatum α) (f : WktFormatter α) :
    Keeps f (niche.export_temporal_datum (α := α) d f) := by
  unfold niche.export_temporal_datum
  simp only [Id.run, pure]
  peel [Keeps.anchor]

theorem Keeps.ellipsoid {f g : WktFormatter α} (h : Keeps f g) (e : model.Ellipsoid α) :
    Keeps f (export_ellipsoid (α := α) e g) := h.trans (m4_export_ellipsoid e g)

/-- `ENSEMBLE[...]`, with its members, its ellipsoid and its accuracy, is closed. -/
theorem m4_export_ensemble (d : model.DatumEnsemble α) (f : WktFormatter α) :
    Keeps f (export_ensemble (α := α) d f) := by
  unfold export_ensemble
  cases d.accuracy_text <;> simp only [Id.run, pure] <;> peel [Keeps.ids, Keeps.ellipsoid]

/-- The tree has fewer than `n` levels of nodes that hold something. -/
def Shallow : Nat → wkt_import.WktNode → Prop
  | 0, _ => False
  | n + 1, t => ∀ c ∈ t.children, c.children.isEmpty = false → Shallow n c

theorem ingest_deep (n : Nat) : ∀ (f : WktFormatter α) (t : wkt_import.WktNode), Shallow n t →
    Keeps f (WktFormatter.ingest_node.deep (α := α) n f t) := by
  induction n with
  | zero => intro f t h; exact h.elim
  | succ n ih =>
    intro f t h
    show Keeps f (WktFormatter.ingest_node.once (α := α) (WktFormatter.ingest_node.deep (α := α) n) f t)
    unfold WktFormatter.ingest_node.once
    simp only [Id.run, pure]
    refine Keeps.node (k := t.value) (i := .Absent) ?_ (Keeps.refl f)
    refine loop_keeps_mem _ _ (fun c hc g => ?_) _
    simp only [Id.run, out_ite, out_yield]
    by_cases e : (wkt_import.WktNode.children' (α := α) c).isEmpty = true
    · rw [ite_eq_left e]; exact (Keeps.refl g).raw _
    · rw [ite_eq_right e]; exact ih g c (h c hc (Bool.eq_false_iff.mpr e))

attribute [local irreducible] Shallow Rs.loopFuel in
/-- A tree written back node by node: every node it opens is closed, as long as the tree has at most `loopFuel` levels. -/
theorem m4_ingest_node (f : WktFormatter α) (t : wkt_import.WktNode) (h : Shallow (Rs.loopFuel + 1) t) :
    Keeps f (WktFormatter.ingest_node (α := α) f t) := by
  have key : ∀ k, Shallow (k + 1) t →
      Keeps f (WktFormatter.ingest_node.once (α := α) (WktFormatter.ingest_node.deep (α := α) k) f t) :=
    fun k => ingest_deep (k + 1) f t
  exact key Rs.loopFuel h

theorem Keeps.ensemble {f g : WktFormatter α} (h : Keeps f g) (e : model.DatumEnsemble α) :
    Keeps f (export_ensemble (α := α) e g) := h.trans (m4_export_ensemble e g)

/-- The value of an ESRI parameter: a number is written, no node is left open, whatever the parameter found. -/
theorem m4_write_esri_value (c : model.Conversion α) (e w : String) (k : Int) (f : WktFormatter α) :
    Keeps f (write_esri_value (α := α) c e w k f) := by
  unfold write_esri_value
  simp only [Id.run, pure]
  peel []

theorem Keeps.esri {f g : WktFormatter α} (h : Keeps f g) (c : model.Conversion α) (e w : String) (k : Int) :
    Keeps f (write_esri_value (α := α) c e w k g) := h.trans (m4_write_esri_value c e w k g)

/-- The projection and the parameters of an ESRI conversion: each `PARAMETER[...]` is closed. -/
theorem m4_export_esri_method (c : model.Conversion α) (e : esri_parammap.EsriChoice) (f : WktFormatter α) :
    Keeps f (export_esri_method (α := α) c e f) := by
  unfold export_esri_method
  simp only [Id.run, pure]
  peel [Keeps.esri]

/-! ## The writers that may refuse -/

/-- A parameter of a WKT 1 conversion is always written, and closed. -/
theorem m4_write_wkt1_parameter (f : WktFormatter α) (name : String) (x : α) :
    ∃ g, write_wkt1_parameter (α := α) f name x = .ok g ∧ Keeps f g :=
  ⟨_, rfl, by peel []⟩

/-- When a value is accepted, the open nodes are those of before. -/
theorem m4_add_measure (m : model.Measure α) (f g : WktFormatter α) (h : add_measure (α := α) m f = .ok g) :
    Keeps f g := by
  unfold add_measure at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; peel [])
    | cases h

/-- The value of a parameter: when it is accepted, the open nodes are those of before. A boolean is always refused. -/
theorem m4_add_parameter_value (p : model.Parameter α) (f : WktFormatter α) :
    (∀ g, add_parameter_value (α := α) p f = .ok g → Keeps f g) ∧
    ∀ b, p.value = .Boolean b → add_parameter_value (α := α) p f =
      .error (.Format "boolean parameter value not handled") := by
  constructor
  · intro g h
    unfold add_parameter_value at h
    cases hv : p.value with
    | Measure m =>
      simp only [hv] at h
      cases hm : add_measure (α := α) m f with
      | error e => simp [hm, Except.map, bind, Except.bind] at h
      | ok g' =>
        simp only [hm, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact m4_add_measure m f _ hm
    | String t => simp only [hv, pure, Except.pure, Except.ok.injEq] at h; subst h; peel []
    | Filename t => simp only [hv, pure, Except.pure, Except.ok.injEq] at h; subst h; peel []
    | Integer t => simp only [hv, pure, Except.pure, Except.ok.injEq] at h; subst h; peel []
    | Boolean t => simp only [hv] at h; cases h
  · intro b hb
    simp only [add_parameter_value, hb]
    rfl

/-- `PARAMETER[...]` or `PARAMETERFILE[...]`: when it is accepted, it is closed. -/
theorem m4_export_parameter (p : model.Parameter α) (f g : WktFormatter α)
    (h : export_parameter (α := α) p f = .ok g) : Keeps f g := by
  unfold export_parameter at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    have k := (m4_add_parameter_value p _).1 _ hv
    repeat' split at h
    all_goals (simp only [Except.ok.injEq] at h; subst h; peel [])

/-- `METHOD[...]` or `PROJECTION[...]`: when it is accepted, it is closed. -/
theorem m4_export_method (m : model.OperationMethod α) (f g : WktFormatter α)
    (h : export_method (α := α) m f = .ok g) : Keeps f g := by
  unfold export_method at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; peel [])
    | cases h

/-- The interpolation CRS of a transformation: at most one more `PARAMETER[...]`, closed; when the code is there already,
nothing is written. -/
theorem m4_export_interpolation (t : model.Transformation α) (f g : WktFormatter α)
    (h : export_interpolation_parameter (α := α) t f = .ok g) : Keeps f g := by
  unfold export_interpolation_parameter at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; exact Keeps.refl _)
    | (rename_i hv _ _ _; simp only [Except.ok.injEq] at h; subst h; exact m4_export_parameter _ _ _ hv)

end ProjModel.M4Nodes
