import ProjProofs.Iso.M4Nodes
import ProjProofs.Iso.M4Axes
import ProjProofs.Iso.M4Frames
import ProjProofs.Iso.TxWktNode
import ProjModel.Gen.iso19111.wkt.s20
import ProjModel.Gen.iso19111.model.s17
import ProjModel.Gen.iso19111.model.s21
import ProjModel.Gen.iso19111.coordinate_metadata.s21

/-! # The writer of WKT, level by level

`Level n a b c f g`: `g` is `f` with `n` more nodes open, `a` more marks on the identifiers above, `b` more rules on the
identifiers and `c` more rules on the units. Text is added at the end only and the edition and the settings do not change. -/

namespace ProjModel.N4

open ProjModel Gen.iso19111 Gen.iso19111.wkt M4Nodes

variable {α : Type} [Num α]
set_option linter.unusedSectionVars false

/-- `y` is `x` with `k` more elements at the end. -/
def More {β : Type} (k : Nat) (x y : Array β) : Prop := ∃ l : Array β, l.size = k ∧ y = x ++ l

theorem More.refl {β : Type} (x : Array β) : More 0 x x := ⟨#[], rfl, by simp⟩
theorem More.push {β : Type} {k : Nat} {x y : Array β} (h : More k x y) (v : β) : More (k + 1) x (y.push v) := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l.push v, by simp [hl], by simp⟩
theorem More.pop {β : Type} {k : Nat} {x y : Array β} (h : More (k + 1) x y) : More k x y.pop := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l.pop, by simp [hl], ?_⟩
  apply Array.toList_inj.mp
  have : l.toList ≠ [] := by intro e; have := congrArg List.length e; simp [hl] at this
  simp [List.dropLast_append_of_ne_nil this]
theorem More.zero {β : Type} {x y : Array β} (h : More 0 x y) : y = x := by
  obtain ⟨l, hl, rfl⟩ := h
  rw [Array.size_eq_zero_iff.mp hl]; simp

/-- What the user of the writer sets, and the edition: never changed by a writer of a node. -/
def settings (f : WktFormatter α) :=
  (f.convention, f.wkt2, f.keywords_2019, f.esri, f.multi_line, f.strict, f.indent_width, f.id_on_top_only,
    f.output_axis_order, f.omit_greenwich, f.omit_ellipsoid_metre, f.omit_parameter_unit_if_axis, f.force_unit_keyword,
    f.cs_unit_once, f.prime_meridian_degree, f.allow_ellipsoidal_height, f.allow_linunit, f.db)

structure Level (n a b c : Nat) (f g : WktFormatter α) : Prop where
  text : Longer f.result g.result
  indent : g.indent_level = f.indent_level + n
  child : g.stack_has_child.size = f.stack_has_child.size + n
  has_id : More (n + a) f.stack_has_id g.stack_has_id
  empty : More n f.stack_empty g.stack_empty
  ids : More (n + b) f.output_id g.output_id
  units : More c f.output_unit g.output_unit
  same : settings (α := α) g = settings (α := α) f

theorem Level.refl (f : WktFormatter α) : Level 0 0 0 0 f f :=
  ⟨Longer.refl _, by simp, rfl, More.refl _, More.refl _, More.refl _, More.refl _, rfl⟩

theorem Longer.trans' {a b c : String} (h : Longer a b) (k : Longer b c) : Longer a c := by
  obtain ⟨s, rfl⟩ := h; obtain ⟨t, rfl⟩ := k
  exact ⟨s ++ t, by rw [String.append_assoc]⟩

variable {n a b c : Nat} {f g h : WktFormatter α}

/-- What keeps the open nodes keeps the level. -/
theorem Level.keeps (l : Level n a b c f g) (k : Keeps g h) : Level n a b c f h := by
  obtain ⟨s, d, hd, rfl⟩ := k
  exact ⟨Longer.append l.text s, l.indent, hd.trans l.child, l.has_id, l.empty, l.ids, l.units, l.same⟩

/-- What is written at its own level does not move the level of what is around it. -/
theorem Level.inner (l : Level n a b c f g) (k : Level 0 0 0 0 g h) : Level n a b c f h := by
  refine ⟨Longer.trans' l.text k.text, ?_, ?_, ?_, ?_, ?_, ?_, k.same.trans l.same⟩
  · have := k.indent; have := l.indent; omega
  · have := k.child; have := l.child; omega
  · rw [k.has_id.zero]; exact l.has_id
  · rw [k.empty.zero]; exact l.empty
  · rw [k.ids.zero]; exact l.ids
  · rw [k.units.zero]; exact l.units

theorem Level.start (l : Level n a b c f g) (k : String) (i : NodeId) :
    Level (n + 1) a b c f (WktFormatter.start_node (α := α) g k i) := by
  obtain ⟨⟨s, hs⟩, d, o, p, hd, e⟩ := m4_start_node g k i
  rw [hs] at e
  rw [e]
  refine ⟨Longer.append l.text s, ?_, ?_, ?_, l.empty.push _, ?_, l.units, l.same⟩
  · simp only; have := l.indent; omega
  · simp only [Array.size_push]; have := l.child; omega
  · have := l.has_id.push p; rwa [show n + a + 1 = n + 1 + a by omega] at this
  · have := l.ids.push o; rwa [show n + b + 1 = n + 1 + b by omega] at this

theorem Level.finish (l : Level (n + 1) a b c f g) : Level n a b c f (WktFormatter.end_node (α := α) g) := by
  have h1 := l.has_id; rw [show n + 1 + a = n + a + 1 by omega] at h1
  have h2 := l.ids; rw [show n + 1 + b = n + b + 1 by omega] at h2
  unfold WktFormatter.end_node
  simp only [Id.run, pure]
  split
  all_goals
    refine ⟨?_, ?_, ?_, h1.pop, l.empty.pop, h2.pop, l.units, l.same⟩
    · first | exact Longer.push l.text _ | exact l.text
    · simp only; have := l.indent; omega
    · simp only [Array.size_pop]; have := l.child; omega

theorem Level.pushId (l : Level n a b c f g) (v : Bool) :
    Level n a (b + 1) c f { g with output_id := g.output_id.push v } :=
  ⟨l.text, l.indent, l.child, l.has_id, l.empty, l.ids.push v, l.units, l.same⟩
theorem Level.popId (l : Level n a (b + 1) c f g) : Level n a b c f { g with output_id := g.output_id.pop } :=
  ⟨l.text, l.indent, l.child, l.has_id, l.empty, More.pop l.ids, l.units, l.same⟩
theorem Level.pushUnit (l : Level n a b c f g) (v : Bool) :
    Level n a b (c + 1) f { g with output_unit := g.output_unit.push v } :=
  ⟨l.text, l.indent, l.child, l.has_id, l.empty, l.ids, l.units.push v, l.same⟩
theorem Level.popUnit (l : Level n a b (c + 1) f g) : Level n a b c f { g with output_unit := g.output_unit.pop } :=
  ⟨l.text, l.indent, l.child, l.has_id, l.empty, l.ids, l.units.pop, l.same⟩
theorem Level.pushMark (l : Level n a b c f g) (v : Bool) :
    Level n (a + 1) b c f { g with stack_has_id := g.stack_has_id.push v } :=
  ⟨l.text, l.indent, l.child, l.has_id.push v, l.empty, l.ids, l.units, l.same⟩
theorem Level.popMark (l : Level n (a + 1) b c f g) :
    Level n a b c f { g with stack_has_id := g.stack_has_id.pop } :=
  ⟨l.text, l.indent, l.child, More.pop l.has_id, l.empty, l.ids, l.units, l.same⟩

theorem More.setLast {β : Type} {k : Nat} {x y : Array β} (h : More (k + 1) x y) (v : β) :
    More (k + 1) x (Rs.setIdx y (Int.ofNat y.size - 1) v) := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l.setIfInBounds (l.size - 1) v, by simp [hl], ?_⟩
  have e : (Int.ofNat (x ++ l).size - 1).toNat = x.size + (l.size - 1) := by simp; omega
  simp only [Rs.setIdx, e]
  rw [Array.setIfInBounds_append_right (by omega)]
  congr 2; omega

/-- The predicate `P` holds of the result, if there is one. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ g, x = .ok g → P g

variable {ε β γ δ : Type} {P : β → Prop} {Q : γ → Prop}

theorem Ok.pure {x : β} (h : P x) : Ok (ε := ε) P (Pure.pure x) := by rintro _ ⟨⟩; exact h
theorem Ok.ok {x : β} (h : P x) : Ok (ε := ε) P (.ok x) := by rintro _ ⟨⟩; exact h
theorem Ok.error {e : ε} : Ok P (.error e) := by rintro _ ⟨⟩
theorem Ok.throw {e : ε} : Ok P (throw e : Except ε β) := by rintro _ ⟨⟩
theorem Ok.any {x : Except ε β} : Ok (fun _ => True) x := fun _ _ => trivial
theorem Ok.bind {x : Except ε γ} {k : γ → Except ε β} (hx : Ok Q x) (hk : ∀ r, Q r → Ok P (k r)) : Ok P (x >>= k) := by
  intro g e
  cases x with
  | error e' => cases e
  | ok r => exact hk r (hx r rfl) g e
theorem Ok.bindPair {ζ : Type} {x : Except ε (ζ × WktFormatter α)} {k : ζ × WktFormatter α → Except ε β}
    (hx : Ok (fun p => Level 0 0 0 0 g p.2) x) (l : Level n a b c f g)
    (hk : ∀ z r, Level n a b c f r → Ok P (k (z, r))) : Ok P (x >>= k) :=
  Ok.bind hx fun r hr => hk r.1 r.2 (l.inner hr)
theorem Ok.throwBind {e : ε} {k : γ → Except ε β} : Ok P ((MonadExcept.throw e : Except ε γ) >>= k) := by rintro _ ⟨⟩
theorem Ok.bindAny {x : Except ε γ} {k : γ → Except ε β} (hk : ∀ r, Ok P (k r)) : Ok P (x >>= k) :=
  Ok.bind (Q := fun _ => True) Ok.any fun r _ => hk r
theorem Ok.ite {p : Prop} [Decidable p] {x y : Except ε β} (hx : p → Ok P x) (hy : ¬p → Ok P y) :
    Ok P (if p then x else y) := by split <;> rename_i h <;> [exact hx h; exact hy h]
theorem Ok.step {v : γ} {k : γ → Except ε β} (Q : γ → Prop) (hv : Q v) (hk : ∀ t, Q t → Ok P (k t)) :
    Ok P (have t := v; k t) := hk v hv
theorem Ok.stepAny {v : γ} {k : γ → Except ε β} (hk : ∀ t, Ok P (k t)) : Ok P (have t := v; k t) := hk v
theorem Ok.stepLevel {v : WktFormatter α} {k : WktFormatter α → Except ε β} (hv : Level n a b c f v)
    (hk : ∀ t, Level n a b c f t → Ok P (k t)) : Ok P (have t := v; k t) := hk v hv
theorem Ok.stepNode {v : wkt_import.WktNode} {k : wkt_import.WktNode → Except ε β}
    (hv : ∀ g : WktFormatter α, Level 0 0 0 0 g (WktFormatter.ingest_node (α := α) g v))
    (hk : ∀ t, (∀ g : WktFormatter α, Level 0 0 0 0 g (WktFormatter.ingest_node (α := α) g t)) → Ok P (k t)) :
    Ok P (have t := v; k t) := hk v hv
theorem Ok.stepCall {v : Except ε (WktFormatter α)} {k : Except ε (WktFormatter α) → Except ε β}
    (hv : Ok (Level n a b c f) v)
    (hk : ∀ t, Ok (Level n a b c f) t → Ok P (k t)) : Ok P (have t := v; k t) := hk v hv
theorem Ok.bindLevel {x : Except ε (WktFormatter α)} {k : WktFormatter α → Except ε β} (hx : Ok (Level n a b c f) x)
    (hk : ∀ r, Level n a b c f r → Ok P (k r)) : Ok P (x >>= k) := Ok.bind hx hk
/-- The join points of a `do` block: what follows a branch is proved once, for every state of the level of now. -/
theorem Ok.join {v : γ → WktFormatter α → Except ε β} {k : (γ → WktFormatter α → Except ε β) → Except ε β}
    (_ : Level n a b c f g) (hv : ∀ u t, Level n a b c f t → Ok P (v u t))
    (hk : ∀ j : γ → WktFormatter α → Except ε β, (∀ u t, Level n a b c f t → Ok P (j u t)) → Ok P (k j)) :
    Ok P (have j := v; k j) := hk v hv
theorem Ok.joinFlag {v : γ → WktFormatter α → δ → Except ε β} {k : (γ → WktFormatter α → δ → Except ε β) → Except ε β}
    (_ : Level n a b c f g) (hv : ∀ u t s, Level n a b c f t → Ok P (v u t s))
    (hk : ∀ j : γ → WktFormatter α → δ → Except ε β, (∀ u t s, Level n a b c f t → Ok P (j u t s)) → Ok P (k j)) :
    Ok P (have j := v; k j) := hk v hv
theorem Ok.joinThree {ζ : Type} {v : γ → δ → ζ → Except ε β} {k : (γ → δ → ζ → Except ε β) → Except ε β}
    (hv : ∀ u t s, Ok P (v u t s)) (hk : ∀ j : γ → δ → ζ → Except ε β, (∀ u t s, Ok P (j u t s)) → Ok P (k j)) :
    Ok P (have j := v; k j) := hk v hv
theorem Ok.joinAny {v : γ → δ → Except ε β} {k : (γ → δ → Except ε β) → Except ε β} (hv : ∀ u t, Ok P (v u t))
    (hk : ∀ j : γ → δ → Except ε β, (∀ u t, Ok P (j u t)) → Ok P (k j)) : Ok P (have j := v; k j) := hk v hv
theorem Ok.joinUnit {v : γ → Except ε β} {k : (γ → Except ε β) → Except ε β} (hv : ∀ u, Ok P (v u))
    (hk : ∀ j : γ → Except ε β, (∀ u, Ok P (j u)) → Ok P (k j)) : Ok P (have j := v; k j) := hk v hv

/-- A loop: an invariant kept by every turn that is accepted holds at the end. -/
theorem Ok.loop (I : β → Prop) (l : Array γ) (body : γ → β → Except ε (ForInStep β)) {x : β} (hx : I x)
    (hb : ∀ y ∈ l, ∀ s, I s → Ok (fun r => I (out r)) (body y s)) : Ok I (forIn l x body) := by
  rw [← Array.forIn_toList]
  replace hb : ∀ y ∈ l.toList, ∀ s, I s → Ok (fun r => I (out r)) (body y s) :=
    fun y hy => hb y (Array.mem_toList_iff.mp hy)
  generalize l.toList = l at hb ⊢
  induction l generalizing x with
  | nil => exact Ok.pure hx
  | cons y l ih =>
    rw [List.forIn_cons]
    refine Ok.bind (hb y (by simp) x hx) fun r hr => ?_
    cases r with
    | done s => exact Ok.pure hr
    | yield s => exact ih hr fun z hz => hb z (by simp [hz])

theorem Ok.map {x : Except ε γ} {k : γ → β} (hx : Ok (fun r => P (k r)) x) : Ok P (Except.map k x) := by
  intro g e
  cases x with
  | error e' => cases e
  | ok r => cases e; exact hx r rfl

theorem Ok.inner {x : Except ε (WktFormatter α)} (hx : Ok (Level 0 0 0 0 g) x) (l : Level n a b c f g) :
    Ok (Level n a b c f) x := fun r e => l.inner (hx r e)
theorem Ok.kept {x : Except ε (WktFormatter α)} (hx : ∀ r, x = .ok r → Keeps g r) (l : Level n a b c f g) :
    Ok (Level n a b c f) x := fun r e => l.keeps (hx r e)

theorem Level.quoted (l : Level n a b c f g) (t : String) : Level n a b c f (WktFormatter.add_quoted (α := α) g t) :=
  l.keeps (add_quoted_keeps g t)
theorem Level.raw (l : Level n a b c f g) (t : String) : Level n a b c f (WktFormatter.add_raw (α := α) g t) :=
  l.keeps (add_raw_keeps g t)
theorem Level.number (l : Level n a b c f g) (t : α) : Level n a b c f (WktFormatter.add_number (α := α) g t) :=
  l.keeps (add_number_keeps g t)
theorem Level.unit (l : Level n a b c f g) (u : model.UnitOfMeasure α) (k : Option String) :
    Level n a b c f (WktFormatter.export_unit (α := α) g u k) := l.keeps (m4_export_unit g u k)
theorem Level.identifiers (l : Level n a b c f g) (t : Array model.Identifier) :
    Level n a b c f (WktFormatter.format_ids (α := α) g t) := l.keeps (m4_format_ids g t)
theorem Level.usage (l : Level n a b c f g) (t : model.Identified α) :
    Level n a b c f (WktFormatter.base_usage (α := α) g t) := l.keeps (m4_base_usage g t)
theorem Level.meridian (l : Level n a b c f g) (t : model.PrimeMeridian α) :
    Level n a b c f (export_prime_meridian (α := α) t g) := l.keeps (m4_export_prime_meridian t g)
theorem Level.proj4 (l : Level n a b c f g) (t : model.Identified α) :
    Level n a b c f (export_extension_proj4 (α := α) t g) := l.keeps (m4_export_extension_proj4 t g)
theorem Level.engineering (l : Level n a b c f g) (t : model.EngineeringDatum α) :
    Level n a b c f (export_engineering_datum (α := α) t g) := l.keeps (m4_export_engineering_datum t g)
theorem Level.temporal (l : Level n a b c f g) (t : niche.TemporalDatum α) :
    Level n a b c f (niche.export_temporal_datum (α := α) t g) := l.keeps (m4_export_temporal_datum t g)
theorem Level.parametric (l : Level n a b c f g) (t : niche.ParametricDatum α) :
    Level n a b c f (niche.export_parametric_datum (α := α) t g) := l.keeps (m4_export_parametric_datum t g)
theorem Level.esri (l : Level n a b c f g) (t : model.Conversion α) (e : esri_parammap.EsriChoice) :
    Level n a b c f (export_esri_method (α := α) t e g) := l.keeps (m4_export_esri_method t e g)
theorem Level.cs (l : Level n a b c f g) (t : model.CoordinateSystem α) :
    Level n a b c f (export_cs (α := α) t g) := l.keeps (M4Axes.m4_export_cs t g)
theorem Level.axes (l : Level n a b c f g) (t : model.CoordinateSystem α) :
    Level n a b c f (niche.export_axes (α := α) t g) := l.keeps (M4Axes.m4_export_axes t g)
theorem Level.vertical (l : Level n a b c f g) (t : model.VerticalReferenceFrame α) :
    Level n a b c f (export_vertical_datum (α := α) t g) := l.keeps (M4Frames.m4_export_vertical_datum t g)
theorem Level.verticalEnsemble (l : Level n a b c f g) (t : model.DatumEnsemble α) :
    Level n a b c f (export_vertical_ensemble (α := α) t g) := l.keeps (M4Frames.m4_export_vertical_ensemble t g)
theorem Level.datum (l : Level n a b c f g) (t : model.GeodeticReferenceFrame α) :
    Level n a b c f (export_geodetic_datum (α := α) t g) := l.keeps (M4Frames.m4_export_geodetic_datum t g)
theorem Level.ensemble (l : Level n a b c f g) (t : model.DatumEnsemble α) :
    Level n a b c f (export_ensemble_as_datum (α := α) t g) := l.keeps (M4Frames.m4_export_ensemble_as_datum t g)
theorem Level.anchor (l : Level n a b c f g) (d : Option (model.GeodeticReferenceFrame α))
    (e : Option (model.DatumEnsemble α)) : Level n a b c f (export_geodetic_anchor (α := α) d e g) :=
  l.keeps (M4Frames.m4_export_geodetic_anchor d e g).1

theorem Level.base (l : Level n a b c f g) (t : model.GeodeticCRS α) :
    Level n a b c f (export_base_datum (α := α) t g) := l.anchor _ _

theorem Level.cleared (l : Level (n + 1) a b c f g) :
    Level (n + 1) a b c f (WktFormatter.simul_cur_node_has_id_cleared (α := α) g) := by
  unfold WktFormatter.simul_cur_node_has_id_cleared
  simp only [Id.run, pure]
  split
  · refine ⟨l.text, l.indent, l.child, ?_, l.empty, l.ids, l.units, l.same⟩
    have h := l.has_id
    rw [show n + 1 + a = n + a + 1 by omega] at h ⊢
    exact h.setLast false
  · exact l

theorem n4_esri_datum (t : model.VerticalReferenceFrame α) (f : WktFormatter α) :
    Level 0 0 0 0 f (export_esri_type_2002_datum (α := α) t f).2 := by
  unfold export_esri_type_2002_datum
  dsimp only [Id.run, pure]
  repeat' split
  all_goals first | exact Level.refl f | exact (Level.refl f).datum _

theorem n4_esri_datum_by_name (t : model.VerticalReferenceFrame α) (f : WktFormatter α) :
    Level 0 0 0 0 f (export_esri_type_2002_by_name (α := α) t f).2 := by
  unfold export_esri_type_2002_by_name
  dsimp only [Id.run, pure]
  repeat' split
  all_goals first | exact Level.refl f | exact (Level.refl f).datum _

/-- What the level is made of. -/
def parts (f : WktFormatter α) :=
  (f.result, f.indent_level, f.stack_has_child, f.stack_has_id, f.stack_empty, f.output_id, f.output_unit,
    settings (α := α) f)

theorem Level.set (l : Level n a b c f g) (e : parts (α := α) h = parts (α := α) g) : Level n a b c f h := by
  simp only [parts, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  exact ⟨e1 ▸ l.text, e2 ▸ l.indent, e3 ▸ l.child, e4 ▸ l.has_id, e5 ▸ l.empty, e6 ▸ l.ids, e7 ▸ l.units, e8 ▸ l.same⟩

/-- What a writer that gives its text back leaves: the text is taken out, and every node it opened is closed. -/
def Written (f : WktFormatter α) (p : String × WktFormatter α) : Prop :=
  p.2.result = "" ∧ Level 0 0 0 0 f { p.2 with result := p.1 }

/-- In plain words: the text is only added to, and the writer has the open nodes, the marks and the settings of before. -/
theorem written_iff (f : WktFormatter α) (s : String) (g : WktFormatter α) :
    Written f (s, g) ↔ g.result = "" ∧ (∃ t, s = f.result ++ t) ∧ g.indent_level = f.indent_level ∧
      g.stack_has_child.size = f.stack_has_child.size ∧ g.stack_has_id = f.stack_has_id ∧
      g.stack_empty = f.stack_empty ∧ g.output_id = f.output_id ∧ g.output_unit = f.output_unit ∧
      settings (α := α) g = settings (α := α) f := by
  constructor
  · rintro ⟨h, l⟩
    exact ⟨h, l.text, by simpa using l.indent, l.child, l.has_id.zero, l.empty.zero, l.ids.zero, l.units.zero, l.same⟩
  · rintro ⟨h, t, i, c, m, e, o, u, k⟩
    refine ⟨h, t, by simpa using i, c, ?_, ?_, ?_, ?_, k⟩
    · show More 0 _ g.stack_has_id; rw [m]; exact More.refl _
    · show More 0 _ g.stack_empty; rw [e]; exact More.refl _
    · show More 0 _ g.output_id; rw [o]; exact More.refl _
    · show More 0 _ g.output_unit; rw [u]; exact More.refl _

theorem written_of {f g : WktFormatter α} (l : Level 0 0 0 0 f g) : Written f (g.result, { g with result := default }) :=
  ⟨rfl, l.set rfl⟩

open Lean Elab Tactic Meta in
/-- Closes a goal on the level of one step, by the function called. -/
elab "level" : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData.headBeta
  unless t.isAppOf ``ProjModel.N4.Level do throwError "not a level"
  let v := t.appArg!.consumeMData
  let use (l : Name) : TacticM Unit := do
    evalTactic (← `(tactic| with_reducible exact $(mkIdent l) (by assumption) ..))
  match v.getAppFn.constName? with
  | some ``WktFormatter.add_quoted => use ``Level.quoted
  | some ``WktFormatter.start_node => use ``Level.start
  | some ``WktFormatter.end_node => use ``Level.finish
  | some ``WktFormatter.add_number => use ``Level.number
  | some ``WktFormatter.add_raw => use ``Level.raw
  | some ``WktFormatter.export_unit => use ``Level.unit
  | some ``WktFormatter.base_usage => use ``Level.usage
  | some ``WktFormatter.format_ids => use ``Level.identifiers
  | some ``WktFormatter.simul_cur_node_has_id_cleared => use ``Level.cleared
  | some ``export_cs => use ``Level.cs
  | some ``niche.export_axes => use ``Level.axes
  | some ``export_prime_meridian => use ``Level.meridian
  | some ``export_geodetic_anchor => use ``Level.anchor
  | some ``export_base_datum => use ``Level.base
  | some ``export_geodetic_datum => use ``Level.datum
  | some ``export_ensemble_as_datum => use ``Level.ensemble
  | some ``export_vertical_datum => use ``Level.vertical
  | some ``export_vertical_ensemble => use ``Level.verticalEnsemble
  | some ``export_extension_proj4 => use ``Level.proj4
  | some ``export_engineering_datum => use ``Level.engineering
  | some ``niche.export_temporal_datum => use ``Level.temporal
  | some ``niche.export_parametric_datum => use ``Level.parametric
  | some ``export_esri_method => use ``Level.esri
  | some ``WktFormatter.ingest_node =>
    evalTactic (← `(tactic| (rename_i h; with_reducible exact Level.inner (by assumption) (h _))))
  | some ``WktFormatter.mk => evalTactic (← `(tactic| first
      | with_reducible exact Level.popId (by assumption)
      | with_reducible exact Level.pushId (by assumption) _
      | with_reducible exact Level.popUnit (by assumption)
      | with_reducible exact Level.pushUnit (by assumption) _
      | with_reducible exact Level.popMark (by assumption)
      | with_reducible exact Level.pushMark (by assumption) _
      | exact Level.set (by with_reducible assumption) (by rfl)))
  | _ => evalTactic (← `(tactic| first
      | with_reducible assumption
      | with_reducible exact Level.inner (by assumption) (n4_esri_datum_by_name _ _)))

open Lean Elab Tactic Meta in
/-- The function a known fact is about. -/
partial def subject (t : Expr) : Option Name :=
  let t := t.consumeMData
  if t.isAppOf ``ProjModel.N4.Ok then t.appArg!.getAppFn.constName?
  else if t.isAppOf ``ProjModel.N4.Level then
    if t.appArg!.isProj then t.appArg!.projExpr!.getAppFn.constName? else t.appArg!.appArg!.getAppFn.constName?
  else match t with
    | .forallE _ d b _ => if d.isAppOf ``Eq then d.appFn!.appArg!.getAppFn.constName? else subject b
    | _ => none

open Lean Elab Tactic Meta in
/-- The fact, among those given, about the function called by `x`. -/
def factFor (ls : Array (TSyntax `term)) (x : Expr) : TacticM (TSyntax `term) := withMainContext do
  let some c := x.consumeMData.getAppFn.constName? | throwError "no function called"
  for l in ls do
    let t ← withoutModifyingState (do instantiateMVars (← inferType (← Term.elabTerm l none)))
    if subject t == some c then return l
  throwError "nothing is known of {c}"

open Lean Elab Tactic Meta in
/-- One step of a writer that may refuse, chosen by the shape of the program. The terms given are what is known of the
writers called. -/
elab "walk1" "[" ls:term,* "]" : tactic => withMainContext do
  let ls := ls.getElems
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOfArity ``ProjModel.N4.Ok 4 do throwError "not a result"
  let e := t.appArg!.consumeMData
  let call (x : Expr) : TacticM (TSyntax `tactic) := do
    let l ← factFor ls x
    `(tactic| first | exact Ok.inner $l (by with_reducible assumption) | exact Ok.kept $l (by with_reducible assumption))
  let isF (t : Expr) := t.consumeMData.isAppOf ``WktFormatter
  let isE (t : Expr) := t.consumeMData.isAppOf ``Except && isF t.consumeMData.appArg!
  match e with
  | .letE x ty v b _ =>
    if v.consumeMData.isAppOf ``WktFormatter.result then
      evalTactic (← `(tactic| exact Ok.pure (written_of (by with_reducible assumption))))
      return
    let w ← Term.exprToSyntax v
    let q ← Term.exprToSyntax (.lam x ty b .default)
    if ty.consumeMData.isConstOf ``wkt_import.WktNode then
      evalTactic (← `(tactic| (refine Ok.stepNode (v := $w) (k := $q) (by with_reducible assumption) ?_; intro _ _)))
    else if isF ty then evalTactic (← `(tactic| (refine Ok.stepLevel (v := $w) (k := $q) (by level) ?_; intro _ _)))
    else if isE ty then
      evalTactic (← `(tactic| (refine Ok.stepCall (v := $w) (k := $q) (by $(← call v):tactic) ?_; intro _ _)))
    else match ty.consumeMData with
      | .forallE _ _ (.forallE _ d (.forallE _ _ _ _) _) _ =>
        if isF d then
          evalTactic (← `(tactic|
            (refine Ok.joinFlag (v := $w) (k := $q) (by with_reducible assumption) ?_ ?_ <;> [intro _ _ _ _; intro _ _])))
        else evalTactic (← `(tactic| (refine Ok.joinThree (v := $w) (k := $q) ?_ ?_ <;> [intro _ _ _; intro _ _])))
      | .forallE _ _ (.forallE _ d r _) _ =>
        if r.consumeMData.isAppOf ``Except then
          if isF d then
            evalTactic (← `(tactic| (refine Ok.join (v := $w) (k := $q) (by with_reducible assumption) ?_ ?_ <;> [intro _ _ _; intro _ _])))
          else evalTactic (← `(tactic| (refine Ok.joinAny (v := $w) (k := $q) ?_ ?_ <;> [intro _ _; intro _ _])))
        else evalTactic (← `(tactic| (refine Ok.stepAny (v := $w) (k := $q) ?_; intro _)))
      | .forallE _ _ r _ =>
        if r.consumeMData.isAppOf ``Except then
          evalTactic (← `(tactic| (refine Ok.joinUnit (v := $w) (k := $q) ?_ ?_ <;> [intro _; intro _ _])))
        else evalTactic (← `(tactic| (refine Ok.stepAny (v := $w) (k := $q) ?_; intro _)))
      | _ => evalTactic (← `(tactic| (refine Ok.stepAny (v := $w) (k := $q) ?_; intro _)))
  | _ =>
    let h := e.getAppFn
    if h.isFVar then
      for d in (← getLCtx) do
        let b := d.type.getForallBody
        if d.type.isForall && b.isAppOf ``ProjModel.N4.Ok && b.appArg!.getAppFn == h then
          let j ← Term.exprToSyntax d.toExpr
          evalTactic (← `(tactic| first | exact $j _ _ (by with_reducible assumption) | exact $j _ _ _ (by with_reducible assumption) | exact $j _ _ | exact $j _ | exact $j _ _ _))
          return
      throwError "no join point"
    else if e.isAppOf ``Pure.pure then evalTactic (← `(tactic| (refine Ok.pure ?_; first | level | (dsimp only [out]; level))))
    else if e.isAppOf ``MonadExcept.throw || e.isAppOf ``throwThe then evalTactic (← `(tactic| exact Ok.throw))
    else if e.isAppOf ``ite then evalTactic (← `(tactic| (refine Ok.ite ?_ ?_ <;> intro _)))
    else if e.isAppOf ``Bind.bind then
      let x := e.appFn!.appArg!
      if x.isAppOf ``MonadExcept.throw then evalTactic (← `(tactic| exact Ok.throwBind))
      else if x.isAppOf ``ForIn.forIn && isE (← inferType x) then
        evalTactic (← `(tactic| (refine Ok.bind (Ok.loop (Level _ _ _ _ _) _ _ (by with_reducible assumption) ?_) ?_ <;> [intro _ _ _ _; intro _ _])))
      else if isE (← inferType x) then
        evalTactic (← `(tactic| (refine Ok.bindLevel (by $(← call x):tactic) ?_; intro _ _)))
      else
        let ty := (← whnfR (← inferType x)).appArg!
        if x.isAppOf ``ForIn.forIn && ty.isAppOfArity ``Prod 2 && isF ty.appFn!.appArg! then
          evalTactic (← `(tactic|
            (refine Ok.bind (Ok.loop (fun s => Level _ _ _ _ _ (Prod.fst s)) _ _ (by dsimp only; with_reducible assumption) ?_) ?_
              <;> [intro _ _ _ _; intro _ _])))
          return
        if ty.isAppOfArity ``Prod 2 && isF ty.appArg! then
          evalTactic (← `(tactic| (refine Ok.bindPair $(← factFor ls x) (by with_reducible assumption) ?_;
                                    intro _ _ _; dsimp -zeta only)))
        else if ty.isConstOf ``wkt_import.WktNode then
          evalTactic (← `(tactic| (refine Ok.bind (Q := fun t => ∀ g, Level 0 0 0 0 g (WktFormatter.ingest_node g t))
                                    $(← factFor ls x) ?_; intro _ _)))
        else evalTactic (← `(tactic| (refine Ok.bindAny ?_; intro _)))
    else
      if let some m ← matchMatcherApp? e then
        if m.discrs.size == 1 then
          let d := m.discrs[0]!
          let ty := (← whnfR (← inferType d))
          if ty.isAppOfArity ``Prod 2 && isF ty.appArg! then
            let w ← Term.exprToSyntax d
            let l ← factFor ls d
            evalTactic (← `(tactic| (
              have z := Level.inner (h := Prod.snd $w) (by with_reducible assumption) $l
              revert z
              generalize $w = p
              rcases p with ⟨_, _⟩
              intro z
              dsimp -zeta only at z ⊢)))
            return
      evalTactic (← `(tactic| (split <;> try (rename_i h; replace h := (h : Ok _ (Except.ok _)) _ rfl))))

open Lean Elab Tactic Meta in
/-- A join point reached at the level of the fact given, not at the one of now. -/
elab "walkjoin" l:term : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let .letE x ty v b _ := t.appArg!.consumeMData | throwError "no join point"
  let w ← Term.exprToSyntax v
  let q ← Term.exprToSyntax (.lam x ty b .default)
  evalTactic (← `(tactic| (refine Ok.join (v := $w) (k := $q) $l ?_ ?_ <;> [intro _ _ _; intro _ _])))

macro "walk" "[" ls:term,* "]" : tactic => `(tactic| repeat' (walk1 [$ls,*]))

theorem n4_export_spherical (d : model.Identified α) (t : Option (model.GeodeticReferenceFrame α))
    (e : Option (model.DatumEnsemble α)) (s : model.SphericalCS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (export_spherical (α := α) d t e s f) := by
  unfold export_spherical
  have l := Level.refl f
  walk [Ok.any]

theorem n4_export_vertical (t : model.VerticalCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (export_vertical (α := α) t f) := by
  unfold export_vertical
  have l := Level.refl f
  walk [n4_esri_datum _ _, n4_esri_datum_by_name _ _]

theorem n4_export_geocentric (t : model.GeocentricCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (export_geocentric (α := α) t f) := by
  unfold export_geocentric
  have l := Level.refl f
  walk [Ok.any]

theorem n4_export_engineering (t : model.EngineeringCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (export_engineering (α := α) t f) := by
  unfold export_engineering
  have l := Level.refl f
  walk [Ok.any]

theorem n4_export_temporal (t : niche.TemporalCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (niche.export_temporal (α := α) t f) := by
  unfold niche.export_temporal
  have l := Level.refl f
  walk [Ok.any]

theorem n4_export_parametric (t : niche.ParametricCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (niche.export_parametric (α := α) t f) := by
  unfold niche.export_parametric
  have l := Level.refl f
  walk [Ok.any]

theorem n4_export_base_node (t : model.Crs α) (k : String) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (niche.export_base_node (α := α) t k f) := by
  unfold niche.export_base_node
  have l := Level.refl f
  walk [Ok.any]

theorem n4_export_interpolation_code (t : model.Conversion α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (export_interpolation_code (α := α) t f) := by
  unfold export_interpolation_code
  have l := Level.refl f
  walk [m4_export_parameter _ _]

/-! ## Conversions -/

/-- What is known of the two writers of a conversion, which call each other. -/
structure GoodConversion (r : export_conversion.Cycle α) : Prop where
  any : ∀ t f b o, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_conversion t f b o)
  wkt1 : ∀ t f b o, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_conversion_wkt1 t f b o)

theorem conversion_once (r : Unit → export_conversion.Cycle α) (R : GoodConversion (r ())) (t : model.Conversion α)
    (f : WktFormatter α) (b : BaseShape) (o : Option (OwnerCrs α)) :
    Ok (Level 0 0 0 0 f) (export_conversion.once (α := α) r t f b o) := by
  unfold export_conversion.once
  have l := Level.refl f
  walk [R.wkt1 _ _ _ _, m4_export_method _ _, n4_export_interpolation_code _ _, m4_export_parameter _ _]

theorem write_keeps (f : WktFormatter α) (s : String) (x : α) (g : WktFormatter α)
    (e : write_wkt1_parameter (α := α) f s x = .ok g) : Keeps f g := by
  obtain ⟨g', h, k⟩ := m4_write_wkt1_parameter f s x
  rw [h] at e; cases e; exact k

theorem conversion_wkt1_once (r : Unit → export_conversion.Cycle α) (R : GoodConversion (r ())) (t : model.Conversion α)
    (f : WktFormatter α) (b : BaseShape) (o : Option (OwnerCrs α)) :
    Ok (Level 0 0 0 0 f) (export_conversion_wkt1.once (α := α) r t f b o) := by
  unfold export_conversion_wkt1.once
  have l := Level.refl f
  walk [R.any _ _ _ _, (m4_add_parameter_value _ _).1, write_keeps _ _ _]

theorem conversion_deep (n : Nat) : GoodConversion (export_conversion.deep (α := α) n ()) := by
  induction n with
  | zero => constructor <;> intro _ _ _ _ _ e <;> cases e
  | succ n ih => exact ⟨fun t f b o => conversion_once _ ih t f b o, fun t f b o => conversion_wkt1_once _ ih t f b o⟩

theorem n4_export_conversion (t : model.Conversion α) (f : WktFormatter α) (b : BaseShape) (o : Option (OwnerCrs α)) :
    Ok (Level 0 0 0 0 f) (export_conversion (α := α) t f b o) := conversion_once _ (conversion_deep _) t f b o

theorem n4_export_conversion_wkt1 (t : model.Conversion α) (f : WktFormatter α) (b : BaseShape)
    (o : Option (OwnerCrs α)) : Ok (Level 0 0 0 0 f) (export_conversion_wkt1 (α := α) t f b o) :=
  conversion_wkt1_once _ (conversion_deep _) t f b o

theorem n4_export_deriving_conversion (t : model.Conversion α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (niche.export_deriving_conversion (α := α) t f) := by
  unfold niche.export_deriving_conversion
  have l := Level.refl f
  walk [n4_export_conversion _ _ _ _]

theorem n4_export_projected_conversion (t : model.ProjectedCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (niche.export_projected_conversion (α := α) t f) := by
  unfold niche.export_projected_conversion
  have l := Level.refl f
  walk [n4_export_conversion _ _ _ _]

theorem n4_export_derived (t : niche.DerivedCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (niche.export_derived (α := α) t f) := by
  unfold niche.export_derived
  have l := Level.refl f
  walk [n4_export_vertical _ _, n4_export_base_node _ _ _, n4_export_deriving_conversion _ _]

set_option maxHeartbeats 1000000 in
theorem n4_export_derived_projected (t : model.DerivedProjectedCRS α) (f : WktFormatter α) :
    Ok (Level 0 0 0 0 f) (niche.export_derived_projected (α := α) t f) := by
  unfold niche.export_derived_projected
  have l := Level.refl f
  walk [n4_export_projected_conversion _ _, n4_export_deriving_conversion _ _]

/-- A tree with few levels, in the words of the two files that speak of it. -/
theorem shallow_of_within (n : Nat) : ∀ t : wkt_import.WktNode, TxWktNode.Within n t → Shallow n t := by
  induction n with
  | zero => intro t h; exact h.elim
  | succ n ih => intro t h c hc _; exact ih c (h c (Array.mem_toList_iff.mpr hc))

theorem shallow_more (n : Nat) : ∀ (k : Nat) (t : wkt_import.WktNode), Shallow n t → Shallow (n + k) t := by
  induction n with
  | zero => intro k t h; exact h.elim
  | succ n ih =>
    intro k t h
    rw [show n + 1 + k = n + k + 1 by omega]
    exact fun c hc e => ih k c (h c hc e)

attribute [local irreducible] Shallow Rs.loopFuel in
/-- A text that is read has few enough levels to be written again: every node of the copy is closed. -/
theorem read_level (T : String) : Ok (fun t => ∀ g : WktFormatter ℝ, Level 0 0 0 0 g (WktFormatter.ingest_node (α := ℝ) g t))
    (wkt_import.WktNode.create_from (α := ℝ) T) := by
  intro t e g
  refine (Level.refl g).keeps (m4_ingest_node g t ?_)
  have h := shallow_more 16 (Rs.loopFuel + 1 - 16) t (shallow_of_within 16 t (TxWktNode.tx_read_depth T t e))
  have k : 16 + (Rs.loopFuel + 1 - 16) = Rs.loopFuel + 1 := by
    have : 16 ≤ Rs.loopFuel := by unfold Rs.loopFuel; norm_num
    omega
  exact k ▸ h

/-! ## The writers that call each other -/

/-- What is known of them. -/
structure Good (r : export_bound.Cycle ℝ) : Prop where
  bound : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_bound t f)
  compound : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_compound t f)
  concatenated : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_concatenated t f)
  body : ∀ t a b f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_concatenated_body t a b f)
  crs : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_crs t f)
  height : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_ellipsoidal_height_compound t f)
  vertcs : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_esri_geographic_3d_as_vertcs t f)
  esri3d : ∀ t f, Ok (fun p => Level 0 0 0 0 f p.2) (r.iso19111_wkt_export_esri_projected_3d t f)
  geographic : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_geographic t f)
  nonconformant : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_nonconformant_geographic t f)
  nonconformantProjected : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_nonconformant_projected t f)
  operation : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_operation t f)
  popular : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_popular_visualisation_projected t f)
  projected : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_projected t f)
  projectedHeight : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_projected_ellipsoidal_height t f)
  ends : ∀ s t u f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_source_and_target s t u f)
  transformation : ∀ t f, Ok (Level 0 0 0 0 f) (r.iso19111_wkt_export_transformation t f)

section
variable (r : Unit → export_bound.Cycle ℝ) (R : Good (r ())) (f : WktFormatter ℝ)
include R

theorem bound_once (t : model.BoundCRS ℝ) : Ok (Level 0 0 0 0 f) (export_bound.once (α := ℝ) r t f) := by
  unfold export_bound.once
  have l := Level.refl f
  walk [R.crs _ _, R.operation _ _]

theorem compound_once (t : model.CompoundCRS ℝ) : Ok (Level 0 0 0 0 f) (export_compound.once (α := ℝ) r t f) := by
  unfold export_compound.once
  have l := Level.refl f
  walk [R.crs _ _]

theorem concatenated_once (t : model.ConcatenatedOperation ℝ) :
    Ok (Level 0 0 0 0 f) (export_concatenated.once (α := ℝ) r t f) := by
  unfold export_concatenated.once
  have l := Level.refl f
  walk [R.transformation _ _, R.body _ _ _ _]

theorem body_once (t : model.ConcatenatedOperation ℝ) (a b : model.Crs ℝ) :
    Ok (Level 0 0 0 0 f) (export_concatenated_body.once (α := ℝ) r t a b f) := by
  unfold export_concatenated_body.once
  have l := Level.refl f
  walk [R.crs _ _, R.operation _ _]

theorem crs_once (t : model.Crs ℝ) : Ok (Level 0 0 0 0 f) (export_crs.once (α := ℝ) r t f) := by
  unfold export_crs.once
  have l := Level.refl f
  walk [R.geographic _ _, R.projected _ _, R.compound _ _, R.bound _ _, n4_export_geocentric _ _,
    n4_export_spherical _ _ _ _ _, n4_export_vertical _ _, n4_export_engineering _ _, n4_export_derived_projected _ _,
    n4_export_temporal _ _, n4_export_parametric _ _, n4_export_derived _ _]

theorem height_once (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_ellipsoidal_height_compound.once (α := ℝ) r t f) := by
  unfold export_ellipsoidal_height_compound.once
  have l := Level.refl f
  walk [R.geographic _ _, n4_export_vertical _ _]

theorem vertcs_once (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_esri_geographic_3d_as_vertcs.once (α := ℝ) r t f) := by
  unfold export_esri_geographic_3d_as_vertcs.once
  have l := Level.refl f
  walk [R.geographic _ _, n4_export_vertical _ _]

theorem esri3d_once (t : model.ProjectedCRS ℝ) :
    Ok (fun p => Level 0 0 0 0 f p.2) (export_esri_projected_3d.once (α := ℝ) r t f) := by
  unfold export_esri_projected_3d.once
  have l := Level.refl f
  walk [R.projected _ _, n4_export_vertical _ _]

set_option maxHeartbeats 1000000 in
theorem geographic_once (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_geographic.once (α := ℝ) r t f) := by
  unfold export_geographic.once
  have l := Level.refl f
  walk [R.nonconformant _ _, R.compound _ _, R.height _ _, R.vertcs _ _]

theorem nonconformant_once (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_nonconformant_geographic.once (α := ℝ) r t f) := by
  unfold export_nonconformant_geographic.once
  have l := Level.refl f
  walk [R.geographic _ _]

theorem nonconformantProjected_once (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_nonconformant_projected.once (α := ℝ) r t f) := by
  unfold export_nonconformant_projected.once
  have l := Level.refl f
  walk [R.geographic _ _, R.projected _ _, n4_export_geocentric _ _, n4_export_spherical _ _ _ _ _]

theorem operation_once (t : model.CoordinateOperation ℝ) :
    Ok (Level 0 0 0 0 f) (export_operation.once (α := ℝ) r t f) := by
  unfold export_operation.once
  have l := Level.refl f
  walk [R.transformation _ _, R.concatenated _ _, n4_export_conversion _ _ _ _]

set_option maxHeartbeats 1000000 in
theorem popular_once (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_popular_visualisation_projected.once (α := ℝ) r t f) := by
  unfold export_popular_visualisation_projected.once
  have l := Level.refl f
  walk [R.geographic _ _, n4_export_geocentric _ _, n4_export_spherical _ _ _ _ _]

theorem projectedHeight_once (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_projected_ellipsoidal_height.once (α := ℝ) r t f) := by
  unfold export_projected_ellipsoidal_height.once
  have l := Level.refl f
  walk [R.projected _ _, n4_export_vertical _ _]

theorem transformation_once (t : model.Transformation ℝ) :
    Ok (Level 0 0 0 0 f) (export_transformation.once (α := ℝ) r t f) := by
  unfold export_transformation.once
  have l := Level.refl f
  walk [R.transformation _ _, R.ends _ _ _ _, R.crs _ _, m4_export_method _ _, m4_export_parameter _ _,
    m4_export_interpolation _ _]

theorem ends_once (s t : Option (model.Crs ℝ)) (u : Int) :
    Ok (Level 0 0 0 0 f) (export_source_and_target.once (α := ℝ) r s t u f) := by
  unfold export_source_and_target.once
  have l := Level.refl f
  iterate 5 walk1 [R.crs _ _]
  · iterate 4 walk1 [R.crs _ _]
    · iterate 3 walk1 [R.crs _ _]
      rename_i b
      cases b <;> simp -zeta only [Bool.false_eq_true, ↓reduceIte]
      · walk [R.crs _ _]
      · walkjoin (Level.pushMark (by with_reducible assumption) false)
        · iterate 2 walk1 [R.crs _ _]
          · walk1 [R.crs _ _]
            walkjoin (Level.popMark (by with_reducible assumption)) <;> walk [R.crs _ _]
          · walk [R.crs _ _]
        · walk [R.crs _ _]
    · walk [R.crs _ _]
  · walk [R.crs _ _]

set_option maxHeartbeats 1000000 in
theorem projected_once (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_projected.once (α := ℝ) r t f) := by
  unfold export_projected.once
  have l := Level.refl f
  walk [read_level _, R.nonconformantProjected _ _, R.compound _ _, R.projectedHeight _ _, R.esri3d _ _, R.popular _ _,
    R.geographic _ _, n4_export_geocentric _ _, n4_export_spherical _ _ _ _ _, n4_export_conversion _ _ _ _]

end

theorem good_deep (n : Nat) : Good (export_bound.deep (α := ℝ) n ()) := by
  induction n with
  | zero => constructor <;> intros <;> intro _ e <;> cases e
  | succ n ih => exact {
      bound := fun t f => bound_once _ ih f t
      compound := fun t f => compound_once _ ih f t
      concatenated := fun t f => concatenated_once _ ih f t
      body := fun t a b f => body_once _ ih f t a b
      crs := fun t f => crs_once _ ih f t
      height := fun t f => height_once _ ih f t
      vertcs := fun t f => vertcs_once _ ih f t
      esri3d := fun t f => esri3d_once _ ih f t
      geographic := fun t f => geographic_once _ ih f t
      nonconformant := fun t f => nonconformant_once _ ih f t
      nonconformantProjected := fun t f => nonconformantProjected_once _ ih f t
      operation := fun t f => operation_once _ ih f t
      popular := fun t f => popular_once _ ih f t
      projected := fun t f => projected_once _ ih f t
      projectedHeight := fun t f => projectedHeight_once _ ih f t
      ends := fun s t u f => ends_once _ ih f s t u
      transformation := fun t f => transformation_once _ ih f t }

section
variable (f : WktFormatter ℝ)

/-- Every CRS that is written, whatever its kind and the edition, closes every node it opened. -/
theorem n4_export_crs (t : model.Crs ℝ) : Ok (Level 0 0 0 0 f) (export_crs (α := ℝ) t f) :=
  crs_once _ (good_deep _) f t
theorem n4_export_bound (t : model.BoundCRS ℝ) : Ok (Level 0 0 0 0 f) (export_bound (α := ℝ) t f) :=
  bound_once _ (good_deep _) f t
theorem n4_export_compound (t : model.CompoundCRS ℝ) : Ok (Level 0 0 0 0 f) (export_compound (α := ℝ) t f) :=
  compound_once _ (good_deep _) f t
theorem n4_export_concatenated (t : model.ConcatenatedOperation ℝ) :
    Ok (Level 0 0 0 0 f) (export_concatenated (α := ℝ) t f) := concatenated_once _ (good_deep _) f t
theorem n4_export_concatenated_body (t : model.ConcatenatedOperation ℝ) (a b : model.Crs ℝ) :
    Ok (Level 0 0 0 0 f) (export_concatenated_body (α := ℝ) t a b f) := body_once _ (good_deep _) f t a b
theorem n4_export_height_compound (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_ellipsoidal_height_compound (α := ℝ) t f) := height_once _ (good_deep _) f t
theorem n4_export_esri_vertcs (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_esri_geographic_3d_as_vertcs (α := ℝ) t f) := vertcs_once _ (good_deep _) f t
theorem n4_export_esri_projected_3d (t : model.ProjectedCRS ℝ) :
    Ok (fun p => Level 0 0 0 0 f p.2) (export_esri_projected_3d (α := ℝ) t f) := esri3d_once _ (good_deep _) f t
theorem n4_export_geographic (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_geographic (α := ℝ) t f) := geographic_once _ (good_deep _) f t
theorem n4_export_nonconformant_geographic (t : model.GeographicCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_nonconformant_geographic (α := ℝ) t f) := nonconformant_once _ (good_deep _) f t
theorem n4_export_nonconformant_projected (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_nonconformant_projected (α := ℝ) t f) := nonconformantProjected_once _ (good_deep _) f t
theorem n4_export_operation (t : model.CoordinateOperation ℝ) :
    Ok (Level 0 0 0 0 f) (export_operation (α := ℝ) t f) := operation_once _ (good_deep _) f t
theorem n4_export_popular (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_popular_visualisation_projected (α := ℝ) t f) := popular_once _ (good_deep _) f t
theorem n4_export_projected (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_projected (α := ℝ) t f) := projected_once _ (good_deep _) f t
theorem n4_export_projected_height (t : model.ProjectedCRS ℝ) :
    Ok (Level 0 0 0 0 f) (export_projected_ellipsoidal_height (α := ℝ) t f) := projectedHeight_once _ (good_deep _) f t
theorem n4_export_source_and_target (s t : Option (model.Crs ℝ)) (u : Int) :
    Ok (Level 0 0 0 0 f) (export_source_and_target (α := ℝ) s t u f) := ends_once _ (good_deep _) f s t u
theorem n4_export_transformation (t : model.Transformation ℝ) :
    Ok (Level 0 0 0 0 f) (export_transformation (α := ℝ) t f) := transformation_once _ (good_deep _) f t

theorem n4_crs_to_wkt (t : model.Crs ℝ) : Ok (Written f) (model.Crs.export_to_wkt (α := ℝ) t f) :=
  Ok.bind (n4_export_crs f t) fun _ l => Ok.pure (written_of l)
theorem n4_concatenated_to_wkt (t : model.ConcatenatedOperation ℝ) :
    Ok (Written f) (model.ConcatenatedOperation.export_to_wkt (α := ℝ) t f) :=
  Ok.bind (n4_export_concatenated f t) fun _ l => Ok.pure (written_of l)
theorem n4_operation_to_wkt (t : model.CoordinateOperation ℝ) :
    Ok (Written f) (model.CoordinateOperation.export_to_wkt (α := ℝ) t f) :=
  Ok.bind (n4_export_operation f t) fun _ l => Ok.pure (written_of l)
theorem n4_transformation_to_wkt (t : model.Transformation ℝ) :
    Ok (Written f) (model.Transformation.export_to_wkt (α := ℝ) t f) :=
  Ok.bind (n4_export_transformation f t) fun _ l => Ok.pure (written_of l)
theorem n4_conversion_to_wkt (t : model.Conversion ℝ) : Ok (Written f) (model.Conversion.export_to_wkt (α := ℝ) t f) :=
  Ok.bind (n4_export_conversion t f _ _) fun _ l => Ok.pure (written_of l)

theorem n4_metadata_to_wkt (t : coordinate_metadata.CoordinateMetadata ℝ) :
    Ok (Written f) (coordinate_metadata.CoordinateMetadata.export_to_wkt (α := ℝ) t f) := by
  unfold coordinate_metadata.CoordinateMetadata.export_to_wkt
  have l := Level.refl f
  walk [n4_export_crs _ _]

end

variable (f : WktFormatter α)

theorem n4_ellipsoid_to_wkt (t : model.Ellipsoid α) : Ok (Written f) (model.Ellipsoid.export_to_wkt (α := α) t f) :=
  Ok.pure (written_of ((Level.refl f).keeps (m4_export_ellipsoid t f)))

theorem n4_identifier_to_wkt (t : model.Identifier) :
    Ok (Written f) (model.Identifier.export_to_wkt (α := α) t f) := by
  unfold model.Identifier.export_to_wkt
  have l := Level.refl f
  walk [n4_export_crs _ _]

theorem n4_ensemble_to_wkt (t : model.DatumEnsemble α) :
    Ok (Written f) (model.DatumEnsemble.export_to_wkt (α := α) t f) := by
  unfold model.DatumEnsemble.export_to_wkt
  dsimp only
  repeat' split
  all_goals first
    | exact Ok.pure (written_of ((Level.refl f).ensemble t))
    | exact Ok.pure (written_of ((Level.refl f).keeps (m4_export_ensemble t f)))

theorem n4_meridian_to_wkt (t : model.PrimeMeridian α) :
    Written f (model.PrimeMeridian.export_to_wkt (α := α) t f) := by
  obtain ⟨s, c, hc, e⟩ := m4_export_prime_meridian t { f with omit_greenwich := false }
  unfold model.PrimeMeridian.export_to_wkt
  simp only [Id.run, pure]
  rw [e]
  exact ⟨rfl, ⟨s, rfl⟩, by simp, hc, More.refl _, More.refl _, More.refl _, More.refl _, rfl⟩

theorem cs_level (t : model.CoordinateSystem α) :
    Level 0 0 0 0 f { export_cs (α := α) t { f with output_axis := .Yes } with output_axis := f.output_axis } := by
  have l : Level 0 0 0 0 f { f with output_axis := .Yes } := (Level.refl f).set rfl
  exact (l.cs t).set rfl

theorem n4_cartesian_to_wkt (t : model.CartesianCS α) :
    Written f (model.CartesianCS.export_to_wkt (α := α) t f) := written_of (cs_level f (.Cartesian t))

theorem n4_cs_to_wkt (t : model.CoordinateSystem α) :
    Written f (model.CoordinateSystem.export_to_wkt (α := α) t f) := by
  unfold model.CoordinateSystem.export_to_wkt
  dsimp only [Id.run, pure]
  split
  · exact written_of (cs_level f t)
  · exact ⟨rfl, Level.refl f⟩

theorem n4_datum_standalone (t : model.GeodeticReferenceFrame α) :
    Ok (Written f) (export_datum_standalone (α := α) t f) := by
  unfold export_datum_standalone
  dsimp only
  split
  · exact Ok.pure (written_of (((Level.refl f).datum t).meridian _))
  · exact Ok.pure (written_of ((Level.refl f).datum t))

theorem n4_frame_to_wkt (t : model.GeodeticReferenceFrame α) :
    Ok (Written f) (model.GeodeticReferenceFrame.export_to_wkt (α := α) t f) := by
  have h := n4_datum_standalone f t
  unfold model.GeodeticReferenceFrame.export_to_wkt
  dsimp only
  cases hx : export_datum_standalone (α := α) t f with
  | error e => intro _ e; cases e
  | ok p => intro _ e; cases e; exact h p hx

theorem n4_datum_to_wkt (t : model.Datum α) : Ok (Written f) (model.Datum.export_to_wkt (α := α) t f) := by
  unfold model.Datum.export_to_wkt
  cases t with
  | Geodetic d =>
    have h := n4_frame_to_wkt f d
    dsimp only
    cases hx : model.GeodeticReferenceFrame.export_to_wkt (α := α) d f with
    | error e => intro _ e; cases e
    | ok p => intro _ e; cases e; exact h p hx
  | Vertical d => exact Ok.pure (written_of ((Level.refl f).vertical d))
  | Engineering d => exact Ok.pure (written_of ((Level.refl f).engineering d))

end ProjModel.N4
