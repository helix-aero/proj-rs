import ProjProofs.LemmasC
import ProjProofs.Iso.M4Nodes
import ProjProofs.Iso.M4Frames
import ProjModel.Gen.iso19111.wkt.niche.s17

/-! # The base CRS of a derived one, in WKT -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8BaseNode

open ProjModel Gen.iso19111 Gen.iso19111.wkt M4Nodes

variable {α : Type} [Num α]

/-- The end of `export_base_node`: the identifiers when they are asked, and the bracket. -/
def tail (base : model.Crs α) (g : WktFormatter α) : Except model.FactoryError (WktFormatter α) :=
  if (g.keywords_2019 = true) ∧ (¬ ((g.id_on_top_only = true) ∧ ((top_has_id (α := α) g) = true))) then
    let g1 : WktFormatter α := { g with output_id := g.output_id.push true }
    let g2 := WktFormatter.format_ids g1 base.identifiers
    let g3 : WktFormatter α := { g2 with output_id := g2.output_id.pop }
    .ok (WktFormatter.end_node g3)
  else .ok (WktFormatter.end_node g)

theorem ids_keep (g : WktFormatter α) (l : Array model.Identifier) :
    Keeps g { WktFormatter.format_ids (α := α) { g with output_id := g.output_id.push true } l with
      output_id := (WktFormatter.format_ids (α := α) { g with output_id := g.output_id.push true } l).output_id.pop } := by
  obtain ⟨s, c, hc, e⟩ := m4_format_ids { g with output_id := g.output_id.push true } l
  refine ⟨s, c, hc, ?_⟩
  rw [e]
  simp

theorem tail_keeps (base : model.Crs α) (f g0 g : WktFormatter α) (k : String) (i : NodeId)
    (h0 : Keeps (WktFormatter.start_node (α := α) f k i) g0) (h : tail base g0 = .ok g) : Keeps f g := by
  unfold tail at h
  rcases ite_eq_iff.1 h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact m4_node_keeps f _ k i (h0.trans (ids_keep g0 base.identifiers))
  · cases h
    exact m4_node_keeps f _ k i h0

/-- When the base of a derived CRS is written, every node opened is closed and no setting of the writer changes, the stack of
the identifiers included. -/
theorem n8_export_base_node (base : model.Crs α) (k : String) (f g : WktFormatter α)
    (h : niche.export_base_node (α := α) base k f = .ok g) : Keeps f g := by
  unfold niche.export_base_node at h
  have start : ∀ i, Keeps (WktFormatter.start_node (α := α) f k i) (WktFormatter.add_quoted (α := α) (WktFormatter.start_node (α := α) f k i) base.name) :=
    fun i => (Keeps.refl _).quoted _
  have fin := fun i g0 h0 h => tail_keeps base f g0 g k i h0 h
  cases base with
  | Geographic b =>
    have k1 := fun i => (start i).trans (M4Frames.m4_export_geodetic_anchor b.datum b.ensemble _).1
    cases hm : geodetic_meridian b.datum b.ensemble with
    | none =>
      dsimp only [niche.geodetic_parts] at h
      rw [hm] at h
      exact fin _ _ (k1 _) h
    | some m =>
      dsimp only [niche.geodetic_parts] at h
      rw [hm] at h
      exact fin _ _ ((k1 _).trans (m4_export_prime_meridian m _)) h
  | Geodetic b =>
    have k1 := fun i => (start i).trans (M4Frames.m4_export_geodetic_anchor b.datum b.datum_ensemble _).1
    cases hm : geodetic_meridian b.datum b.datum_ensemble with
    | none =>
      dsimp only [niche.geodetic_parts] at h
      rw [hm] at h
      exact fin _ _ (k1 _) h
    | some m =>
      dsimp only [niche.geodetic_parts] at h
      rw [hm] at h
      exact fin _ _ ((k1 _).trans (m4_export_prime_meridian m _)) h
  | Vertical v =>
    cases hd : v.datum with
    | some d =>
      dsimp only at h
      rw [hd] at h
      exact fin _ _ ((start _).trans (M4Frames.m4_export_vertical_datum d _)) h
    | none =>
      dsimp only at h
      rw [hd] at h
      cases he : v.ensemble with
      | some e => rw [he] at h; exact fin _ _ ((start _).trans (M4Frames.m4_export_vertical_ensemble e _)) h
      | none => rw [he] at h; exact fin _ _ (start _) h
  | Engineering e => exact fin _ _ ((start _).trans (m4_export_engineering_datum e.datum _)) h
  | Parametric p => exact fin _ _ ((start _).trans (m4_export_parametric_datum p.datum _)) h
  | Temporal t => exact fin _ _ ((start _).trans (m4_export_temporal_datum t.datum _)) h
  | _ => cases h

end ProjModel.N8BaseNode
