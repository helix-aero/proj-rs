import ProjProofs.LemmasC
import ProjProofs.Core.M6NetContext
import ProjModel.Gen.crs.s15
import ProjModel.Gen.api.context.s05

/-! # A bound CRS read from JSON; the directories of a context -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Json

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

theorem build_ok (s t : Crs α) (o : CoordinateOperation α) : (BoundCRS.create s t o).source_crs = s ∧ (BoundCRS.create s t o).target_crs = t ∧
    (BoundCRS.create s t o).transformation' = o := ⟨rfl, rfl, rfl⟩

/-- A bound CRS read from JSON: its source and its hub are the CRS read under `source_crs` and `target_crs`, and it is bound by
a transformation with one parameter for each item of `parameters`, read in the same order. -/
theorem n8_build_bound_crs (r : Unit → Gen.crs.ignf_definition.Cycle α) (rd rd' : json_read.Reader α) (o : Gen.crs_text.Object α) (b : BoundCRS α)
    (h : json_read.Reader.build_bound_crs.once r rd o = .ok (b, rd')) :
    ∃ so tg tr items rd1 rd2, json_read.get_object o "source_crs" = .ok so ∧ json_read.get_object o "target_crs" = .ok tg ∧
      json_read.get_object o "transformation" = .ok tr ∧ json_read.get_array tr "parameters" = .ok items ∧
      (r ()).part2.iso19111_json_read_Reader_build_crs rd (.Object so) = .ok (b.source_crs, rd1) ∧
      (r ()).part2.iso19111_json_read_Reader_build_crs rd1 (.Object tg) = .ok (b.target_crs, rd2) ∧
      ∃ t, b.transformation' = .Transformation t ∧ t.parameters.size = items.size ∧
        ∀ k (hk : k < items.size) (hk' : k < t.parameters.size), ∃ p, items[k] = .Object p ∧ rd2.build_parameter p = .ok t.parameters[k] := by
  unfold json_read.Reader.build_bound_crs.once at h
  obtain ⟨so, h1, h⟩ := LotC.bind_eq_ok h
  obtain ⟨⟨s, rd1⟩, h2, h⟩ := LotC.bind_eq_ok h
  obtain ⟨tg, h3, h⟩ := LotC.bind_eq_ok h
  obtain ⟨⟨t, rd2⟩, h4, h⟩ := LotC.bind_eq_ok h
  obtain ⟨tr, h5, h⟩ := LotC.bind_eq_ok h
  obtain ⟨me, h6, h⟩ := LotC.bind_eq_ok h
  obtain ⟨items, h7, h⟩ := LotC.bind_eq_ok h
  refine ⟨so, tg, tr, items, rd1, rd2, h1, h3, h5, h7, ?_⟩
  obtain ⟨st, h8, h⟩ := LotC.bind_eq_ok h
  obtain ⟨early, ps⟩ := st
  let P (n : ℕ) (s : Option (BoundCRS α × json_read.Reader α) × Array (Parameter α)) : Prop := s.1 = none ∧ s.2.size = n ∧
    ∀ k (hk : k < items.size) (hk' : k < s.2.size), ∃ p, items[k] = .Object p ∧ rd2.build_parameter p = .ok s.2[k]
  have hp : P items.size (early, ps) := by
    refine LotC.array_inv_e _ _ _ _ P (P items.size) ⟨rfl, rfl, fun _ _ hk => absurd hk (by simp)⟩ (fun _ h => h) ?_ h8
    rintro i hi ⟨e, q⟩ u ⟨a, c, d⟩ hu
    dsimp only at a c d hu
    split at hu
    · next p hp =>
      obtain ⟨x, hx, hu⟩ := LotC.bind_eq_ok hu
      cases hu
      refine ⟨rfl, by simp [c], fun k hk hk' => ?_⟩
      simp only [Array.getElem_push]
      split
      · next q => exact d k hk q
      · next q =>
        have : k = i := by simp only [Array.size_push] at hk'; omega
        subst this
        exact ⟨p, hp, hx⟩
    · obtain ⟨x, hx, hu⟩ := LotC.bind_eq_ok hu
      cases hx
  obtain ⟨a, c, d⟩ := hp
  dsimp only at a c d
  subst a
  dsimp only at h
  have last : ∀ (src : Option (Crs α)) (rd3 : json_read.Reader α) (z : Except FactoryError (BoundCRS α × json_read.Reader α)),
      z = (do
        let i ← rd3.properties tr
        let m ← rd3.properties me
        let (code_space, code) := (Option.map (fun (id' : Identifier) => (id'.code_space' (α := α), id'.code' (α := α))) (Rs.getO m.identifiers 0)).getD default
        let c := Conversion.create_with_method (α := α) m.name code_space code ps
        let op := CoordinateOperation.Transformation
          { identified := i, method := c.method, parameters := c.parameters, source := src, target := none, interpolation := none, accuracy := none,
            accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none,
            target_epoch := none, inverted := false }
        if json_read.contains (α := α) o "name" = true then
          let n ← json_read.get_string (α := α) o "name"
          let j ← rd3.properties_named o n
          pure ({ BoundCRS.create s t op with identified := j }, rd3)
        else
          let j ← rd3.properties_named o ""
          pure ({ BoundCRS.create s t op with identified := j }, rd3)) →
      z = .ok (b, rd') → b.source_crs = s ∧ b.target_crs = t ∧ ∃ t', b.transformation' = .Transformation t' ∧ t'.parameters = ps := by
    rintro src rd3 z rfl h
    obtain ⟨i, _, h⟩ := LotC.bind_eq_ok h
    obtain ⟨m, _, h⟩ := LotC.bind_eq_ok h
    dsimp only at h
    split at h
    · obtain ⟨n, _, h⟩ := LotC.bind_eq_ok h
      obtain ⟨j, _, h⟩ := LotC.bind_eq_ok h
      cases h
      exact ⟨rfl, rfl, _, rfl, rfl⟩
    · obtain ⟨j, _, h⟩ := LotC.bind_eq_ok h
      cases h
      exact ⟨rfl, rfl, _, rfl, rfl⟩
  have fin : b.source_crs = s ∧ b.target_crs = t ∧ ∃ t', b.transformation' = .Transformation t' ∧ t'.parameters = ps := by
    split at h
    · obtain ⟨x, _, h⟩ := LotC.bind_eq_ok h
      obtain ⟨⟨y, rd3⟩, _, h⟩ := LotC.bind_eq_ok h
      exact last _ _ _ rfl h
    · exact last _ _ _ rfl h
  obtain ⟨rfl, rfl, t', ht, rfl⟩ := fin
  exact ⟨h2, h4, t', ht, c, d⟩

/-- A directory added to a builder is searched last, whether the context is hermetic or reads the environment. -/
theorem n8_search_path (b : Gen.api.context.ContextBuilder) (p : String) :
    ((b.search_path (α := α) p).build (α := α)).search_paths = b.search_paths.push p ∧
      (((b.search_path (α := α) p).hermetic' (α := α)).build (α := α)).search_paths = b.search_paths.push p := by
  have e : ∀ b : Gen.api.context.ContextBuilder, (b.build (α := α)).search_paths = b.search_paths := by
    intro b
    unfold Gen.api.context.ContextBuilder.build Gen.api.context.Context.search_paths Gen.network.GridContext.added_search_paths
    have k := (M6NetContext.m6_load_keeps (α := α) b.search_paths b.user_directory).1
    dsimp only at k ⊢
    cases b.endpoint <;> cases b.hermetic <;> first | exact k | rfl
  exact ⟨e _, e _⟩

end ProjModel.N8Json
