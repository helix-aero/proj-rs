import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # Operations built from other operations: `nkg`, `ob_tran`, `interrupted` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen

open LotC

/-- A link of an NKG chain keeps its direction. A Helmert keeps its numbers; any other link is the operation that its text describes, and
a text that names another NKG operation is refused, so a chain cannot call itself. For any depth of calls. -/
theorem n7_bake (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (link : engine.nkg.Link ℝ) (b : engine.nkg.Baked ℝ) (h : engine.nkg.bake.once rec' link = .ok b) :
    match link with
    | .Helmert sense shift => b = .Helmert sense shift
    | .Proj sense text => engine.nkg.urn_code (α := ℝ) text = none ∧ engine.nkg.is_proj_nkg (α := ℝ) text = false ∧
        ∃ op, (rec' ()).part0.engine_Operation_create text = .ok op ∧ b = .Other sense op := by
  unfold engine.nkg.bake.once at h
  cases link with
  | Helmert sense shift => cases h; rfl
  | Proj sense text =>
    simp only [except_throw] at h ⊢
    by_cases c : (engine.nkg.urn_code (α := ℝ) text).isSome = true ∨ engine.nkg.is_proj_nkg (α := ℝ) text = true
    · rw [if_pos c] at h; cases h
    rw [if_neg c] at h
    push Not at c
    obtain ⟨op, h1, h2⟩ := bind_eq_ok h
    cases h2
    exact ⟨by simpa using c.1, by simpa using c.2, op, h1, rfl⟩

/-- A chain has one step per link, in the same order, each the baked form of its link; an empty chain is refused. For any depth of calls. -/
theorem n7_chain_from (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (links : Array (engine.nkg.Link ℝ)) (step : engine.Step ℝ)
    (h : engine.nkg.chain_from.once rec' links = .ok step) :
    links ≠ #[] ∧ ∃ built : Array (engine.nkg.Baked ℝ), step = engine.nkg.Chain.toStep
        { links := built, a := ellipsoid.Ellipsoid.a' ellipsoid.Ellipsoid.grs80, es := ellipsoid.Ellipsoid.es' ellipsoid.Ellipsoid.grs80 } ∧
      built.size = links.size ∧ ∀ i (hi : i < links.size) (hb : i < built.size), (rec' ()).part0.engine_nkg_bake links[i] = .ok built[i] := by
  unfold engine.nkg.chain_from.once at h
  simp only [except_throw] at h
  by_cases c : links.isEmpty = true
  · rw [if_pos c] at h; cases h
  rw [if_neg c] at h
  obtain ⟨built, h1, h2⟩ := bind_eq_ok h
  cases h2
  refine ⟨by simpa using c, built, rfl, ?_⟩
  refine array_inv_e links #[] built _ (fun n (s : Array (engine.nkg.Baked ℝ)) => s.size = n ∧ ∀ i (hi : i < links.size) (hb : i < s.size), (rec' ()).part0.engine_nkg_bake links[i] = .ok s[i]) _
    ⟨rfl, fun i _ hb => by simp at hb⟩ (fun s hs => hs) ?_ h1
  rintro n hn s t ⟨s1, s2⟩ e
  obtain ⟨b, e1, e2⟩ := bind_eq_ok e
  cases e2
  refine ⟨by simp [s1], fun i hi hb => ?_⟩
  by_cases k : i < s.size
  · rw [Array.getElem_push_lt k]; exact s2 i hi k
  · have : i = n := by simp at hb; omega
    subst this
    simp only [Array.getElem_push, k, dif_neg, not_false_eq_true]
    exact e1

/-- `ob_tran` refuses a rotation without a projection to rotate, and a rotation of a rotation. What it builds has the pole that its
parameters give, is transverse exactly when that pole is on the equator within the tolerance, and turns either plain angles, or geocentric
points, or the projection whose definition is that of the parameters without those of `ob_tran`. For any depth of calls. -/
theorem n7_ob_tran_build (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (params : engine.Params) (frame : engine.Frame ℝ) (o : Option (engine.Step ℝ))
    (h : projections.ob_tran.build.once rec' "ob_tran" params frame = .ok o) :
    ∃ target lamp pole kind, engine.Params.text (α := ℝ) params "o_proj" = some target ∧ target ≠ "" ∧ target ≠ "ob_tran" ∧
      projections.ob_tran.pole params = .ok (lamp, pole) ∧
      o = some (projections.ob_tran.ObTran.toStep
        (⟨frame, lamp, Real.sin pole, Real.cos pole, decide (|pole| ≤ projections.ob_tran.TOL), kind⟩ : projections.ob_tran.ObTran ℝ)) ∧
      ((target ∈ ["latlon", "latlong", "longlat", "lonlat"] ∧ kind = .Angles) ∨ (target = "geocent" ∧ kind = .Geocent) ∨
        ∃ child, (rec' ()).part0.engine_Operation_create_keeping_unknown (projections.ob_tran.child_definition (α := ℝ) target params) = .ok child ∧ kind = .Projection child) := by
  unfold projections.ob_tran.build.once at h
  simp only [except_throw, ne_eq, not_true_eq_false, if_false] at h
  cases t : engine.Params.text (α := ℝ) params "o_proj" with
  | none => simp only [t] at h; split at h <;> cases h
  | some target =>
    simp only [t] at h
    by_cases c : target.isEmpty = true ∨ target = "ob_tran"
    · rw [if_pos c] at h; cases h
    rw [if_neg c] at h
    push Not at c
    obtain ⟨⟨lamp, pole⟩, h1, h⟩ := bind_eq_ok h
    refine ⟨target, lamp, pole, ?_⟩
    have c1 : target ≠ "" := by simpa using c.1
    have c1' := c1
    have c2' := c.2
    by_cases g : target ∈ ["latlon", "latlong", "longlat", "lonlat"]
    · refine ⟨.Angles, rfl, c1, c.2, h1, ?_, Or.inl ⟨g, rfl⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at g
      rcases g with rfl | rfl | rfl | rfl <;> (cases h; rfl)
    clear c c1
    revert h
    split <;> first
      | (exfalso; simp at g; done)
      | skip
    intro h
    rw [if_neg (by simp)] at h
    by_cases k : target = "geocent"
    · rw [if_pos k] at h
      cases h
      exact ⟨.Geocent, rfl, by rw [k]; decide, by rw [k]; decide, h1, rfl, Or.inr (Or.inl ⟨k, rfl⟩)⟩
    · rw [if_neg k] at h
      obtain ⟨child, h2, h⟩ := bind_eq_ok h
      cases h
      exact ⟨.Projection child, rfl, c1', c2', h1, rfl, Or.inr (Or.inr ⟨child, h2, rfl⟩)⟩

/-- `interrupted` takes only four bases, and builds the base in a frame without its own origin; the borders and the centres of the gores
are those that `layout` finds for that base and the sizes asked. For any depth of calls. -/
theorem n7_interrupted_build (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (params : engine.Params) (frame : engine.Frame ℝ) (o : Option (engine.Step ℝ))
    (h : projections.interrupted.build.once rec' "interrupted" params frame = .ok o) :
    ∃ name sizes base layout, engine.Params.text (α := ℝ) params "base" = some name ∧ name ∈ ["cass", "poly", "sinu", "tmerc"] ∧
      projections.interrupted.gore_sizes params = .ok sizes ∧
      (rec' ()).part2.projections_interrupted_base_step name (projections.interrupted.child_frame frame) = .ok base ∧
      projections.interrupted.layout base sizes (ellipsoid.Ellipsoid.ra' frame.earth) = .ok layout ∧
      o = some (engine.classic_step frame (projections.interrupted.Interrupted.toKernel
        { base := base, a := ellipsoid.Ellipsoid.a' frame.earth, ra := ellipsoid.Ellipsoid.ra' frame.earth, lam_borders := layout.lam_borders,
          lam_centers := layout.lam_centers, x_borders := layout.x_borders, x_centers := layout.x_centers })) := by
  unfold projections.interrupted.build.once at h
  simp only [except_throw, ne_eq, not_true_eq_false, if_false] at h
  cases t : engine.Params.text (α := ℝ) params "base" with
  | none => simp only [t, Option.getD_none] at h; cases h
  | some name =>
    simp only [t, Option.getD_some] at h
    by_cases g : name ∈ ["cass", "poly", "sinu", "tmerc"]
    · have h' : (do
          let sizes ← projections.interrupted.gore_sizes params
          let base ← (rec' ()).part2.projections_interrupted_base_step name (projections.interrupted.child_frame frame)
          let layout ← projections.interrupted.layout base sizes (ellipsoid.Ellipsoid.ra' frame.earth)
          (.ok (some (engine.classic_step frame (projections.interrupted.Interrupted.toKernel
            { base := base, a := ellipsoid.Ellipsoid.a' frame.earth, ra := ellipsoid.Ellipsoid.ra' frame.earth, lam_borders := layout.lam_borders,
              lam_centers := layout.lam_centers, x_borders := layout.x_borders, x_centers := layout.x_centers }))) : Except engine.CreateError _)) = .ok o := by
        have g2 := g
        simp only [List.mem_cons, List.not_mem_nil, or_false] at g2
        rcases g2 with rfl | rfl | rfl | rfl <;> exact h
      obtain ⟨sizes, h1, h'⟩ := bind_eq_ok h'
      obtain ⟨base, h2, h'⟩ := bind_eq_ok h'
      obtain ⟨layout, h3, h'⟩ := bind_eq_ok h'
      cases h'
      exact ⟨name, sizes, base, layout, rfl, g, h1, h2, h3, rfl⟩
    · exfalso
      revert h
      split <;> first
        | (exfalso; simp at g; done)
        | (intro h; rw [if_pos (by simp)] at h; cases h)

end ProjModel.Gen
