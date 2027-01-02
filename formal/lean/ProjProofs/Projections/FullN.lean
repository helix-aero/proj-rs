import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.DatumOps
import ProjProofs.Core.DatumBuild
import ProjProofs.Projections.Stere
import ProjProofs.Projections.EllAStere
import ProjProofs.Projections.EllAStereE
import ProjProofs.Projections.Sphere3
import ProjProofs.Projections.SphAConic
import ProjProofs.Projections.Sch
import ProjProofs.Projections.ModelsSchBuild
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere3.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from parameters: `ups`, `molobadekas`, the simple conics, `sch` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullN

open Real LemmasB LotC

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame with consistent units and no `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_frame (f : Gen.engine.Frame ℝ) (ha : f.earth.a * f.earth.ra = 1)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f (lamOf f c.x) c.y =
      (if f.over = true then lamOf f c.x + f.from_greenwich + f.lam0
        else Gen.angle.adjlon (lamOf f c.x + f.from_greenwich + f.lam0), c.y) := by
    unfold Gen.engine.finish_angular
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  change Gen.engine.Classic.forward ⟨f, K, none⟩ c = .ok d at ok
  show Gen.engine.Classic.inverse ⟨f, K, none⟩ d = _
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : K.forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    have hI := hk x y hF (cancel x f.x0).symm (cancel y f.y0).symm
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', cancel, hI, hg, num_add, bind, Except.bind, pure, Except.pure]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    obtain ⟨X, Y, z, t⟩ := c
    simp only at b1 hz ⊢
    cases ho : f.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true,
      ite_false] at b1 ⊢ <;> simp only [b1, hz]


/-- `+proj=ups` on an ellipsoid with `e^2 <= 1/51`: central meridian 0, false easting and northing 2000000,
`k0 = 0.994` whatever the parameters say. Longitude and height exactly, latitude within the bound. -/
theorem ups_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (south : Bool)
    (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.switch (α := ℝ) params "south" = .ok south)
    (hb : stere.build "ups" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (he : f.earth.e ^ 2 ≤ 1 / 51)
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ)
    (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2 - 1e-15) (h1 : -π < lamOf { f with lam0 := 0 } c.x)
    (h2 : lamOf { f with lam0 := 0 } c.x ≤ π) (anti : cos (lamOf { f with lam0 := 0 } c.x) ≠ -1)
    (far : 0 < √(((f.to_meter * d.x - 2000000) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - 2000000) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) :
    ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 1.1 * f.earth.e ^ 2 * 1e-10 + 3e-21 := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have e0 : 0 ≤ f.earth.e := v.e0
  have e1 : f.earth.e < 1 := v.e1
  obtain ⟨o, hbo, ho1, ho2, -, ho4, oe⟩ := stere.build_ups params f south hr hes e0 e1
  rw [hbo] at hb
  cases hb
  have pm : o.mode = .North ∨ o.mode = .South := by
    rw [ho2]; cases south
    · exact Or.inl rfl
    · exact Or.inr rfl
  have built : o.BuiltEllipsoid 0 :=
    ⟨ho1, by rw [oe]; exact e0, by rw [oe]; exact he, ho4, by rw [abs_zero]; positivity,
      fun h => by rcases pm with p | p <;> rcases h with q | q <;> rw [p] at q <;> exact absurd q (by decide),
      fun _ => rfl⟩
  have hy' : |c.y| ≤ π / 2 := by norm_num at hy; linarith
  have key : ∀ x y, stere.Stere.forward o (lamOf { f with lam0 := 0 } c.x) c.y = .ok (x, y) →
      x = (f.to_meter * d.x - 2000000) * f.earth.ra → y = (f.to_meter * d.y - 2000000) * f.earth.ra →
      ∃ phi', stere.Stere.inverse o x y = .ok (lamOf { f with lam0 := 0 } c.x, phi') ∧
        |phi' - c.y| ≤ 1.1 * o.e ^ 2 * 1e-10 + 3e-21 :=
    fun x y hF ex ey => stere.Stere.ellipsoid_round_trip o 0 built _ _ x y h1 h2 hy (by rw [ex, ey]; exact far)
      (fun _ => anti) hF
  set g : Gen.engine.Frame ℝ := { f with lam0 := 0, x0 := 2000000, y0 := 2000000 } with hgdef
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hpf : Gen.engine.prepare_forward g c.x c.y = .ok (lamOf { f with lam0 := 0 } c.x, c.y) :=
    Gen.engine.prepare_forward_ok g c.x c.y hrun hg hx'.le hy'
  have ok2 : Gen.engine.Classic.forward ⟨g, stere.Stere.toKernel o, none⟩ c = .ok d := ok
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (stere.Stere.toKernel o).forward (lamOf { f with lam0 := 0 } c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok2
    have xy : x = (f.to_meter * d.x - 2000000) * f.earth.ra ∧ y = (f.to_meter * d.y - 2000000) * f.earth.ra := by
      cases ok2
      have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
      have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
        intro w off
        rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
      exact ⟨(cancel x 2000000).symm, (cancel y 2000000).symm⟩
    obtain ⟨phi', hI, hbnd⟩ := key x y hF xy.1 xy.2
    refine ⟨phi', ?_, by rw [← oe]; exact hbnd⟩
    refine classic_frame g ha hu hv hrun hg _ c d phi' hx hy' ok fun x' y' hF' ex' ey' => ?_
    rw [show x' = x by rw [ex', xy.1], show y' = y by rw [ey', xy.2]]
    exact hI

/-- `+proj=molobadekas +exact` from the parameters. -/
theorem molobadekas_final (params frameParams : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params frameParams = .ok f) (hb : Gen.engine.datum_ops.molobadekas params f = .ok st) :
    ∃ (s : Gen.engine.datum_ops.EpochShift ℝ), st = s.toStep ∧ ∀ c q : Gen.engine.Coord ℝ, s.regular c.t →
      st.forward c = .ok q → st.inverse q = .ok c := by
  obtain ⟨-, -, -, -, hu, hv, -⟩ := Gen.engine.Frame.from_params_sound frameParams f hf
  obtain ⟨x, y, z, rx, ry, rz, px, py, pz, s, angles, cv, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    Gen.engine.datum_ops.molobadekas_built params f st hb
  refine ⟨_, rfl, fun c q hr ok => ?_⟩
  refine Gen.engine.datum_ops.EpochShift.round_trip _ c q ?_ ?_ hr ok
  · change f.to_meter * f.fr_meter = 1
    rw [mul_comm]; exact hu
  · change f.vto_meter * f.vfr_meter = 1
    rw [mul_comm]; exact hv

/-- A successful build of one of the simple conics is the classic step around the cone `sconic` computes. -/
theorem sconic_is_built (name : String) (kind : sphere3.ConicKind)
    (hn : (name, kind) = ("euler", .Euler) ∨ (name, kind) = ("murd1", .Murd1) ∨ (name, kind) = ("murd2", .Murd2) ∨
      (name, kind) = ("murd3", .Murd3) ∨ (name, kind) = ("pconic", .Pconic) ∨ (name, kind) = ("tissot", .Tissot) ∨
      (name, kind) = ("vitk1", .Vitk1)) (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (st : Gen.engine.Step ℝ) (hb : sphere3.build name params f = .ok (some st)) :
    ∃ s, sphere3.sconic (α := ℝ) f params kind = .ok s ∧
      st = Gen.engine.classic_step f (sphere3.Sconic.toKernel s) := by
  simp only [Prod.mk.injEq] at hn
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold sphere3.build at hb
    simp only [bind, Except.bind, pure, Except.pure] at hb
    split at hb
    · cases hb
    · next s hs => cases hb; exact ⟨s, hs, rfl⟩

/-- `euler`, `murd1`, `murd3`, `vitk1` with parallels in range: inside the fan of the cone, on the side of
the apex, the step built is undone by its inverse. -/
theorem sconic_equidistant_final (name : String) (kind : sphere3.ConicKind)
    (hname : (name, kind) = ("euler", .Euler) ∨ (name, kind) = ("murd1", .Murd1) ∨
      (name, kind) = ("murd3", .Murd3) ∨ (name, kind) = ("vitk1", .Vitk1))
    (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (l1 l2 : ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere3.build name params f = .ok (some st))
    (e1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" = .ok (some l1))
    (e2 : Gen.engine.Params.radians (α := ℝ) params "lat_2" = .ok (some l2)) (b1 : |l1| ≤ π / 2) (b2 : |l2| ≤ π / 2)
    (hg : f.geoc = false) :
    ∃ s : sphere3.Sconic ℝ, st = Gen.engine.classic_step f (sphere3.Sconic.toKernel s) ∧
      ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → 0 < (s.rho_c - c.y) * s.n →
      |lamOf f c.x * s.n| < π → st.forward c = .ok d → st.inverse d = .ok c := by
  have hk : kind ≠ .Murd2 ∧ kind ≠ .Pconic ∧ kind ≠ .Tissot := by
    simp only [Prod.mk.injEq] at hname
    rcases hname with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨by decide, by decide, by decide⟩
  obtain ⟨s, hs, rfl⟩ := sconic_is_built name kind (by
    rcases hname with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) params f st hb
  obtain ⟨hkd, -, hn⟩ := sphere3.sconic_cone f params kind s l1 l2 e1 e2 b1 b2 hs
  obtain ⟨v, -, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  refine ⟨s, rfl, fun c d hx hy hr hl ok => ?_⟩
  refine classic_frame f ha hu hv hrun hg _ c d c.y hx hy ok fun x y hF _ _ => ?_
  exact sphere3.Sconic.round_trip_equidistant s _ _ x y hn (by rw [hkd]; exact hk) hr hl hy hF

/-- `+proj=tissot` with parallels in range: every parallel but the apex, the poles included. -/
theorem sconic_tissot_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (l1 l2 : ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere3.build "tissot" params f = .ok (some st))
    (e1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" = .ok (some l1))
    (e2 : Gen.engine.Params.radians (α := ℝ) params "lat_2" = .ok (some l2)) (b1 : |l1| ≤ π / 2) (b2 : |l2| ≤ π / 2)
    (hg : f.geoc = false) :
    ∃ s : sphere3.Sconic ℝ, st = Gen.engine.classic_step f (sphere3.Sconic.toKernel s) ∧
      ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → s.rho_c ≠ 2 * sin c.y →
      |lamOf f c.x * s.n| < π → st.forward c = .ok d → st.inverse d = .ok c := by
  obtain ⟨s, hs, rfl⟩ := sconic_is_built "tissot" .Tissot
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) params f st hb
  obtain ⟨hkd, -, hn⟩ := sphere3.sconic_cone f params .Tissot s l1 l2 e1 e2 b1 b2 hs
  obtain ⟨v, -, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  refine ⟨s, rfl, fun c d hx hy hr hl ok => ?_⟩
  refine classic_frame f ha hu hv hrun hg _ c d c.y hx hy ok fun x y hF _ _ => ?_
  exact sphere3.Sconic.round_trip_tissot s _ _ x y hn hkd hy hr hl hF

/-- `+proj=murd2` with parallels in range. -/
theorem sconic_murd2_final (params : Gen.engine.Params)
    (f : Gen.engine.Frame ℝ) (l1 l2 : ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (e1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" = .ok (some l1))
    (e2 : Gen.engine.Params.radians (α := ℝ) params "lat_2" = .ok (some l2)) (b1 : |l1| ≤ π / 2) (b2 : |l2| ≤ π / 2)
    (s : sphere3.Sconic ℝ) (hs : sphere3.sconic (α := ℝ) f params .Murd2 = .ok s)
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hp : |s.sig - c.y| < π / 2) (hr : 0 < (s.rho_c + tan (s.sig - c.y)) * s.n) (hl : |lamOf f c.x * s.n| < π)
    (ok : (Gen.engine.classic_step f (sphere3.Sconic.toKernel s)).forward c = .ok d) :
    (Gen.engine.classic_step f (sphere3.Sconic.toKernel s)).inverse d = .ok c := by
  obtain ⟨hkd, -, hn⟩ := sphere3.sconic_cone f params .Murd2 s l1 l2 e1 e2 b1 b2 hs
  obtain ⟨v, -, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  refine classic_frame f ha hu hv hrun hg _ c d c.y hx hy ok fun x y hF _ _ => ?_
  exact sphere3.Sconic.round_trip_murd2 s _ _ x y hn hkd hp hr hl hy hF

/-- `+proj=sch` from the parameters, away from the axis and the centre of the approximating sphere: the inverse of
the forward is the geodetic round trip of the ECEF point, `z` included. `o` is the step built. -/
theorem sch_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sch.build "sch" params f = .ok (some st)) :
    ∃ o : sch.Sch ℝ, st = o.toStep ∧ o.frame = f ∧ ∀ (c c' : Gen.engine.Coord ℝ) (lam phi gx gy gz px py pz : ℝ),
      Gen.engine.prepare_forward f c.x c.y = .ok (lam, phi) →
      Gen.engine.geodetic_to_cartesian f.earth lam phi c.z = (gx, gy, gz) →
      (px = Rs.idx o.rot 0 * (gx - Rs.idx o.offset 0) + Rs.idx o.rot 3 * (gy - Rs.idx o.offset 1) +
          Rs.idx o.rot 6 * (gz - Rs.idx o.offset 2) ∧
        py = Rs.idx o.rot 1 * (gx - Rs.idx o.offset 0) + Rs.idx o.rot 4 * (gy - Rs.idx o.offset 1) +
          Rs.idx o.rot 7 * (gz - Rs.idx o.offset 2) ∧
        pz = Rs.idx o.rot 2 * (gx - Rs.idx o.offset 0) + Rs.idx o.rot 5 * (gy - Rs.idx o.offset 1) +
          Rs.idx o.rot 8 * (gz - Rs.idx o.offset 2)) →
      0 < √(px ^ 2 + py ^ 2) → ¬ √(px ^ 2 + py ^ 2) / √(px ^ 2 + py ^ 2 + pz ^ 2) < 1e-6 →
      st.forward c = .ok c' →
      let g := Gen.engine.cartesian_to_geodetic f.earth gx gy gz
      let a := Gen.engine.finish_angular f g.1 g.2.1
      st.inverse c' = .ok { x := a.1, y := a.2, z := g.2.2, t := c.t } := by
  obtain ⟨-, -, -, -, hu, hv, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, hfr, built⟩ := sch.build_built params f st hb
  subst hfr
  refine ⟨o, rfl, rfl, fun c c' lam phi gx gy gz px py pz prep hgc hp off pole ok => ?_⟩
  exact sch.Sch.round_trip o built hu hv c c' lam phi prep gx gy gz hgc px py pz hp off pole ok

end ProjModel.Gen.projections.FullN
