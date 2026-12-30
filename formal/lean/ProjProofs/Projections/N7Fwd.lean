import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.projections.adams.s01
import ProjModel.Gen.projections.chamb.s01
import ProjModel.Gen.projections.polyhedral.s01
import ProjModel.Gen.projections.spilhaus.s00
import ProjModel.Gen.projections.tmerczoned.s02
import ProjModel.Gen.projections.ob_tran.s01

/-! # What a few projections refuse, and what they are built from -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

open Real

theorem n7_pre_id {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P : List β → σ → Prop)
    (hf : ∀ a ∈ l, ∀ pre s, P pre s → ∃ s', f a s = ForInStep.yield s' ∧ P (pre ++ [a]) s') :
    ∀ pre s, P pre s → P (pre ++ l) (forIn (m := Id) l s f) := by
  induction l with
  | nil => intro pre s h; simpa using h
  | cons a l ih =>
    intro pre s h
    obtain ⟨s', e, h'⟩ := hf a (by simp) pre s h
    rw [List.forIn_cons, e]
    have := ih (fun b hb => hf b (by simp [hb])) (pre ++ [a]) s' h'
    rw [List.append_assoc] at this
    exact this

/-- `cpp_min` and `cpp_max` are the least and the greatest of two reals. -/
theorem n7_cpp_min_max (a b : ℝ) : adams.cpp_min a b = min a b ∧ adams.cpp_max a b = max a b := by
  unfold adams.cpp_min adams.cpp_max
  constructor
  · split_ifs with h
    · exact (min_eq_right h.le).symm
    · exact (min_eq_left (not_lt.mp h)).symm
  · split_ifs with h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (not_lt.mp h)).symm

/-- The three Adams projections answer everywhere, but for the hemisphere, refused exactly beyond 90° of longitude and `1e-9` radian: a
point that they cannot hold is only marked `outside`. -/
theorem n7_adams_forward (mode : adams.Mode) (lam phi : ℝ) :
    (adams.adams_forward mode lam phi = .error .OutsideDomain ↔ mode = .Hemi ∧ π / 2 + 1.0e-9 < |lam|) ∧
      ((∃ r, adams.adams_forward mode lam phi = .ok r) ↔ ¬ (mode = .Hemi ∧ π / 2 + 1.0e-9 < |lam|)) := by
  have no : mode = .Hemi → π / 2 + 1.0e-9 < |lam| → adams.adams_forward mode lam phi = .error .OutsideDomain := by
    rintro rfl h
    unfold adams.adams_forward
    simp only [num_abs, fracPi2_real, adams.TOL, LotA.throw_error, num_ofScientific]
    rw [if_pos (by linarith)]; rfl
  have yes : ¬ (mode = .Hemi ∧ π / 2 + 1.0e-9 < |lam|) → ∃ r, adams.adams_forward mode lam phi = .ok r := by
    intro h
    unfold adams.adams_forward
    cases mode with
    | Hemi =>
      simp only [num_abs, fracPi2_real, adams.TOL, LotA.throw_error, num_ofScientific]
      rw [if_neg (by intro k; exact h ⟨rfl, by linarith⟩)]
      simp only [LotA.pure_ok]
      repeat' split
      all_goals exact ⟨_, rfl⟩
    | Ws1 =>
      simp only [LotA.pure_ok]
      repeat' split
      all_goals exact ⟨_, rfl⟩
    | Ws2 =>
      simp only [LotA.pure_ok]
      repeat' split
      all_goals exact ⟨_, rfl⟩
  by_cases h : mode = .Hemi ∧ π / 2 + 1.0e-9 < |lam|
  · obtain ⟨rfl, h2⟩ := h
    have := no rfl h2
    simp [this, h2]
  · obtain ⟨r, hr⟩ := yes h
    simp [hr, h]

/-- The arc sine of `chamb`: refused exactly when the argument is past one by more than `1e-14`, else the arc sine, `±90°` past one. -/
theorem n7_chamb_aasin (v : ℝ) : chamb.aasin v = if 1.00000000000001 < |v| then .error .OutsideDomain else .ok (arcsin v) := by
  unfold chamb.aasin chamb.ONE_TOL
  simp only [num_abs, fracPi2_real, num_asin, LotA.throw_error, LotA.pure_ok, num_ofScientific]
  by_cases h1 : |v| ≥ 1.0
  · rw [if_pos h1]
    by_cases h2 : 1.00000000000001 < |v|
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]
      have h1 : 1 ≤ |v| := by norm_num at h1; exact h1
      rcases le_abs.mp h1 with h | h
      · rw [if_neg (by norm_num; linarith), arcsin_of_one_le h]
      · rw [if_pos (by norm_num; linarith), arcsin_of_le_neg_one (by linarith)]
  · have : ¬ 1.00000000000001 < |v| := by intro k; apply h1; norm_num at k ⊢; linarith
    rw [if_neg h1, if_neg this]

/-- The same for the arc sine of the polyhedral projections. -/
theorem n7_poly_aasin (v : ℝ) : polyhedral.aasin v = if 1.00000000000001 < |v| then .error .OutsideDomain else .ok (arcsin v) :=
  n7_chamb_aasin v

/-- `face_reference`, without the box: the mean of all the corners of the triangles of the face, `(0, 0)` when it has none. The triangles
of the face `k` are the `2 n` that start at `2 n k`, `n` the number of sides of a face. -/
theorem n7_face_reference (tris : Array (polyhedral.Tri ℝ)) (face nfv : ℤ) :
    let corners := (Rs.slice tris (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (nfv * 2)) * face)))
      (Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (nfv * 2)) * face)) +
        Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (nfv * 2))))) (Int.ofNat tris.size))).toList.flatMap (fun t => t.face.toList)
    polyhedral.face_reference tris face nfv false = if corners = [] then #[(0 : ℝ), 0] else
      #[(corners.map fun c => (Rs.idx c 0 : ℝ)).sum / corners.length, (corners.map fun c => (Rs.idx c 1 : ℝ)).sum / corners.length] := by
  intro corners
  unfold polyhedral.face_reference
  simp only [LotC.id_run, LotC.id_pure, Bool.false_eq_true, if_false]
  generalize hl : Rs.slice tris _ _ = l at corners ⊢
  rw [← Array.forIn_toList]
  have hc : corners = l.toList.flatMap (fun t => t.face.toList) := by rw [← hl]
  clear_value corners
  subst hc
  let I : List (Array ℝ) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → Prop := fun pre s =>
    s.1 = (pre.map fun c => (Rs.idx c 0 : ℝ)).sum ∧ s.2.1 = (pre.map fun c => (Rs.idx c 1 : ℝ)).sum ∧ s.2.2.2.2.2.2 = pre.length
  generalize hr : (forIn (m := Id) l.toList ((0.0 : ℝ), (0.0 : ℝ), (Num.infinity : ℝ), (-Num.infinity : ℝ), (Num.infinity : ℝ), (-Num.infinity : ℝ), (0.0 : ℝ)) _) = r
  have key : I (l.toList.flatMap (fun t => t.face.toList)) r := by
    rw [← hr]
    refine n7_pre_id l.toList _ (fun pre s => I (pre.flatMap fun t => t.face.toList) s) ?_ [] ((0.0 : ℝ), (0.0 : ℝ), (Num.infinity : ℝ), (-Num.infinity : ℝ), (Num.infinity : ℝ), (-Num.infinity : ℝ), (0.0 : ℝ)) ⟨by norm_num, by norm_num, by norm_num⟩
    intro t _ pre s hs
    refine ⟨_, rfl, ?_⟩
    rw [List.flatMap_append, List.flatMap_singleton, ← Array.forIn_toList]
    refine n7_pre_id t.face.toList _ (fun pre' s => I ((pre.flatMap fun t => t.face.toList) ++ pre') s) ?_ [] _ (by simpa using hs)
    rintro c _ pre' s ⟨h1, h2, h3⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [h1]; simp [add_assoc]
    · simp only [h2]; simp [add_assoc]
    · simp only [h3]; push_cast [List.length_append, List.length_singleton]; norm_num [add_assoc]
  obtain ⟨k1, k2, k3⟩ := key
  show (if Num.eq r.2.2.2.2.2.2 (0.0 : ℝ) then #[(0.0 : ℝ), 0.0] else #[r.1 / r.2.2.2.2.2.2, r.2.1 / r.2.2.2.2.2.2]) = _
  rw [k1, k2, k3]
  by_cases z : l.toList.flatMap (fun t => t.face.toList) = []
  · rw [if_pos z, z]; norm_num
  · have : ((l.toList.flatMap (fun t => t.face.toList)).length : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, List.length_eq_zero_iff]; exact z
    rw [if_neg z, if_neg (by rw [num_eq]; norm_num at this ⊢; exact this)]

/-- What is written for the child of `ob_tran`: `proj=` and the projection asked, then each other parameter as it was given and in the
same order, but for those that belong to `ob_tran` itself, to the direction or to the datum. Nothing is added. -/
theorem n7_child_definition (target : String) (params : Gen.engine.Params) :
    ob_tran.child_definition (α := ℝ) target params = Rs.join (#["proj=" ++ target] ++
      ((Gen.engine.Params.entries (α := ℝ) params).filter fun e => e.1 ∉ ["proj", "break_cs2cs_recursion", "o_proj", "o_lat_p", "o_lon_p", "o_alpha",
        "o_lon_c", "o_lat_c", "o_lon_1", "o_lat_1", "o_lon_2", "o_lat_2", "inv", "axis", "datum", "geoc", "towgs84", "nadgrids", "geoidgrids"]).map
        fun e => match e.2 with | some text => e.1 ++ "=" ++ text | none => e.1) " " := by
  unfold ob_tran.child_definition
  simp only [LotC.id_run, LotC.id_pure]
  rw [← Array.forIn_toList]
  generalize Gen.engine.Params.entries (α := ℝ) params = l
  generalize hr : (forIn (m := Id) l.toList #["proj=" ++ target] _) = r
  show Rs.join r " " = _
  congr 1
  rw [← hr]
  obtain ⟨F, hF⟩ : ∃ F : List (String × Option String) → Array String, F = fun pre => #["proj=" ++ target] ++ ((pre.filter fun e => decide (e.1 ∉ ["proj", "break_cs2cs_recursion", "o_proj", "o_lat_p", "o_lon_p", "o_alpha",
        "o_lon_c", "o_lat_c", "o_lon_1", "o_lat_1", "o_lon_2", "o_lat_2", "inv", "axis", "datum", "geoc", "towgs84", "nadgrids", "geoidgrids"])).map
        fun e => match e.2 with | some text => e.1 ++ "=" ++ text | none => e.1).toArray := ⟨_, rfl⟩
  have out : ∀ pre k v, k ∈ ["proj", "break_cs2cs_recursion", "o_proj", "o_lat_p", "o_lon_p", "o_alpha",
        "o_lon_c", "o_lat_c", "o_lon_1", "o_lat_1", "o_lon_2", "o_lat_2", "inv", "axis", "datum", "geoc", "towgs84", "nadgrids", "geoidgrids"] → F pre = F (pre ++ [(k, v)]) := by
    intro pre k v hk
    rw [hF]
    simp only
    rw [List.filter_append, List.filter_cons, if_neg (by rw [decide_eq_true_eq, not_not]; exact hk)]; simp
  have kept : ∀ pre k v, k ∉ ["proj", "break_cs2cs_recursion", "o_proj", "o_lat_p", "o_lon_p", "o_alpha",
        "o_lon_c", "o_lat_c", "o_lon_1", "o_lat_1", "o_lon_2", "o_lat_2", "inv", "axis", "datum", "geoc", "towgs84", "nadgrids", "geoidgrids"] →
      (F pre).push (match v with | some text => k ++ "=" ++ text | none => k) = F (pre ++ [(k, v)]) := by
    intro pre k v hk
    rw [hF]
    simp only
    rw [List.filter_append, List.filter_cons, if_pos (by rw [decide_eq_true_eq]; exact hk)]
    cases v <;> (apply Array.toList_inj.mp; simp)
  refine (n7_pre_id l.toList _ (fun pre s => s = F pre) ?_ [] _ (by rw [hF]; simp)).trans ?_
  · rintro ⟨k, v⟩ _ pre s rfl
    by_cases hk : k ∈ ["proj", "break_cs2cs_recursion", "o_proj", "o_lat_p", "o_lon_p", "o_alpha",
        "o_lon_c", "o_lat_c", "o_lon_1", "o_lat_1", "o_lon_2", "o_lat_2", "inv", "axis", "datum", "geoc", "towgs84", "nadgrids", "geoidgrids"]
    · have o := out pre k v hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨_, rfl, o⟩
    · have o := kept pre k v hk
      simp only []
      split <;> first
        | (exfalso; simp at hk; done)
        | (cases v with
          | none => exact ⟨_, rfl, o⟩
          | some v => exact ⟨_, rfl, o⟩)
  · rw [hF]
    simp only []
    apply Array.toList_inj.mp
    simp

/-- `tmerczoned` is built exactly from a positive width in degrees and an ellipsoid and a scale that `tmerc` accepts; the step keeps the
width asked, and the zones are a million metres apart. -/
theorem n7_build_zoned (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ) (h : tmerczoned.build_zoned params frame = .ok step) :
    ∃ w t b, Gen.engine.Params.radians (α := ℝ) params "width" = .ok (some w) ∧ 0 < w ∧ Gen.tmerc.Tmerc.try_new frame.earth 0 0 frame.k0 0 0 = .ok t ∧
      step = Gen.engine.classic_step frame (tmerczoned.Zoned.toKernel
        (⟨t, w, 1000000 * Gen.ellipsoid.Ellipsoid.ra' frame.earth, Gen.ellipsoid.Ellipsoid.ra' frame.earth, b⟩ : tmerczoned.Zoned ℝ)) := by
  unfold tmerczoned.build_zoned at h
  obtain ⟨w, h1, h⟩ := LotC.bind_eq_ok h
  cases w with
  | none => cases h
  | some w =>
    simp only [LotA.throw_error, num_isFinite, num_ofScientific] at h
    by_cases c : 0 < w
    swap
    · rw [if_pos (by norm_num; linarith)] at h; cases h
    rw [if_neg (by norm_num; exact c)] at h
    obtain ⟨t, h2, h⟩ := LotC.bind_eq_ok h
    have h3 : Gen.tmerc.Tmerc.try_new frame.earth (0.0 : ℝ) 0.0 frame.k0 0.0 0.0 = .ok t := by
      revert h2
      cases Gen.tmerc.Tmerc.try_new frame.earth (0.0 : ℝ) 0.0 frame.k0 0.0 0.0 with
      | error e => intro h2; cases h2
      | ok a => intro h2; cases h2; rfl
    rw [show (0.0 : ℝ) = 0 by norm_num] at h3
    cases h
    exact ⟨w, t, _, h1, c, h3, by norm_num; rfl⟩

end ProjModel.Gen.projections
