import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s03

/-! # `crs`, `engine`: what is accepted

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6CrsChecks

open Gen.crs LotC

variable {α : Type} [Num α]

theorem of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | ok b => cases h; rfl
  | error e => cases h

/-- An operation is said to have no inverse exactly when its inverse, tried on the point 0, 0, answers that there is none;
any other error on this point is not taken for the lack of an inverse. -/
theorem n6_has_inverse (o : Gen.engine.Operation α) :
    o.has_inverse = false ↔ o.inverse (Gen.engine.Coord.xy 0.0 0.0) = .error .NoInverse := by
  unfold Gen.engine.Operation.has_inverse
  show (!(match o.inverse (Gen.engine.Coord.xy 0.0 0.0) with | .error .NoInverse => true | _ => false)) = false ↔ _
  cases o.inverse (Gen.engine.Coord.xy (α := α) 0.0 0.0) with
  | ok c => simp
  | error e => cases e <;> simp

/-- A code accepted: the CRS is loaded and its text gives an operation, one that goes from angles to lengths when the CRS
is projected; or the code has a horizontal component, and nothing more is said of this case. -/
theorem n6_check_epsg (code : Int) (u : Unit) (h : check_epsg (α := α) code = .ok u) :
    has_horizontal_component (α := α) code = true ∨
      ∃ l op, Gen.projdb.with_db (α := α) (fun c => load_crs (α := α) c code) = .ok l ∧ Gen.engine.Operation.create (α := α) l.definition = .ok op ∧
        (l.kind = .Projected → op.angular_input false = true ∧ op.angular_output false = false) := by
  unfold check_epsg at h
  extract_lets l0 jp at h
  have q : ∀ l, jp () l = .ok u → ∃ op, Gen.engine.Operation.create (α := α) l.definition = .ok op ∧
        (l.kind = .Projected → op.angular_input false = true ∧ op.angular_output false = false) := by
    intro l h
    unfold jp at h
    beta_reduce at h
    obtain ⟨op, h1, h⟩ := bind_eq_ok h
    refine ⟨op, of_mapError h1, fun hk => ?_⟩
    dsimp only at h
    rw [hk] at h
    dsimp only at h
    split at h
    · next c => exact ⟨c.1, by simpa using c.2⟩
    · cases h
  clear_value jp
  split at h
  · next l hl =>
    obtain ⟨op, h1, h2⟩ := q l h
    exact .inr ⟨l, op, hl, h1, h2⟩
  · split at h
    · next c => exact .inl c
    · cases h

/-- A CRS put in a pair is a geodetic, a projected or a compound one, read by the function of its table. -/
theorem n6_bound_of (c : Gen.outside.Connection α) (code : Int) (b : Bound α) (h : bound_of c code = .ok b) :
    (∃ t, geodetic_bound c code t = .ok b) ∨ projected_bound c code = .ok b ∨ ((bound_of.deep (α := α) Rs.loopFuel) ()).crs_compound_bound c code = .ok b := by
  unfold bound_of bound_of.once at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · split at h
    · exact .inl ⟨_, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · cases h
  · cases h

/-- A topocentric CRS accepted: each of its words but `proj=` and `type=crs` is put once in the pipeline that is tried,
after the pipeline when it tells the figure of the Earth, at its end when it does not; none is lost. -/
theorem n6_check_topocentric (d : String) (u : Unit) (h : check_topocentric (α := α) d = .ok u) :
    ∃ (figure origin : Array String) (op : Gen.engine.Operation α),
      Gen.engine.Operation.create (α := α) ("+proj=pipeline " ++ Rs.join figure " " ++ " +step +proj=cart +step +proj=topocentric " ++ Rs.join origin " ") = .ok op ∧
      (figure.toList ++ origin.toList).Perm ((Rs.words d).toList.filter fun w =>
        !(Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "proj=") || decide (Rs.trimStartMatches w (Rs.pChar '+') = "type=crs"))) := by
  unfold check_topocentric at h
  dsimp only at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨op, h1, h⟩ := bind_eq_ok h
  refine ⟨r.1, r.2, op, of_mapError h1, ?_⟩
  refine array_inv_e (Rs.words d) _ r _ (fun n (s : Array String × Array String) => (s.1.toList ++ s.2.toList).Perm (((Rs.words d).toList.take n).filter fun w =>
        !(Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "proj=") || decide (Rs.trimStartMatches w (Rs.pChar '+') = "type=crs"))))
    (fun (s : Array String × Array String) => (s.1.toList ++ s.2.toList).Perm ((Rs.words d).toList.filter fun w =>
        !(Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "proj=") || decide (Rs.trimStartMatches w (Rs.pChar '+') = "type=crs")))) ?_ ?_ ?_ hr
  · simp
  · intro s hs
    have e : (Rs.words d).toList.take (Rs.words d).size = (Rs.words d).toList := List.take_of_length_le (by simp)
    rw [e] at hs; exact hs
  · intro i hi s t hs ht
    have e : (Rs.words d).toList.take (i + 1) = (Rs.words d).toList.take i ++ [(Rs.words d)[i]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
    split at ht
    · next c =>
      cases ht
      dsimp only
      rw [e, List.filter_append]
      have : (!(Rs.startsWith (Rs.trimStartMatches (Rs.words d)[i] (Rs.pChar '+')) (Rs.pStr "proj=") || decide (Rs.trimStartMatches (Rs.words d)[i] (Rs.pChar '+') = "type=crs"))) = false := by
        rcases c with c | c <;> simp [c]
      simp only [List.filter_cons, this, Bool.false_eq_true, if_false, List.filter_nil, List.append_nil]
      exact hs
    · next c =>
      rw [not_or] at c
      have k : (!(Rs.startsWith (Rs.trimStartMatches (Rs.words d)[i] (Rs.pChar '+')) (Rs.pStr "proj=") || decide (Rs.trimStartMatches (Rs.words d)[i] (Rs.pChar '+') = "type=crs"))) = true := by
        simp [c.1, c.2]
      split at ht <;> cases ht <;> dsimp only <;> rw [e, List.filter_append] <;> simp only [List.filter_cons, k, if_true, List.filter_nil, Array.toList_push]
      · rw [List.append_assoc]
        exact (List.Perm.append_left _ List.perm_append_comm).trans (by rw [← List.append_assoc]; exact hs.append_right _)
      · rw [← List.append_assoc]; exact hs.append_right _

end ProjModel.N6CrsChecks
