import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.proj_iso.s04
import ProjModel.Gen.iso19111.projstring.s03

/-! # `projstring` and `proj_iso`: the unit steps, the order of the words of `ob_tran`, the horizontal part -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Small
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.model LotC

variable {α : Type} [Num α]

/-- `angular_unit_step`: it reads the angular unit of the system and gives radians; a height unit is read exactly when there is a
third axis, and then `+z_out=m` is written with it: the units come in pairs. -/
theorem n3_angular_unit_step (g : GeographicCRS α) (s : String) (h : projstring.angular_unit_step g = some s) :
    ∃ u, projstring.angular_text g = some u ∧ match Rs.getO g.coordinate_system.axes 2 with
      | some z => s = "+proj=unitconvert +xy_in=" ++ u ++ " +z_in=" ++ projstring.linear_out_name z.unit ++ " +xy_out=rad +z_out=m"
      | none => s = "+proj=unitconvert +xy_in=" ++ u ++ " +xy_out=rad" := by
  unfold projstring.angular_unit_step at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, k, h⟩ := h
  refine ⟨u, k, ?_⟩
  change (match Rs.getO g.coordinate_system.axes 2 with | some z => _ | none => _) = _ at h
  cases e : Rs.getO g.coordinate_system.axes 2 with
  | none => rw [e] at h; injection h with h; exact h.symm
  | some z => rw [e] at h; injection h with h; exact h.symm

/-- `angular_z_to_radians`: it reads the angular unit of the system and the unit of its height, metres without a third axis, and
gives radians and metres. -/
theorem n3_angular_z (g : GeographicCRS α) (s : String) (h : projstring.angular_z_to_radians g = some s) :
    ∃ u, projstring.angular_text g = some u ∧ s = "+proj=unitconvert +xy_in=" ++ u ++ " +z_in=" ++
      (match Rs.getO g.coordinate_system.axes 2 with | some z => projstring.linear_out_name z.unit | none => "m") ++
      " +xy_out=rad +z_out=m" := by
  unfold projstring.angular_z_to_radians at h
  obtain ⟨u, k, h⟩ := Option.map_eq_some_iff.1 h
  refine ⟨u, k, h.symm.trans ?_⟩
  change _ ++ (Option.map _ (Rs.getO g.coordinate_system.axes 2)).getD _ ++ _ = _
  cases Rs.getO g.coordinate_system.axes 2 <;> rfl

/-- `horizontal_part`: what it finds is never a compound nor a bound CRS, however deep they are nested. -/
theorem n3_horizontal_part (c d : Crs α) (h : Gen.proj_iso.horizontal_part c = some d) :
    (∀ k, d ≠ .Compound k) ∧ ∀ b, d ≠ .Bound b := by
  have k : ∀ n (c : Crs α), Gen.proj_iso.horizontal_part.deep n c = some d → (∀ k, d ≠ .Compound k) ∧ ∀ b, d ≠ .Bound b := by
    intro n
    induction n with
    | zero => intro c h; cases h
    | succ n ih =>
      intro c h
      change Gen.proj_iso.horizontal_part.once (Gen.proj_iso.horizontal_part.deep n) c = some d at h
      unfold Gen.proj_iso.horizontal_part.once at h
      cases c with
      | Compound c =>
        dsimp only at h
        split at h
        · exact ih _ h
        · cases h
      | Bound b => exact ih _ h
      | _ => cases h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  exact k (Rs.loopFuel + 1) c h

def isHead (w : String) : Bool := decide (w ≠ "+over") && (decide (w = "+proj=ob_tran") || Rs.startsWith w (Rs.pStr "+o_proj="))

/-- A word whose value is a number is written again as `proj_number` writes it; any other word is kept. -/
def renumber (α : Type) [Num α] (w : String) : String :=
  ((Rs.splitOnce w (Rs.pChar '=')).bind fun kv => Option.map (fun (x : α) => kv.1 ++ "=" ++ pipeline.proj_number x)
    (Rs.parseF kv.2 : Except Unit α).toOption).getD w

/-- **`normalize_ob_tran`** loses no word: first `+proj=ob_tran` and `+o_proj=`, in their order, then `+over` once if it is there,
then all the others in their order, with their numbers written the PROJ way. -/
theorem n3_normalize_ob_tran (text : String) :
    projstring.normalize_ob_tran (α := α) text = Rs.join ((((Rs.words text).toList.filter isHead) ++
      (if "+over" ∈ (Rs.words text).toList then ["+over"] else []) ++
      ((Rs.words text).toList.filter fun w => !(isHead w) && decide (w ≠ "+over")).map (renumber α)).toArray) " " := by
  unfold projstring.normalize_ob_tran
  simp only [id_run, id_pure, id_bind]
  generalize hf : (forIn (Rs.words text) ((#[], false, #[]) : Array String × Bool × Array String) _ : Id (Array String × Bool × Array String)) = s
  have k : (fun (s : Array String × Bool × Array String) => s.1.toList = (Rs.words text).toList.filter isHead ∧
      (s.2.1 = true ↔ "+over" ∈ (Rs.words text).toList) ∧
      s.2.2.toList = ((Rs.words text).toList.filter fun w => !(isHead w) && decide (w ≠ "+over")).map (renumber α)) s := by
    rw [← hf]
    refine array_inv (Rs.words text) (#[], false, #[]) _ (fun i (s : Array String × Bool × Array String) => s.1.toList = ((Rs.words text).toList.take i).filter isHead ∧
      (s.2.1 = true ↔ "+over" ∈ (Rs.words text).toList.take i) ∧
      s.2.2.toList = (((Rs.words text).toList.take i).filter fun w => !(isHead w) && decide (w ≠ "+over")).map (renumber α)) _
      (by exact ⟨rfl, by simp, rfl⟩) (fun s h => by rwa [List.take_of_length_le (by simp)] at h) ?_
    rintro i hi ⟨a, b, c⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have e : (Rs.words text).toList.take (i + 1) = (Rs.words text).toList.take i ++ [(Rs.words text)[i]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; rfl
    rw [e]
    generalize (Rs.words text)[i] = w
    right
    split
    · exact ⟨_, rfl, by simp [h1, isHead], by simp, by simp [h3, isHead]⟩
    · exact ⟨_, rfl, by simp [h1, isHead], by simp [h2], by simp [h3, isHead]⟩
    · rename_i n1 n2
      have m1 : w ≠ "+over" := n1
      have m2 : w ≠ "+proj=ob_tran" := n2
      split
      · rename_i q
        exact ⟨_, rfl, by simp [h1, isHead, m1, q], by simp [h2, m1.symm], by simp [h3, isHead, m1, q]⟩
      · rename_i q
        refine ⟨_, rfl, by simp [h1, isHead, m1, m2, q], by simp [h2, m1.symm], ?_⟩
        simp [h3, isHead, m1, m2, q]
        rfl
  obtain ⟨a, b, c⟩ := s
  obtain ⟨h1, h2, h3⟩ := k
  dsimp only at h1 h2 h3 ⊢
  rw [← h1, ← h3]
  by_cases o : b = true
  · rw [ite_eq_left o, ite_eq_left (h2.mp o)]
    congr 1
    apply Array.toList_inj.mp; simp
  · rw [ite_eq_right o, ite_eq_right (fun x => o (h2.mpr x))]
    congr 1
    apply Array.toList_inj.mp; simp

end ProjModel.N3Small
