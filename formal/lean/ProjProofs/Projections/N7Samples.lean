import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.geotiff.samples.s03

/-! # `decode_samples`: how many numbers an image of a TIFF gives -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.gridshift.geotiff.samples

open LotC

theorem n7_keep_e {β σ ε : Type} (l : List β) (f : β → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (hf : ∀ a s t, P s → f a s = .ok t → (match t with | .yield s' => P s' | .done s' => P s')) :
    ∀ s r, P s → forIn l s f = .ok r → P r := by
  induction l with
  | nil => intro s r h e; cases e; exact h
  | cons a l ih =>
    intro s r h e
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e2⟩ := bind_eq_ok e
    have h1 := hf a s t h e1
    cases t with
    | done s' => cases e2; exact h1
    | yield s' => exact ih s' r h1 e2

theorem n7_out {ε β : Type} {c : Prop} [Decidable c] {x y : Except ε β} {r : β} {e : ε} (h : (if c then x else y) = .ok r) (hx : x = .error e) : ¬ c ∧ y = .ok r := by
  split_ifs at h with k
  · rw [hx] at h; cases h
  · exact ⟨k, h⟩

/-- `place` never changes the number of cells. -/
theorem n7_place_size (dest r chunk : Array ℝ) (width spp plane x0 y0 data_w copy_w copy_h : ℤ) (storage : tiles.Storage)
    (h : place dest width spp storage plane x0 y0 data_w copy_w copy_h chunk = .ok r) : r.size = dest.size := by
  unfold place at h
  obtain ⟨-, h⟩ := n7_out h rfl
  obtain ⟨d, h1, h⟩ := bind_eq_ok h
  cases h
  rw [← Array.forIn_toList] at h1
  refine n7_keep_e _ _ (fun s : Array ℝ => s.size = dest.size) ?_ _ _ rfl h1
  intro row s t hs e
  obtain ⟨d', h2, e⟩ := bind_eq_ok e
  cases e
  rw [← Array.forIn_toList] at h2
  refine n7_keep_e _ _ (fun s : Array ℝ => s.size = dest.size) ?_ _ _ hs h2
  intro col s t hs e
  obtain ⟨d', h3, e⟩ := bind_eq_ok e
  cases e
  rw [← Array.forIn_toList] at h3
  refine n7_keep_e _ _ (fun s : Array ℝ => s.size = dest.size) ?_ _ _ hs h3
  intro i s t hs e
  obtain ⟨-, e⟩ := n7_out e rfl
  cases e
  simpa using hs

/-- An image that is decoded gives one number per pixel and per band, never more than 64 Mi numbers, whatever the size of its tiles: the
size is checked before the memory is taken. -/
theorem n7_decode_samples (decoder d : Gen.outside.Decoder) (width height spp : ℤ) (storage : tiles.Storage) (out : Array ℝ)
    (h : decode_samples decoder width height spp storage = .ok (out, d)) :
    0 ≤ width ∧ 0 ≤ height ∧ (out.size : ℤ) = width * height * spp ∧ width * height * spp ≤ 67108864 ∧ d = decoder := by
  unfold decode_samples at h
  obtain ⟨-, h⟩ := n7_out h rfl
  obtain ⟨per, -, h⟩ := bind_eq_ok h
  have fit : ∀ (a b : ℤ) (n : ℤ) (x : ℤ), Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ a ∧ a ≤ n then Except.ok a else Except.error ()) = .ok x → x = a ∧ 0 ≤ a := by
    intro a b n x h; split_ifs at h with c <;> cases h; exact ⟨rfl, c.1⟩
  have times : ∀ a n x : ℤ, Rs.checkedI 0 n a = some x → x = a := by intro a n x h; unfold Rs.checkedI at h; split_ifs at h; cases h; rfl
  rcases ite_eq_iff.mp h with ⟨-, h'⟩ | ⟨-, h'⟩
  on_goal 1 => obtain ⟨planes, -, h'⟩ := bind_eq_ok h'
  all_goals
    clear h
    obtain ⟨total, -, h⟩ := bind_eq_ok h'
    clear h'
    obtain ⟨w, h1, h'⟩ := bind_eq_ok h
    clear h
    obtain ⟨hh, h2, h⟩ := bind_eq_ok h'
    clear h'
    obtain ⟨len, h3, h'⟩ := bind_eq_ok h
    clear h
    obtain ⟨big, h⟩ := n7_out h' rfl
    clear h'
    obtain ⟨dest, h4, h'⟩ := bind_eq_ok h
    clear h
    cases h'
    obtain ⟨rfl, w0⟩ := fit _ 0 _ _ h1
    obtain ⟨rfl, hh0⟩ := fit _ 0 _ _ h2
    have h3' : (Rs.checkedI 0 (2 ^ 64 - 1) (w * hh)).bind (fun pixels => Rs.checkedI 0 (2 ^ 64 - 1) (pixels * spp)) = some len := by
      revert h3; generalize (Rs.checkedI 0 (2 ^ 64 - 1) (w * hh)).bind _ = o; intro h3; cases o <;> cases h3; rfl
    obtain ⟨px, q1, q2⟩ := Option.bind_eq_some_iff.mp h3'
    have l0 : 0 ≤ len := by unfold Rs.checkedI at q2; split_ifs at q2 with c; cases q2; exact c.1
    have e1 := times _ _ _ q1
    have e2 := times _ _ _ q2
    rw [e1] at e2
    have sz : out.size = len.toNat := by
      rw [← Array.forIn_toList] at h4
      refine n7_keep_e _ _ (fun s : Array ℝ => s.size = len.toNat) ?_ _ _ (by simp) h4
      intro i s t hs e
      iterate 7 (obtain ⟨_, -, e⟩ := bind_eq_ok e)
      obtain ⟨d', h5, e⟩ := bind_eq_ok e
      cases e
      exact (n7_place_size _ _ _ _ _ _ _ _ _ _ _ _ h5).trans hs
    exact ⟨w0, hh0, by rw [sz, ← e2]; omega, by rw [← e2]; omega, rfl⟩

end ProjModel.Gen.projections.gridshift.geotiff.samples
