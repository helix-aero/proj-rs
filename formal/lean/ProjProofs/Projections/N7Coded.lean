import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.geotiff.coded.s03

/-! # `decode_coded_samples`: one chunk per place of the image, one number per pixel and band -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.gridshift.geotiff.coded

open LotC

theorem n7_keep_c {β σ ε : Type} (l : List β) (f : β → σ → Except ε (ForInStep σ)) (P : σ → Prop)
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

theorem n7_out_c {ε β : Type} {c : Prop} [Decidable c] {x y : Except ε β} {r : β} {e : ε} (h : (if c then x else y) = .ok r) (hx : x = .error e) : ¬ c ∧ y = .ok r := by
  split_ifs at h with k
  · rw [hx] at h; cases h
  · exact ⟨k, h⟩

/-- `place` never changes the number of cells. -/
theorem n7_place_size_c (dest r chunk : Array ℝ) (width spp plane x0 y0 data_w copy_w copy_h : ℤ) (storage : tiles.Storage)
    (h : samples.place dest width spp storage plane x0 y0 data_w copy_w copy_h chunk = .ok r) : r.size = dest.size := by
  unfold samples.place at h
  obtain ⟨-, h⟩ := n7_out_c h rfl
  obtain ⟨d, h1, h⟩ := bind_eq_ok h
  cases h
  rw [← Array.forIn_toList] at h1
  refine n7_keep_c _ _ (fun s : Array ℝ => s.size = dest.size) ?_ _ _ rfl h1
  intro row s t hs e
  obtain ⟨d', h2, e⟩ := bind_eq_ok e
  cases e
  rw [← Array.forIn_toList] at h2
  refine n7_keep_c _ _ (fun s : Array ℝ => s.size = dest.size) ?_ _ _ hs h2
  intro col s t hs e
  obtain ⟨d', h3, e⟩ := bind_eq_ok e
  cases e
  rw [← Array.forIn_toList] at h3
  refine n7_keep_c _ _ (fun s : Array ℝ => s.size = dest.size) ?_ _ _ hs h3
  intro i s t hs e
  obtain ⟨-, e⟩ := n7_out_c e rfl
  cases e
  simpa using hs

/-- A coded image that is decoded has as many offsets as sizes and exactly one chunk per place of its geometry, and gives one number per
pixel and per band, never more than 64 Mi numbers. -/
theorem n7_decode_coded_samples (decoder d : Gen.outside.Decoder) (coded : tiles.Coded) (image : Whole) (out : Array ℝ)
    (h : decode_coded_samples decoder coded image = .ok (out, d)) :
    ∃ layout geo offsets counts, tiles.Geometry.new (α := ℝ) image.size (Gen.outside.Decoder.chunk_dimensions (α := ℝ) decoder) layout image.spp image.storage = .ok geo ∧
      offsets.size = counts.size ∧ tiles.Geometry.chunk_count (α := ℝ) geo = .ok (offsets.size : ℤ) ∧
      Gen.outside.Decoder.get_tag_u64_vec (α := ℝ) decoder (match layout with | .Tiles => .TileOffsets | .Strips => .StripOffsets) = .ok offsets ∧
      Gen.outside.Decoder.get_tag_u64_vec (α := ℝ) decoder (match layout with | .Tiles => .TileByteCounts | .Strips => .StripByteCounts) = .ok counts ∧
      (out.size : ℤ) = geo.width * geo.height * geo.spp ∧ geo.width * geo.height * geo.spp ≤ 67108864 ∧ d = decoder := by
  unfold decode_coded_samples at h
  simp only at h
  generalize (if (Gen.outside.Decoder.get_tag_u32 (α := ℝ) decoder Gen.outside.Tag.TileWidth).toOption.isSome = true then tiles.Layout.Tiles else tiles.Layout.Strips) = layout at h
  have err : ∀ {β : Type} (x : Except Unit β) (a : β), Except.mapError (fun (_ : Unit) => ()) x = .ok a → x = .ok a := by
    intro β x a h; cases x <;> cases h; rfl
  have times : ∀ a n x : ℤ, Rs.checkedI 0 n a = some x → x = a := by intro a n x h; unfold Rs.checkedI at h; split_ifs at h; cases h; rfl
  obtain ⟨geo, g1, h'⟩ := bind_eq_ok h
  clear h
  obtain ⟨offsets, g2, h⟩ := bind_eq_ok h'
  clear h'
  obtain ⟨counts, g3, h'⟩ := bind_eq_ok h
  clear h
  rcases ite_eq_iff.mp h' with ⟨same, h⟩ | ⟨same, h⟩
  swap
  · clear h'
    obtain ⟨no, -⟩ := n7_out_c h rfl
    exact absurd no (by simpa using same)
  clear h'
  obtain ⟨n, g4, h'⟩ := bind_eq_ok h
  clear h
  obtain ⟨eqn, h⟩ := n7_out_c h' rfl
  clear h'
  obtain ⟨len, h3, h'⟩ := bind_eq_ok h
  clear h
  obtain ⟨big, h⟩ := n7_out_c h' rfl
  clear h'
  obtain ⟨dest, h4, h'⟩ := bind_eq_ok h
  clear h
  cases h'
  have h3' : (Rs.checkedI 0 (2 ^ 64 - 1) (geo.width * geo.height)).bind (fun pixels => Rs.checkedI 0 (2 ^ 64 - 1) (pixels * geo.spp)) = some len := by
    revert h3; generalize (Rs.checkedI 0 (2 ^ 64 - 1) (geo.width * geo.height)).bind _ = o; intro h3; cases o <;> cases h3; rfl
  obtain ⟨px, q1, q2⟩ := Option.bind_eq_some_iff.mp h3'
  have l0 : 0 ≤ len := by unfold Rs.checkedI at q2; split_ifs at q2 with c; cases q2; exact c.1
  have e1 := times _ _ _ q1
  have e2 := times _ _ _ q2
  rw [e1] at e2
  have sz : out.size = len.toNat := by
    rw [← Array.forIn_toList] at h4
    refine n7_keep_c _ _ (fun s : Array ℝ => s.size = len.toNat) ?_ _ _ (by simp) h4
    rintro ⟨i, o, c⟩ s t hs e
    obtain ⟨_, -, e⟩ := bind_eq_ok e
    obtain ⟨_, -, e⟩ := bind_eq_ok e
    obtain ⟨_, -, e⟩ := bind_eq_ok e
    obtain ⟨d', h5, e⟩ := bind_eq_ok e
    cases e
    exact (n7_place_size_c _ _ _ _ _ _ _ _ _ _ _ _ h5).trans hs
  refine ⟨layout, geo, offsets, counts, g1, by simpa using same, ?_, ?_, ?_, by rw [sz, ← e2]; omega, by rw [← e2]; omega, rfl⟩
  · rw [g4]; simp at eqn; rw [eqn]
  · have := err _ _ g2; cases layout <;> exact this
  · have := err _ _ g3; cases layout <;> exact this

end ProjModel.Gen.projections.gridshift.geotiff.coded
