import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.geotiff.s07

/-! # The images of a TIFF whose tiles stay in the file, as the source reads them -/

set_option linter.unusedSectionVars false

namespace ProjModel.U6Images

open Gen.projections.gridshift Gen.projections.gridshift.geotiff Gen.projections.gridshift.geotiff.ifd Gen.projections.tiff_codec Gen.outside

variable {α : Type} [Num α]

/-- What the images from `decoder` on give, when `n` were read before. A list of images: the last one is the one after which the file has no other, or none that can be found, or the one before the first
that is not valid. Nothing: an image is met that is not read by tile. -/
inductive U6Walk (file : Gen.grid_file.GridFile α) (order : ByteOrder) : Decoder → ℕ → Option (List (RawIfd α)) → Prop
  | last (decoder after : Decoder) (n : ℕ) (image : RawIfd α) : read_ifd decoder (.Lazy file order n) = .ok (image, after) →
      (after.more_images (α := α) = false ∨ after.next_image (α := α) = .error ()) → U6Walk file order decoder n (some [image])
  | next (decoder after there : Decoder) (n : ℕ) (image : RawIfd α) (rest : Option (List (RawIfd α))) : read_ifd decoder (.Lazy file order n) = .ok (image, after) →
      after.more_images (α := α) = true → after.next_image (α := α) = .ok there → U6Walk file order there (n + 1) rest → U6Walk file order decoder n (rest.map (image :: ·))
  | invalid (decoder : Decoder) (n : ℕ) : read_ifd decoder (.Lazy file order n) = .error .Invalid → 0 < n → U6Walk file order decoder n (some [])
  | whole (decoder : Decoder) (n : ℕ) : read_ifd decoder (.Lazy file order n) = .error .NotLazy → U6Walk file order decoder n none

abbrev U6State (α : Type) := Option (Option (Array (RawIfd α))) × Decoder × Array (RawIfd α)

/-- One round of the loop. -/
def u6_step (file : Gen.grid_file.GridFile α) (order : ByteOrder) (decoder : Decoder) (out : Array (RawIfd α)) : Except Unit (ForInStep (U6State α)) :=
  match read_ifd decoder (.Lazy file order out.size) with
  | .ok (image, after) =>
    if after.more_images (α := α) = true then
      match after.next_image (α := α) with
      | .ok there => .ok (.yield (none, there, out.push image))
      | .error _ => .ok (.done (none, after, out.push image))
    else .ok (.done (none, after, out.push image))
  | .error .NotLazy => .ok (.done (some none, decoder, out))
  | .error .Invalid => if out.size = 0 then .error () else .ok (.done (none, decoder, out))

def u6_answer (s : U6State α) : Option (Array (RawIfd α)) := match s.1 with
  | some r => r
  | none => some s.2.2

theorem u6_rounds {β : Type} (file : Gen.grid_file.GridFile α) (order : ByteOrder) (body : β → U6State α → Except Unit (ForInStep (U6State α)))
    (hb : ∀ i d out, body i (none, d, out) = u6_step file order d out) (l : List β) : ∀ (decoder : Decoder) (out : Array (RawIfd α)),
    (forIn l (none, decoder, out) body = .error () → out.size = 0 ∧ read_ifd decoder (.Lazy file order 0) = .error .Invalid) ∧
      ∀ s, forIn l (none, decoder, out) body = .ok s →
        (∃ r, U6Walk file order decoder out.size r ∧ u6_answer s = r.map fun l => out ++ l.toArray) ∨ ∃ all, u6_answer s = some all ∧ all.size = out.size + l.length := by
  induction l with
  | nil =>
    intro decoder out
    refine ⟨fun h => (by cases h), fun s h => ?_⟩
    rw [List.forIn_nil] at h
    cases h
    exact .inr ⟨out, rfl, rfl⟩
  | cons a l ih =>
    intro decoder out
    rw [List.forIn_cons, hb]
    unfold u6_step
    cases hr : read_ifd decoder (.Lazy file order out.size) with
    | error e =>
      cases e with
      | NotLazy =>
        refine ⟨fun h => (by cases h), fun s h => ?_⟩
        cases h
        exact .inl ⟨none, .whole decoder _ hr, rfl⟩
      | Invalid =>
        dsimp only
        by_cases z : out.size = 0
        · rw [ite_eq_left z]
          refine ⟨fun _ => ⟨z, ?_⟩, fun s h => (by cases h)⟩
          rw [z] at hr; exact hr
        · rw [ite_eq_right z]
          refine ⟨fun h => (by cases h), fun s h => ?_⟩
          cases h
          exact .inl ⟨some [], .invalid decoder _ hr (by omega), by simp [u6_answer]⟩
    | ok p =>
      obtain ⟨image, after⟩ := p
      dsimp only
      by_cases m : after.more_images (α := α) = true
      swap
      · rw [ite_eq_right m]
        refine ⟨fun h => (by cases h), fun s h => ?_⟩
        cases h
        exact .inl ⟨some [image], .last decoder after _ image hr (.inl (by simpa using m)), by simp [u6_answer]⟩
      rw [ite_eq_left m]
      cases hn : after.next_image (α := α) with
      | error e =>
        refine ⟨fun h => (by cases h), fun s h => ?_⟩
        cases h
        exact .inl ⟨some [image], .last decoder after _ image hr (.inr hn), by simp [u6_answer]⟩
      | ok there =>
        obtain ⟨h1, h2⟩ := ih there (out.push image)
        refine ⟨fun h => ?_, fun s h => ?_⟩
        · have := (h1 h).1; simp at this
        · rcases h2 s h with ⟨r, h3, h4⟩ | ⟨all, h3, h4⟩
          · rw [Array.size_push] at h3
            refine .inl ⟨r.map (image :: ·), .next decoder after there _ image r hr m hn h3, ?_⟩
            rw [h4]
            cases r <;> simp
          · refine .inr ⟨all, h3, ?_⟩
            rw [h4, Array.size_push, List.length_cons]; omega

theorem u6_walk_rounds {β : Type} (file : Gen.grid_file.GridFile α) (order : ByteOrder) (body : β → U6State α → Except Unit (ForInStep (U6State α)))
    (hb : ∀ i d out, body i (none, d, out) = u6_step file order d out) (decoder : Decoder) (n : ℕ) (r : Option (List (RawIfd α))) (w : U6Walk file order decoder n r) :
    ∀ (l : List β) (out : Array (RawIfd α)), out.size = n → ∃ s, forIn l (none, decoder, out) body = .ok s ∧
      (u6_answer s = (r.map fun l => out ++ l.toArray) ∨ ∃ all, u6_answer s = some all ∧ all.size = out.size + l.length) := by
  induction w with
  | last decoder after n image hr hl =>
    intro l out ho
    cases l with
    | nil => exact ⟨_, rfl, .inr ⟨out, rfl, rfl⟩⟩
    | cons a l =>
      refine ⟨(none, after, out.push image), ?_, .inl (by simp [u6_answer])⟩
      rw [List.forIn_cons, hb]
      unfold u6_step
      rw [ho, hr]
      dsimp only
      rcases hl with hl | hl
      · rw [ite_eq_right (by simp [hl])]; rfl
      · rw [hl]; split <;> rfl
  | next decoder after there n image rest hr hm hn w ih =>
    intro l out ho
    cases l with
    | nil => exact ⟨_, rfl, .inr ⟨out, rfl, rfl⟩⟩
    | cons a l =>
      obtain ⟨s, h1, h2⟩ := ih l (out.push image) (by rw [Array.size_push, ho])
      refine ⟨s, ?_, ?_⟩
      · rw [List.forIn_cons, hb]
        unfold u6_step
        rw [ho, hr]
        dsimp only
        rw [ite_eq_left hm, hn]
        exact h1
      · rcases h2 with h2 | ⟨all, h2, h3⟩
        · left; rw [h2]; cases rest <;> simp
        · right; refine ⟨all, h2, ?_⟩; rw [h3, Array.size_push, List.length_cons]; omega
  | invalid decoder n hr hp =>
    intro l out ho
    cases l with
    | nil => exact ⟨_, rfl, .inr ⟨out, rfl, rfl⟩⟩
    | cons a l =>
      refine ⟨(none, decoder, out), ?_, .inl (by simp [u6_answer])⟩
      rw [List.forIn_cons, hb]
      unfold u6_step
      rw [ho, hr]
      dsimp only
      rw [ite_eq_right (by omega)]; rfl
  | whole decoder n hr =>
    intro l out ho
    cases l with
    | nil => exact ⟨_, rfl, .inr ⟨out, rfl, rfl⟩⟩
    | cons a l =>
      refine ⟨(some none, decoder, out), ?_, .inl rfl⟩
      rw [List.forIn_cons, hb]
      unfold u6_step
      rw [ho, hr]; rfl

theorem u6_ok_bind {ε β γ : Type} (x : β) (f : β → Except ε γ) : (Except.ok x >>= f) = f x := rfl

/-- The file that cannot be opened: its first two bytes, its whole, or the first directory of a TIFF is not there. The read is then an error. -/
theorem u6_images_closed (file : Gen.grid_file.GridFile α)
    (h : (∃ e, file.read_at 0 2 = .error e) ∨ whole_file file = .error () ∨ ∃ bytes, whole_file file = .ok bytes ∧ Decoder.of (α := α) bytes = .error ()) :
    load_lazy_images_written file = .error () := by
  unfold load_lazy_images_written
  dsimp only
  cases hr : ((Except.ok file).toOption.getD default : Gen.grid_file.GridFile α).read_at (α := α) 0 2 with
  | error e => rfl
  | ok p =>
    obtain ⟨head, after⟩ := p
    dsimp only
    rcases h with ⟨e, h⟩ | h | ⟨bytes, h1, h2⟩
    · rw [show ((Except.ok file).toOption.getD default : Gen.grid_file.GridFile α) = file from rfl, h] at hr; cases hr
    · rw [h]; rfl
    · rw [h1]
      simp only [Except.mapError, Except.map, u6_ok_bind, h2]
      rfl

/-- What the loop gives, once the file is open. -/
def U6Gives (file : Gen.grid_file.GridFile α) (order : ByteOrder) (decoder : Decoder) (res : Except Unit (Option (Array (RawIfd α)))) : Prop :=
  (res = .error () ↔ read_ifd decoder (.Lazy file order 0) = .error .Invalid) ∧
    (∀ x, res = .ok x → (∃ r, U6Walk file order decoder 0 r ∧ x = r.map List.toArray) ∨ ∃ all, x = some all ∧ all.size = 1000000) ∧
    ∀ r, U6Walk file order decoder 0 r → res = .ok (r.map List.toArray) ∨ ∃ all, res = .ok (some all) ∧ all.size = 1000000

theorem u6_run (file : Gen.grid_file.GridFile α) (order : ByteOrder) (decoder : Decoder) (l : List ℕ) (hl : l.length = 1000000) (body : ℕ → U6State α → Except Unit (ForInStep (U6State α)))
    (K : U6State α → Except Unit (Option (Array (RawIfd α)))) (hb : ∀ i d out, body i (none, d, out) = u6_step file order d out) (hK : ∀ s, K s = .ok (u6_answer s)) :
    U6Gives file order decoder (forIn l (none, decoder, #[]) body >>= K) := by
  obtain ⟨g1, g2⟩ := u6_rounds file order body hb l decoder #[]
  have g3 := fun r w => u6_walk_rounds file order body hb decoder 0 r w l #[] rfl
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun x h => ?_, fun r w => ?_⟩
  · cases hf : forIn l (none, decoder, #[]) body with
    | error e => exact (g1 hf).2
    | ok s => rw [hf, u6_ok_bind, hK] at h; cases h
  · obtain ⟨a, l, rfl⟩ : ∃ a l', l = a :: l' := by
      cases l with
      | nil => simp at hl
      | cons a l => exact ⟨a, l, rfl⟩
    rw [List.forIn_cons, hb]
    unfold u6_step
    rw [show (#[] : Array (RawIfd α)).size = 0 from rfl]
    have h' : read_ifd decoder (.Lazy file order ((0 : ℕ) : ℤ)) = .error .Invalid := h
    rw [h']
    rfl
  · cases hf : forIn l (none, decoder, #[]) body with
    | error e => rw [hf] at h; cases h
    | ok s =>
      rw [hf, u6_ok_bind, hK] at h
      injection h with h
      subst h
      rcases g2 s hf with ⟨r, h1, h2⟩ | ⟨all, h1, h2⟩
      · refine .inl ⟨r, h1, h2.trans ?_⟩
        cases r <;> simp
      · refine .inr ⟨all, h1, h2.trans ?_⟩
        rw [hl]; exact Nat.zero_add _
  · obtain ⟨s, h1, h2⟩ := g3 r w
    rw [h1, u6_ok_bind, hK]
    rcases h2 with h2 | ⟨all, h2, h3⟩
    · left; rw [h2]; cases r <;> simp
    · right; refine ⟨all, by rw [h2], h3.trans ?_⟩
      rw [hl]; exact Nat.zero_add _

/-- The images of a file that opens, in the byte order that its first two bytes say (`MM` for the big one). The read is refused exactly when the first image is not valid. Otherwise it gives the images of
`U6Walk`, in order, or nothing when one of them is not read by tile; and every walk is what it gives. The model stops after a million images, the program does not. -/
theorem u6_images (file : Gen.grid_file.GridFile α) (head : Array ℤ) (after : Gen.grid_file.GridFile α) (bytes : Array ℤ) (decoder : Decoder)
    (h1 : file.read_at 0 2 = .ok (head, after)) (h2 : whole_file file = .ok bytes) (h3 : Decoder.of (α := α) bytes = .ok decoder) :
    let order := if head = #[77, 77] then ByteOrder.Big else ByteOrder.Little
    (load_lazy_images_written file = .error () ↔ read_ifd decoder (.Lazy file order 0) = .error .Invalid) ∧
      (∀ x, load_lazy_images_written file = .ok x → (∃ r, U6Walk file order decoder 0 r ∧ x = r.map List.toArray) ∨ ∃ all, x = some all ∧ all.size = 1000000) ∧
      ∀ r, U6Walk file order decoder 0 r → load_lazy_images_written file = .ok (r.map List.toArray) ∨ ∃ all, load_lazy_images_written file = .ok (some all) ∧ all.size = 1000000 := by
  dsimp only
  generalize ho : (if head = #[77, 77] then ByteOrder.Big else ByteOrder.Little) = order
  show U6Gives file order decoder _
  unfold load_lazy_images_written
  dsimp only
  rw [show ((Except.ok file).toOption.getD default : Gen.grid_file.GridFile α) = file from rfl, h1]
  dsimp only
  rw [h2]
  simp only [Except.mapError, Except.map, u6_ok_bind, h3, ho]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine u6_run file order decoder _ (by rw [List.length_range']; simp [Std.Legacy.Range.size, Rs.loopFuel]) _ _ (fun i d out => ?_) (fun s => ?_)
  · unfold u6_step
    dsimp only
    rw [show Int.ofNat out.size = (out.size : ℤ) from rfl]
    cases read_ifd d (.Lazy file order (out.size : ℤ)) with
    | error e =>
      cases e with
      | NotLazy => rfl
      | Invalid =>
        dsimp only
        by_cases z : out.size = 0
        · rw [ite_eq_left (by simpa using z), ite_eq_left z]; rfl
        · rw [ite_eq_right (by simpa using z), ite_eq_right z]; rfl
    | ok p =>
      obtain ⟨image, next⟩ := p
      dsimp only
      by_cases m : next.more_images (α := α) = true
      swap
      · rw [ite_eq_left m, ite_eq_right m]; rfl
      rw [ite_eq_right (not_not.2 m), ite_eq_left m]
      cases next.next_image (α := α) <;> rfl
  · obtain ⟨_ | r, d, out⟩ := s <;> rfl

end ProjModel.U6Images
