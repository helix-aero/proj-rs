import ProjProofs.LemmasC
import ProjModel.Gen.network_chunks.s04

/-! # The bytes a reader gives from its window -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Window

open LotC Gen.network_chunks

variable {α : Type} [Num α]

/-- A reader with a window `(start, bytes)`, at a position not before the window: the bytes given are those of the window from the position on, as many as the buffer holds and the window still has,
none past its end; the reader moves by as many, and nothing is asked of the network. -/
theorem r5_window_bytes (r : RemoteReader α) (buf bytes : Array Int) (start : Int) (hb : buf ≠ #[]) (hw : r.window = some (start, bytes)) (h0 : 0 ≤ start)
    (h1 : start ≤ r.position) (h2 : r.position + buf.size < 2 ^ 64) :
    ∃ r' buf', r.read buf = .ok (((min buf.size (bytes.size - (r.position - start).toNat) : Nat) : Int), r', buf') ∧
      r'.position = r.position + (min buf.size (bytes.size - (r.position - start).toNat) : Nat) ∧ r'.window = r.window ∧ buf'.size = buf.size ∧
      ∀ i, i < min buf.size (bytes.size - (r.position - start).toNat) → buf'[i]? = bytes[(r.position - start).toNat + i]? := by
  obtain ⟨skip, hs⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r.position - start by omega)
  have bs : 0 < buf.size := Array.size_pos_iff.2 hb
  have w : r.window_read (Int.ofNat buf.size) = (some (bytes.extract skip (skip + buf.size)), r) := by
    unfold RemoteReader.window_read
    dsimp only
    rw [hw]
    have ck : ((Rs.checkedI 0 (2 ^ 64 - 1) (r.position - start)).bind (fun (offset : Int) =>
        (if 0 ≤ offset ∧ offset ≤ (2 ^ 64 - 1) then Except.ok offset else Except.error ()).toOption)).getD ((2 ^ 64 - 1) : Int) = (skip : Int) := by
      rw [hs]
      unfold Rs.checkedI
      have a : (0 : Int) ≤ skip ∧ (skip : Int) ≤ 2 ^ 64 - 1 := by omega
      rw [ite_eq_left a]
      show ((if (0 : Int) ≤ skip ∧ (skip : Int) ≤ 2 ^ 64 - 1 then Except.ok (skip : Int) else Except.error () : Except Unit Int).toOption).getD _ = _
      rw [ite_eq_left a]; rfl
    dsimp only
    rw [ck]
    by_cases q : (skip : Int) ≤ Int.ofNat bytes.size
    · rw [ite_eq_left ⟨q, le_refl _⟩]
      show (some (Rs.slice (Rs.slice bytes _ _) _ _), r) = _
      congr 2
      have q' : skip ≤ bytes.size := by simpa using q
      apply Array.ext
      · simp [Rs.slice, Rs.imin]; omega
      · intro i _ _; simp [Rs.slice]
    · rw [ite_eq_right (fun c => q c.1)]
      show (some (default : Array Int), r) = _
      congr 2
      have q' : bytes.size < skip := by simpa using q
      symm
      apply Array.eq_empty_of_size_eq_zero
      simp; omega
  have sz : (bytes.extract skip (skip + buf.size)).size = min buf.size (bytes.size - skip) := by simp; omega
  have tn : (r.position - start).toNat = skip := by omega
  rw [tn]
  unfold RemoteReader.read
  have ne : ¬ (buf.isEmpty = true) := fun c => hb (Array.isEmpty_iff.1 c)
  dsimp only
  rw [ite_eq_right ne, w]
  refine ⟨_, _, congrArg Except.ok (Prod.ext ?_ (Prod.ext rfl rfl)), ?_, rfl, ?_, ?_⟩
  · show Int.ofNat _ = _
    rw [sz]; rfl
  · show Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (r.position + len_u64 (α := α) _)) = _
    unfold len_u64
    rw [sz, ite_eq_left (by constructor <;> simp <;> omega)]
    simp only [Rs.imax, Rs.imin, Except.toOption, Option.getD_some]
    simp only [Int.ofNat_eq_natCast]
    omega
  · show (Rs.blit buf 0 _).size = _
    unfold Rs.blit
    simp; omega
  · intro i hi
    show (Rs.blit buf 0 _)[i]? = _
    unfold Rs.blit
    rw [Array.getElem?_append_left (by rw [Array.size_append, sz]; omega), Array.getElem?_append_right (by simp), Array.getElem?_extract]
    simp
    omega

end ProjModel.R5Window
