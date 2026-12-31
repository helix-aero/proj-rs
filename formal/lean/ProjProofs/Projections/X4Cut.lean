import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.ntv1.s02
import ProjModel.Gen.projections.gridshift.s05

/-! # A grid file cut short: refused, or read as the whole one -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X4Cut

open Gen.projections.gridshift LotC

variable {α : Type} [Num α]

/-- What `x` accepts, `y` accepts with the same value. -/
def X4Same {ε β : Type} (x y : Except ε β) : Prop := ∀ v, x = .ok v → y = .ok v

theorem x4_same {ε β : Type} (x : Except ε β) : X4Same x x := fun _ h => h

theorem x4_same_bind {ε β γ : Type} {x y : Except ε β} {f g : β → Except ε γ} (h : X4Same x y) (k : ∀ v, x = .ok v → X4Same (f v) (g v)) : X4Same (x >>= f) (y >>= g) := by
  intro v e
  cases hx : x with
  | error _ => rw [hx] at e; cases e
  | ok w => rw [hx] at e; rw [h w hx]; exact k w hx v e

theorem x4_same_loop {ε σ τ : Type} (l : List τ) (f g : τ → σ → Except ε (ForInStep σ)) (h : ∀ a s, X4Same (f a s) (g a s)) : ∀ s, X4Same (forIn l s f) (forIn l s g) := by
  induction l with
  | nil => intro s; exact x4_same _
  | cons a l ih =>
    intro s
    rw [List.forIn_cons, List.forIn_cons]
    refine x4_same_bind (h a s) fun v _ => ?_
    cases v with
    | done b => exact x4_same _
    | yield b => exact ih b

theorem x4_same_check {ε β γ : Type} {c d : Prop} [Decidable c] [Decidable d] {e : ε} {k : γ → Except ε β} {x y z : Except ε β} (hd : ¬ c → ¬ d) (h : ¬ c → X4Same x y) :
    X4Same (if c then throw e >>= k else x) (if d then z else y) := by
  by_cases hc : c
  · rw [if_pos hc]; intro v h; cases h
  · rw [if_neg hc, if_neg (hd hc)]; exact h hc

theorem x4_same_if {ε β : Type} {c : Prop} [Decidable c] {x y x' y' : Except ε β} (h : c → X4Same x x') (h' : ¬ c → X4Same y y') :
    X4Same (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h hc
  · rw [if_neg hc, if_neg hc]; exact h' hc

theorem x4_same_ok {ε β γ : Type} (u w : β) (f g : β → Except ε γ) (h : X4Same (f u) (g w)) : X4Same (Except.ok u >>= f) (Except.ok w >>= g) := h

theorem x4_same_array {ε σ τ : Type} (l : Array τ) (f g : τ → σ → Except ε (ForInStep σ)) (h : ∀ a s, X4Same (f a s) (g a s)) (s : σ) : X4Same (forIn l s f) (forIn l s g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]; exact x4_same_loop _ f g h s

theorem x4_slice (p t : Array ℤ) (lo hi : ℤ) (h : hi ≤ p.size) : Rs.slice (p ++ t) lo hi = Rs.slice p lo hi := by
  unfold Rs.slice
  apply Array.ext'
  simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop, List.drop_append, List.take_append]
  have e : p.toList.length = p.size := Array.length_toList
  rw [show (hi.toNat - lo.toNat) - (List.drop lo.toNat p.toList).length = 0 by rw [List.length_drop]; omega, List.take_zero, List.append_nil]

theorem x4_size (p t : Array ℤ) : ((p ++ t).size : ℤ) = p.size + t.size := by simp

theorem x4_part {ε : Type} (p t : Array ℤ) (lo hi : ℤ) (e : ε) :
    X4Same (Rs.okOr (if lo ≤ hi ∧ hi ≤ Int.ofNat p.size then some (Rs.slice p lo hi) else none) e)
      (Rs.okOr (if lo ≤ hi ∧ hi ≤ Int.ofNat (p ++ t).size then some (Rs.slice (p ++ t) lo hi) else none) e) := by
  by_cases h : lo ≤ hi ∧ hi ≤ Int.ofNat p.size
  · have h2 : hi ≤ p.size := h.2
    have h' : lo ≤ hi ∧ hi ≤ Int.ofNat (p ++ t).size := ⟨h.1, by show hi ≤ ((p ++ t).size : ℤ); rw [x4_size]; omega⟩
    rw [if_pos h, if_pos h', x4_slice p t lo hi h2]; exact x4_same _
  · rw [if_neg h]; intro v e; cases e

theorem x4_le_f64 (p t : Array ℤ) (o : ℤ) : X4Same (le_f64 (α := α) p o) (le_f64 (p ++ t) o) := x4_same_bind (x4_part p t _ _ _) fun _ _ => x4_same _
theorem x4_le_f32 (p t : Array ℤ) (o : ℤ) : X4Same (le_f32 (α := α) p o) (le_f32 (p ++ t) o) := x4_same_bind (x4_part p t _ _ _) fun _ _ => x4_same _
theorem x4_le_i32 (p t : Array ℤ) (o : ℤ) : X4Same (le_i32 (α := α) p o) (le_i32 (α := α) (p ++ t) o) := x4_same_bind (x4_part p t _ _ _) fun _ _ => x4_same _
theorem x4_be_f64 (p t : Array ℤ) (o : ℤ) : X4Same (be_f64 (α := α) p o) (be_f64 (p ++ t) o) := x4_same_bind (x4_part p t _ _ _) fun _ _ => x4_same _
theorem x4_be_i32 (p t : Array ℤ) (o : ℤ) : X4Same (be_i32 (α := α) p o) (be_i32 (α := α) (p ++ t) o) := x4_same_bind (x4_part p t _ _ _) fun _ _ => x4_same _

/-- An NTv1 file that is read is read the same with anything after it: so a file cut anywhere is refused, or gives the grid of the whole. -/
theorem x4_ntv1 (p t : Array ℤ) (g : ntv2.NtvGrid α) (h : ntv1.load p = .ok g) : ntv1.load (p ++ t) = .ok g := by
  revert g
  show X4Same _ _
  unfold ntv1.load
  have sz := x4_size p t
  refine x4_same_check (fun h => ?_) fun h => ?_
  · rw [not_or] at h ⊢
    have n : ¬ (p.size : ℤ) < 192 := h.1
    rw [x4_slice p t 8 12 (by omega)]
    refine ⟨?_, h.2⟩
    show ¬ ((p ++ t).size : ℤ) < 192
    omega
  rw [not_or] at h
  have n : ¬ (p.size : ℤ) < 192 := h.1
  have sl : ∀ lo hi : ℤ, hi ≤ 192 → Rs.slice (p ++ t) lo hi = Rs.slice p lo hi := fun lo hi h => x4_slice p t lo hi (by omega)
  simp only [sl _ 32 (by norm_num), sl _ 48 (by norm_num), sl _ 64 (by norm_num), sl _ 80 (by norm_num), sl _ 96 (by norm_num), sl _ 112 (by norm_num)]
  iterate 3 refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  iterate 4 refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same _) fun e _ => ?_
  refine x4_same_check (fun h => ?_) fun h => ?_
  · have h : ¬ (p.size : ℤ) < e := h
    show ¬ ((p ++ t).size : ℤ) < e
    omega
  have h : ¬ (p.size : ℤ) < e := h
  rw [x4_slice p t _ e (by omega)]
  exact x4_same _

/-- The same for GTX. -/
theorem x4_gtx (p t : Array ℤ) (g : GridSet α) (h : GridSet.from_gtx p = .ok g) : GridSet.from_gtx (p ++ t) = .ok g := by
  revert g
  show X4Same _ _
  unfold GridSet.from_gtx
  have sz := x4_size p t
  refine x4_same_check (fun h => ?_) fun _ => ?_
  · have h : ¬ (p.size : ℤ) < 40 := h
    show ¬ ((p ++ t).size : ℤ) < 40
    omega
  iterate 4 refine x4_same_bind (x4_be_f64 p t _) fun _ _ => ?_
  iterate 2 refine x4_same_bind (x4_be_i32 p t _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_if (fun _ => ?_) fun _ => ?_
  all_goals
    iterate 3 refine x4_same_bind (x4_same _) fun _ _ => ?_
    refine x4_same_bind (x4_part p t _ _ _) fun _ _ => ?_
    exact x4_same _

/-- The same for CTable2. -/
theorem x4_ctable2 (p t : Array ℤ) (g : GridSet α) (h : GridSet.from_ctable2 p = .ok g) : GridSet.from_ctable2 (p ++ t) = .ok g := by
  revert g
  show X4Same _ _
  unfold GridSet.from_ctable2
  have sz := x4_size p t
  refine x4_same_check (fun h => ?_) fun h => ?_
  · rw [not_or, not_not] at h ⊢
    have h1 : ¬ (p.size : ℤ) < 160 := h.1
    refine ⟨?_, ?_⟩
    · show ¬ ((p ++ t).size : ℤ) < 160
      omega
    · have h2 := h.2
      unfold is_ctable2 at h2 ⊢
      rw [List.isPrefixOf_iff_prefix] at h2 ⊢
      rw [Array.toList_append]
      exact h2.trans (List.prefix_append _ _)
  rw [not_or] at h
  have n : ¬ (p.size : ℤ) < 160 := h.1
  iterate 4 refine x4_same_bind (x4_le_f64 p t _) fun _ _ => ?_
  iterate 2 refine x4_same_bind (x4_le_i32 p t _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  have a : (160 : ℤ) ≤ Int.ofNat p.size ∧ Int.ofNat p.size ≤ Int.ofNat p.size := ⟨by show (160 : ℤ) ≤ (p.size : ℤ); omega, le_refl _⟩
  have b : (160 : ℤ) ≤ Int.ofNat (p ++ t).size ∧ Int.ofNat (p ++ t).size ≤ Int.ofNat (p ++ t).size := ⟨by show (160 : ℤ) ≤ ((p ++ t).size : ℤ); omega, le_refl _⟩
  have e : Rs.slice (p ++ t) 160 (Int.ofNat (p ++ t).size) = Rs.slice p 160 (Int.ofNat p.size) ++ t := by
    unfold Rs.slice
    apply Array.ext'
    have l : p.toList.length = p.size := Array.length_toList
    have k : t.toList.length = t.size := Array.length_toList
    simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop, List.drop_append, Array.size_append]
    rw [show (160 : ℤ).toNat - p.toList.length = 0 by omega, List.drop_zero, List.take_of_length_le, List.take_of_length_le]
    · rw [List.length_drop]; simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]; omega
    · rw [List.length_append, List.length_drop]; simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]; omega
  rw [if_pos a, if_pos b, e]
  generalize Rs.slice p 160 (Int.ofNat p.size) = d
  have sd := x4_size d t
  refine x4_same_ok d (d ++ t) _ _ ?_
  refine x4_same_bind (x4_same _) fun e _ => ?_
  refine x4_same_check (fun h => ?_) fun _ => ?_
  · have h : ¬ (d.size : ℤ) < e := h
    show ¬ ((d ++ t).size : ℤ) < e
    omega
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun _ _ => ?_
  · refine x4_same_bind (x4_le_f32 d t _) fun _ _ => ?_
    refine x4_same_bind (x4_le_f32 d t _) fun _ _ => ?_
    exact x4_same _
  · exact x4_same _

/-- The same for NTv2, a file of up to 10000 grids one after the other. -/
theorem x4_ntv2 (p t : Array ℤ) (g : Array (ntv2.NtvGrid α)) (h : ntv2.load p = .ok g) : ntv2.load (p ++ t) = .ok g := by
  revert g
  show X4Same _ _
  unfold ntv2.load
  have sz := x4_size p t
  refine x4_same_check (fun h => ?_) fun h => ?_
  · rw [not_or] at h ⊢
    have n : ¬ (p.size : ℤ) < 176 := h.1
    rw [x4_slice p t 56 63 (by omega)]
    refine ⟨?_, h.2⟩
    show ¬ ((p ++ t).size : ℤ) < 176
    omega
  rw [not_or] at h
  have n : ¬ (p.size : ℤ) < 176 := h.1
  have i8 : Rs.idx (p ++ t) 8 = Rs.idx p 8 := by
    have k : (8 : ℤ).toNat < p.size := by omega
    have k' : (8 : ℤ).toNat < (p ++ t).size := by rw [Array.size_append]; omega
    rw [idx_eq _ _ k', idx_eq _ _ k, Array.getElem_append_left k]
  rw [x4_slice p t 40 44 (by omega), i8]
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun _ _ => x4_same _
  refine x4_same_check (fun h => ?_) fun h => ?_
  · have h : ¬ (p.size : ℤ) < s.1 + 176 := h
    show ¬ ((p ++ t).size : ℤ) < s.1 + 176
    omega
  have n : ¬ (p.size : ℤ) < s.1 + 176 := h
  rw [x4_slice p t s.1 (s.1 + (ntv2.HEADER (α := α) : Int)) (by show s.1 + 176 ≤ _; omega)]
  refine x4_same_check (fun h => h) fun _ => ?_
  iterate 3 refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  iterate 2 refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same _) fun e _ => ?_
  refine x4_same_check (fun h => ?_) fun h => ?_
  · have h : ¬ (p.size : ℤ) < s.1 + 176 + e := h
    show ¬ ((p ++ t).size : ℤ) < s.1 + 176 + e
    omega
  have h : ¬ (p.size : ℤ) < s.1 + 176 + e := h
  rw [x4_slice p t _ (s.1 + (ntv2.HEADER (α := α) : Int) + e) (by show s.1 + 176 + e ≤ _; omega)]
  exact x4_same _

/-- So for any place `n` where such a file is cut, the part that is left is refused or read as the whole. -/
theorem x4_cut (file : Array ℤ) (n : ℕ) :
    (∀ g : ntv2.NtvGrid α, ntv1.load (file.extract 0 n) = .ok g → ntv1.load file = .ok g) ∧
    (∀ g : Array (ntv2.NtvGrid α), ntv2.load (file.extract 0 n) = .ok g → ntv2.load file = .ok g) ∧
    (∀ g : GridSet α, GridSet.from_gtx (file.extract 0 n) = .ok g → GridSet.from_gtx file = .ok g) ∧
    (∀ g : GridSet α, GridSet.from_ctable2 (file.extract 0 n) = .ok g → GridSet.from_ctable2 file = .ok g) := by
  have e : file.extract 0 n ++ file.extract n file.size = file := by
    apply Array.ext'
    simp [List.extract_eq_take_drop]
  refine ⟨fun g h => ?_, fun g h => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← e]; exact x4_ntv1 _ _ g h
  · rw [← e]; exact x4_ntv2 _ _ g h
  · rw [← e]; exact x4_gtx _ _ g h
  · rw [← e]; exact x4_ctable2 _ _ g h

end ProjModel.X4Cut
