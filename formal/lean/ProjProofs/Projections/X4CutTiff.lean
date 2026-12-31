import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.grid_tiff.s01

/-! # A grid file of `deformation` cut short -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4CutTiff

open Gen.projections.models.grid Gen.projections.models.grid_tiff LotC

variable {α : Type} [Num α]

/-- What `x` answers, `y` answers. -/
def X4Same {β : Type} (x y : Option β) : Prop := ∀ v, x = some v → y = some v

theorem x4_same {β : Type} (x : Option β) : X4Same x x := fun _ h => h

theorem x4_same_none {β : Type} (y : Option β) : X4Same none y := fun _ h => by cases h

theorem x4_same_none_bind {β γ : Type} (k : γ → Option β) (y : Option β) : X4Same (none >>= k) y := fun _ h => by cases h

theorem x4_same_bind {β γ : Type} {x y : Option β} {f g : β → Option γ} (h : X4Same x y) (k : ∀ v, x = some v → X4Same (f v) (g v)) : X4Same (x >>= f) (y >>= g) := by
  intro v e
  cases hx : x with
  | none => rw [hx] at e; cases e
  | some w => rw [hx] at e; rw [h w hx]; exact k w hx v e

theorem x4_same_if {β : Type} {c : Prop} [Decidable c] {x y x' y' : Option β} (h : c → X4Same x x') (h' : ¬ c → X4Same y y') :
    X4Same (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h hc
  · rw [if_neg hc, if_neg hc]; exact h' hc

theorem x4_same_check {β : Type} {c d : Prop} [Decidable c] [Decidable d] {x y z : Option β} (hd : ¬ c → ¬ d) (h : ¬ c → X4Same x y) :
    X4Same (if c then none else x) (if d then z else y) := by
  by_cases hc : c
  · rw [if_pos hc]; exact x4_same_none _
  · rw [if_neg hc, if_neg (hd hc)]; exact h hc

theorem x4_some_bind {β γ : Type} (a : β) (k : β → Option γ) : (some a >>= k) = k a := rfl

theorem x4_same_loop {σ τ : Type} (l : List τ) (f g : τ → σ → Option (ForInStep σ)) (h : ∀ a s, X4Same (f a s) (g a s)) : ∀ s, X4Same (forIn l s f) (forIn l s g) := by
  induction l with
  | nil => intro s; exact x4_same _
  | cons a l ih =>
    intro s
    rw [List.forIn_cons, List.forIn_cons]
    refine x4_same_bind (h a s) fun v _ => ?_
    cases v with
    | done b => exact x4_same _
    | yield b => exact ih b

theorem x4_same_array {σ τ : Type} (l : Array τ) (f g : τ → σ → Option (ForInStep σ)) (h : ∀ a s, X4Same (f a s) (g a s)) (s : σ) : X4Same (forIn l s f) (forIn l s g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]; exact x4_same_loop _ f g h s

theorem x4_slice (p t : Array ℤ) (lo hi : ℤ) (h : hi ≤ p.size) : Rs.slice (p ++ t) lo hi = Rs.slice p lo hi := by
  unfold Rs.slice
  apply Array.ext'
  simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop, List.drop_append, List.take_append]
  have e : p.toList.length = p.size := Array.length_toList
  rw [show (hi.toNat - lo.toNat) - (List.drop lo.toNat p.toList).length = 0 by rw [List.length_drop]; omega, List.take_zero, List.append_nil]

theorem x4_size (p t : Array ℤ) : ((p ++ t).size : ℤ) = p.size + t.size := by simp

/-- A part of the bytes that is there is the same with more bytes after. -/
theorem x4_part_eq {β : Type} (p t : Array ℤ) (lo hi : ℤ) (k : Array ℤ → Option β) (h : hi ≤ p.size) :
    (if lo ≤ hi ∧ hi ≤ Int.ofNat (p ++ t).size then some (Rs.slice (p ++ t) lo hi) >>= k else none >>= k) = if lo ≤ hi ∧ hi ≤ Int.ofNat p.size then some (Rs.slice p lo hi) >>= k else none >>= k := by
  have a : hi ≤ Int.ofNat p.size := h
  have b : hi ≤ Int.ofNat (p ++ t).size := by show hi ≤ ((p ++ t).size : ℤ); rw [x4_size]; omega
  simp only [a, b, and_true, x4_slice p t lo hi h]

theorem x4_part {β : Type} (p t : Array ℤ) (lo hi : ℤ) (k k' : Array ℤ → Option β) (h : ∀ v, X4Same (k v) (k' v)) :
    X4Same (if lo ≤ hi ∧ hi ≤ Int.ofNat p.size then some (Rs.slice p lo hi) >>= k else none >>= k) (if lo ≤ hi ∧ hi ≤ Int.ofNat (p ++ t).size then some (Rs.slice (p ++ t) lo hi) >>= k' else none >>= k') := by
  by_cases c : hi ≤ p.size
  · rw [x4_part_eq p t lo hi k' c]; exact x4_same_if (fun _ => h _) fun _ => x4_same_none_bind _ _
  · rw [if_neg fun k => c k.2]; exact x4_same_none_bind _ _

theorem x4_f64 (p t : Array ℤ) (o : ℤ) (b : Bool) : X4Same (f64_at (α := α) p o b) (f64_at (p ++ t) o b) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_f32 (p t : Array ℤ) (o : ℤ) (b : Bool) : X4Same (f32_at (α := α) p o b) (f32_at (p ++ t) o b) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_i32 (p t : Array ℤ) (o : ℤ) (b : Bool) : X4Same (i32_at (α := α) p o b) (i32_at (α := α) (p ++ t) o b) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_u16 (p t : Array ℤ) (o : ℤ) : X4Same (u16_at (α := α) p o) (u16_at (α := α) (p ++ t) o) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_u32 (p t : Array ℤ) (o : ℤ) : X4Same (u32_at (α := α) p o) (u32_at (α := α) (p ++ t) o) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_u16_eq (p t : Array ℤ) (o : ℤ) (h : o + 2 ≤ p.size) : u16_at (α := α) (p ++ t) o = u16_at (α := α) p o := x4_part_eq p t _ _ _ h
theorem x4_u32_eq (p t : Array ℤ) (o : ℤ) (h : o + 4 ≤ p.size) : u32_at (α := α) (p ++ t) o = u32_at (α := α) p o := x4_part_eq p t _ _ _ h
theorem x4_f64_eq (p t : Array ℤ) (o : ℤ) (b : Bool) (h : o + 8 ≤ p.size) : f64_at (α := α) (p ++ t) o b = f64_at p o b := x4_part_eq p t _ _ _ h

/-- A GTX file that is read is read the same with anything after it. -/
theorem x4_gtx (p t : Array ℤ) : X4Same (open_gtx (α := α) p) (open_gtx (p ++ t)) := by
  unfold open_gtx
  have sz := x4_size p t
  refine x4_same_check (fun h => ?_) fun _ => ?_
  · have h : ¬ (p.size : ℤ) < 40 := h
    show ¬ ((p ++ t).size : ℤ) < 40
    omega
  iterate 4 refine x4_same_bind (x4_f64 p t _ _) fun _ _ => ?_
  iterate 2 refine x4_same_bind (x4_i32 p t _ _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_if (fun _ => ?_) fun _ => ?_
  all_goals
    iterate 3 refine x4_same_bind (x4_same _) fun _ _ => ?_
    exact x4_part p t _ _ _ _ fun _ => x4_same _

/-- The same for CTable2. -/
theorem x4_ctable2 (p t : Array ℤ) : X4Same (open_ctable2 (α := α) p) (open_ctable2 (p ++ t)) := by
  unfold open_ctable2
  have sz := x4_size p t
  refine x4_same_check (fun h => ?_) fun h => ?_
  · have h : ¬ (p.size : ℤ) < 160 := h
    show ¬ ((p ++ t).size : ℤ) < 160
    omega
  have n : ¬ (p.size : ℤ) < 160 := h
  iterate 4 refine x4_same_bind (x4_f64 p t _ _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_i32 p t _ _) fun _ _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_i32 p t _ _) fun _ _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_same _) fun e _ => ?_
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
  rw [x4_some_bind, x4_some_bind]
  refine x4_same_check (fun h => ?_) fun _ => ?_
  · have h : ¬ (d.size : ℤ) < _ := h
    show ¬ ((d ++ t).size : ℤ) < _
    omega
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun _ _ => ?_
  · refine x4_same_bind (x4_f32 d t _ _) fun _ _ => ?_
    refine x4_same_bind (x4_f32 d t _ _) fun _ _ => ?_
    exact x4_same _
  · exact x4_same _

/-- The bytes that one value of a list of this kind takes in the file. -/
def x4_width (kind : ℤ) : ℤ := if kind = 2 then 1 else if kind = 3 then 2 else if kind = 4 then 4 else if kind = 12 then 8 else 0

/-- The list of the entry `e` of a directory is written in the entry itself (four bytes at most), or lies in the bytes `p`. -/
def X4Here (p : Array ℤ) (e : Entry) : Prop := e.n * x4_width e.kind ≤ 4 ∨ e.raw + e.n * x4_width e.kind ≤ p.size

theorem x4_loop_eq {σ : Type} (n : ℤ) (f g : ℤ → σ → Option (ForInStep σ)) (h : ∀ i, 0 ≤ i → i < n → ∀ s, f i s = g i s) (s : σ) :
    forIn (Rs.rangeI 0 n) s f = forIn (Rs.rangeI 0 n) s g := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  have k : ∀ i ∈ (Rs.rangeI 0 n).toList, ∀ s, f i s = g i s := by
    intro i hi
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hi
    obtain ⟨j, hj, e⟩ := hi
    unfold Rs.rangeI at hj e
    simp at hj e
    exact h i (by omega) (by omega)
  generalize (Rs.rangeI 0 n).toList = l at k
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons, k a (by simp) s]
    congr 1
    funext r
    cases r with
    | done b => rfl
    | yield b => exact ih _ fun i hi => k i (by simp [hi])

theorem x4_conv {c : Prop} [Decidable c] {x v : ℤ} (h : (if c then Except.ok x else Except.error ()) = Except.ok v) : v = x := by
  split at h
  · cases h; rfl
  · cases h

section entries
variable (es : Array Entry) (p t : Array ℤ) (here : ∀ e ∈ es, X4Here p e)
include here

theorem x4_find (tag : ℤ) (e : Entry) (h : find (α := α) es tag = some e) : X4Here p e := here e (Array.mem_of_find?_eq_some h)

theorem x4_shorts (tag : ℤ) : entry_shorts (α := α) es (p ++ t) tag = entry_shorts (α := α) es p tag := by
  unfold entry_shorts
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p here tag e f
    unfold X4Here x4_width at k
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    rename_i k3
    rw [not_not] at k3
    rw [k3, if_neg (by norm_num), if_pos rfl] at k
    split
    · simp only [Except.toOption, Option.bind_some]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · simp only [Except.toOption, Option.bind_some]
        rename_i q
        rw [x4_conv q]
        rw [x4_loop_eq _ _ _ fun i i0 i1 s => by rw [x4_u16_eq p t _ (by omega)]]
      · rfl
    · rfl

theorem x4_u32s (tag : ℤ) : entry_u32s (α := α) es (p ++ t) tag = entry_u32s (α := α) es p tag := by
  unfold entry_u32s
  rw [x4_shorts (α := α) es p t here]
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p here tag e f
    unfold X4Here x4_width at k
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · simp only [Except.toOption, Option.bind_some]
      split
      · rfl
      split
      · rfl
      rename_i k4
      rw [not_not] at k4
      rw [k4, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at k
      split
      · rfl
      split
      · simp only [Except.toOption, Option.bind_some]
        rename_i q
        rw [x4_conv q]
        rw [x4_loop_eq _ _ _ fun i i0 i1 s => by rw [x4_u32_eq p t _ (by omega)]]
      · rfl
    · rfl

theorem x4_f64s (tag : ℤ) : entry_f64s (α := α) es (p ++ t) tag = entry_f64s es p tag := by
  unfold entry_f64s
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p here tag e f
    unfold X4Here x4_width at k
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    rename_i k3
    rw [not_not] at k3
    rw [k3, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at k
    split
    · simp only [Except.toOption, Option.bind_some]
      split
      · simp only [Except.toOption, Option.bind_some]
        rename_i q
        rw [x4_conv q]
        rw [x4_loop_eq _ _ _ fun i i0 i1 s => by rw [x4_f64_eq p t _ _ (by omega)]]
      · rfl
    · rfl

theorem x4_ascii (tag : ℤ) : ascii (α := α) es (p ++ t) tag = ascii (α := α) es p tag := by
  unfold ascii
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p here tag e f
    unfold X4Here x4_width at k
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    rename_i k3
    rw [not_not] at k3
    rw [k3, if_pos rfl] at k
    split
    · simp only [Except.toOption, Option.bind_some]
      split
      · rfl
      split
      · rename_i q
        rw [x4_conv q]
        have a : e.raw + e.n ≤ Int.ofNat p.size := by show e.raw + e.n ≤ (p.size : ℤ); omega
        have b : e.raw + e.n ≤ Int.ofNat (p ++ t).size := by show e.raw + e.n ≤ ((p ++ t).size : ℤ); rw [x4_size]; omega
        simp only [Except.toOption, Option.bind_some, Rs.checkedI]
        split
        · simp only [Option.bind_some, a, b, and_true, x4_slice p t _ _ a]
        · rfl
      · rfl
    · rfl

theorem x4_usize (tag : ℤ) : entry_usize (α := α) es (p ++ t) tag = entry_usize (α := α) es p tag := by
  unfold entry_usize; rw [x4_u32s (α := α) es p t here]

theorem x4_bands (n : ℤ) : gdal_bands (α := α) es (p ++ t) n = gdal_bands es p n := by
  unfold gdal_bands; rw [x4_ascii (α := α) es p t here]

theorem x4_nodata : gdal_nodata (α := α) es (p ++ t) = gdal_nodata es p := by
  unfold gdal_nodata; rw [x4_ascii (α := α) es p t here]

theorem x4_extent (w h : ℤ) : tiff_extent (α := α) es (p ++ t) w h = tiff_extent es p w h := by
  unfold tiff_extent; simp only [x4_shorts (α := α) es p t here, x4_f64s (α := α) es p t here]

end entries

theorem x4_rounds {σ : Type} (f : ℤ → σ → Option (ForInStep σ)) (I : ℤ → σ → Prop) (c : ℤ) (h : ∀ i s r, 0 ≤ i → i < c → I i s → f i s = some r → ∃ s', r = .yield s' ∧ I (i + 1) s') :
    ∀ (l : List ℤ) (a : ℤ) (s r : σ), (∀ j (hj : j < l.length), l[j] = a + j) → 0 ≤ a → (l ≠ [] → a + l.length ≤ c) → I a s → forIn l s f = some r → ∃ k, I k r := by
  intro l
  induction l with
  | nil => intro a s r _ _ _ i e; cases e; exact ⟨a, i⟩
  | cons b l ih =>
    intro a s r get a0 hc i e
    have b0 : b = a := by have := get 0 (by simp); simpa using this
    subst b0
    have len := hc (by simp)
    rw [List.length_cons] at len
    push_cast at len
    rw [List.forIn_cons] at e
    cases hf : f b s with
    | none => rw [hf] at e; cases e
    | some q =>
      obtain ⟨s', rfl, i'⟩ := h b s q a0 (by omega) i hf
      rw [hf] at e
      refine ih (b + 1) s' r (fun j hj => ?_) (by omega) (fun _ => by omega) i' e
      have := get (j + 1) (by simpa using hj)
      rw [List.getElem_cons_succ] at this
      rw [this]; push_cast; ring

/-- The entry `e` is one of those of the first directory of the file `p`: `c` of them, of twelve bytes, from two bytes after the place that bytes 4 to 7 say. -/
def X4Listed (α : Type) [Num α] (p : Array ℤ) (e : Entry) : Prop :=
  ∃ d c k : ℤ, u32_at (α := α) p 4 = some d ∧ u16_at (α := α) p d = some c ∧ 0 ≤ k ∧ k < c ∧ u16_at (α := α) p (d + 2 + 12 * k) = some e.tag ∧
    u16_at (α := α) p (d + 2 + 12 * k + 2) = some e.kind ∧ u32_at (α := α) p (d + 2 + 12 * k + 4) = some e.n ∧ u32_at (α := α) p (d + 2 + 12 * k + 8) = some e.raw

set_option maxHeartbeats 2000000 in
/-- A GeoTIFF of `deformation` that is read, and whose lists (scale, corner, keys, texts of GDAL, places of the blocks) all lie in it, is read the same with
anything after it. The blocks of values need no hypothesis: one that is cut refuses the file. -/
theorem x4_tiff (p t : Array ℤ) (here : ∀ e, X4Listed α p e → X4Here p e) : X4Same (open_tiff (α := α) p) (open_tiff (p ++ t)) := by
  have sz := x4_size p t
  unfold open_tiff
  dsimp only
  by_cases hA : (decide (Int.ofNat p.size < 8) || decide (Rs.idx p 0 ≠ 73) || decide (Rs.idx p 1 ≠ 73)) = true
  · rw [if_neg (not_not.mpr hA), if_pos hA]; exact x4_same_none _
  have n8 : ¬ (p.size : ℤ) < 8 := by
    intro h; apply hA
    have h : Int.ofNat p.size < 8 := h
    simp only [h, decide_true, Bool.true_or]
  have ix : ∀ i : ℤ, i.toNat < 8 → Rs.idx (p ++ t) i = Rs.idx p i := by
    intro i hi
    have k : i.toNat < p.size := by omega
    have k' : i.toNat < (p ++ t).size := by rw [Array.size_append]; omega
    rw [idx_eq _ _ k', idx_eq _ _ k, Array.getElem_append_left k]
  have hA' : ¬ (decide (Int.ofNat (p ++ t).size < 8) || decide (Rs.idx (p ++ t) 0 ≠ 73) || decide (Rs.idx (p ++ t) 1 ≠ 73)) = true := by
    rw [ix 0 (by decide), ix 1 (by decide)]
    have h1 : ¬ Int.ofNat p.size < 8 := n8
    have h2 : ¬ Int.ofNat (p ++ t).size < 8 := by show ¬ ((p ++ t).size : ℤ) < 8; omega
    simp only [h1, h2] at hA ⊢; exact hA
  rw [if_pos hA, if_pos hA']
  refine x4_same_bind (x4_u16 p t _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_u32 p t _) fun d' hd => ?_
  refine x4_same_bind (x4_same _) fun d hd' => ?_
  refine x4_same_bind (x4_u16 p t _) fun c hc => ?_
  have dd : d = d' := by
    unfold Except.toOption at hd'
    split at hd'
    · rename_i q; cases hd'; exact x4_conv q
    · cases hd'
  subst dd
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun r hr => ?_
  · refine x4_same_bind (x4_u16 p t _) fun _ _ => ?_
    refine x4_same_bind (x4_u16 p t _) fun _ _ => ?_
    refine x4_same_bind (x4_u32 p t _) fun _ _ => ?_
    refine x4_same_bind (x4_u32 p t _) fun _ _ => ?_
    exact x4_same _
  have all : ∀ e ∈ r.2, X4Here p e := by
    rw [← Array.forIn_toList] at hr
    obtain ⟨k, -, h⟩ := x4_rounds _ (fun k s => s.1 = d + 2 + 12 * k ∧ ∀ e ∈ s.2, X4Listed α p e) c (by
      intro i s r i0 i1 ⟨h1, h2⟩ hf
      cases e1 : u16_at (α := α) p s.1 with
      | none => rw [e1] at hf; cases hf
      | some a =>
      cases e2 : u16_at (α := α) p (s.1 + 2) with
      | none => rw [e1, e2] at hf; cases hf
      | some b =>
      cases e3 : u32_at (α := α) p (s.1 + 4) with
      | none => rw [e1, e2, e3] at hf; cases hf
      | some n =>
      cases e4 : u32_at (α := α) p (s.1 + 8) with
      | none => rw [e1, e2, e3, e4] at hf; cases hf
      | some w =>
        rw [e1, e2, e3, e4] at hf
        cases hf
        refine ⟨_, rfl, by dsimp only; rw [h1]; ring, fun e he => ?_⟩
        rcases Array.mem_push.mp he with he | rfl
        · exact h2 e he
        · rw [h1] at e1 e2 e3 e4
          exact ⟨d, c, i, hd, hc, i0, i1, e1, e2, e3, e4⟩) (Rs.rangeI 0 c).toList 0 _ _ (by intro j hj; simp [Rs.rangeI]) (le_refl _) (by
      intro ne
      rw [Array.length_toList, rangeI_size]
      have : (Rs.rangeI 0 c).toList.length ≠ 0 := by rwa [ne_eq, List.length_eq_zero_iff]
      rw [Array.length_toList, rangeI_size] at this
      omega) ⟨by ring, by simp⟩ hr
    exact fun e he => here e (h e he)
  generalize r.2 = es at all
  simp only [x4_usize (α := α) es p t all, x4_shorts (α := α) es p t all, x4_u32s (α := α) es p t all, x4_extent (α := α) es p t all, x4_bands (α := α) es p t all, x4_nodata (α := α) es p t all]
  generalize entry_usize (α := α) es p 322 = tw
  generalize entry_usize (α := α) es p 323 = th
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  cases tw <;> cases th <;> dsimp only
  on_goal 2 => exact x4_same_none _
  on_goal 2 => exact x4_same_none _
  on_goal 2 =>
    refine x4_same_if (fun _ => ?_) fun _ => ?_
    on_goal 2 => exact x4_same_none _
  all_goals
    refine x4_same_check (fun h => h) fun _ => ?_
    refine x4_same_bind (x4_same _) fun _ _ => ?_
    refine x4_same_bind (x4_same _) fun _ _ => ?_
    refine x4_same_check (fun h => h) fun _ => ?_
    refine x4_same_check (fun h => h) fun _ => ?_
    refine x4_same_bind (x4_same _) fun _ _ => ?_
    refine x4_same_bind (x4_same _) fun _ _ => ?_
    refine x4_same_check (fun h => h) fun _ => ?_
    refine x4_same_bind (x4_same_array _ _ _ (fun x s => ?_) _) fun _ _ => x4_same _
    refine x4_same_bind (x4_same _) fun _ _ => ?_
    refine x4_same_bind (x4_same _) fun _ _ => ?_
    exact x4_part p t _ _ _ _ fun _ => x4_same _

/-- For any place `n` where such a file is cut: the part that is left is refused, or read as the whole. For a GeoTIFF this is when the lists of its directory
lie in that part. -/
theorem x4_cut (file : Array ℤ) (n : ℕ) :
    (∀ g : Grid α, open_gtx (file.extract 0 n) = some g → open_gtx file = some g) ∧
    (∀ g : Grid α, open_ctable2 (file.extract 0 n) = some g → open_ctable2 file = some g) ∧
    ((∀ e, X4Listed α (file.extract 0 n) e → X4Here (file.extract 0 n) e) → ∀ g : Grid α, open_tiff (file.extract 0 n) = some g → open_tiff file = some g) := by
  have e : file.extract 0 n ++ file.extract n file.size = file := by
    apply Array.ext'
    simp [List.extract_eq_take_drop]
  refine ⟨fun g h => ?_, fun g h => ?_, fun k g h => ?_⟩
  · rw [← e]; exact x4_gtx _ _ g h
  · rw [← e]; exact x4_ctable2 _ _ g h
  · rw [← e]; exact x4_tiff _ _ k g h

end ProjModel.X4CutTiff
