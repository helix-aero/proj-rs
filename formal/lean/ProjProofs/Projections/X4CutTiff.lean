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

/-- What `x` answers, `y` answers with a value in the relation `R` to it. -/
def X4Rel {β γ : Type} (R : β → γ → Prop) (x : Option β) (y : Option γ) : Prop := ∀ v, x = some v → ∃ w, y = some w ∧ R v w

theorem x4_rel_bind {β γ δ ε : Type} {S : β → γ → Prop} {R : δ → ε → Prop} {x : Option β} {y : Option γ} {f : β → Option δ} {g : γ → Option ε}
    (h : X4Rel S x y) (k : ∀ v w, S v w → X4Rel R (f v) (g w)) : X4Rel R (x >>= f) (y >>= g) := by
  intro v e
  cases hx : x with
  | none => rw [hx] at e; cases e
  | some a => rw [hx] at e; obtain ⟨b, hb, r⟩ := h a hx; rw [hb]; exact k a b r v e

theorem x4_rel_same {β δ ε : Type} {R : δ → ε → Prop} (x : Option β) {f : β → Option δ} {g : β → Option ε} (k : ∀ v, X4Rel R (f v) (g v)) :
    X4Rel R (x >>= f) (x >>= g) := x4_rel_bind (S := Eq) (fun v h => ⟨v, h, rfl⟩) fun v _ e => e ▸ k v

theorem x4_rel_if {β γ : Type} {R : β → γ → Prop} {c : Prop} [Decidable c] {x y : Option β} {x' y' : Option γ} (h : c → X4Rel R x x') (h' : ¬ c → X4Rel R y y') :
    X4Rel R (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h hc
  · rw [if_neg hc, if_neg hc]; exact h' hc

theorem x4_rel_array {σ ρ τ : Type} (l : Array τ) (R : σ → ρ → Prop) (f : τ → σ → Option (ForInStep σ)) (g : τ → ρ → Option (ForInStep ρ))
    (h : ∀ a s r, R s r → X4Rel (fun u v => ∃ s' r', u = .yield s' ∧ v = .yield r' ∧ R s' r') (f a s) (g a r)) (s : σ) (r : ρ) (i : R s r) :
    X4Rel R (forIn l s f) (forIn l r g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing s r with
  | nil => intro v e; cases e; exact ⟨r, rfl, i⟩
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine x4_rel_bind (h a s r i) ?_
    rintro _ _ ⟨s', r', rfl, rfl, i'⟩
    exact ih s' r' i'

theorem x4_rel_part {β γ : Type} {R : β → γ → Prop} (p t : Array ℤ) (lo hi : ℤ) (k : Array ℤ → Option β) (k' : Array ℤ → Option γ) (h : ∀ v, X4Rel R (k v) (k' v)) :
    X4Rel R (if lo ≤ hi ∧ hi ≤ Int.ofNat p.size then some (Rs.slice p lo hi) >>= k else none >>= k) (if lo ≤ hi ∧ hi ≤ Int.ofNat (p ++ t).size then some (Rs.slice (p ++ t) lo hi) >>= k' else none >>= k') := by
  by_cases c : hi ≤ p.size
  · rw [x4_part_eq p t lo hi k' c]; exact x4_rel_if (fun _ => h _) fun _ _ e => by cases e
  · rw [if_neg fun k => c k.2]; exact fun _ e => by cases e

/-- The blocks read so far, and the bytes that may still be unpacked: as many in the longer file, or more. -/
def X4Ahead (s r : Array (Array ℤ) × ℤ) : Prop := s.1 = r.1 ∧ s.2 ≤ r.2 ∧ r.2 ≤ 2 ^ 64 - 1

theorem x4_ahead_step (d : Array ℤ) (s r : Array (Array ℤ) × ℤ) (h : X4Ahead s r) :
    X4Rel (fun u v => ∃ s' r', u = ForInStep.yield s' ∧ v = ForInStep.yield r' ∧ X4Ahead s' r')
      (Rs.checkedI 0 (2 ^ 64 - 1) (s.2 - Int.ofNat d.size) >>= fun left => (pure (.yield (s.1.push d, left)) : Option _))
      (Rs.checkedI 0 (2 ^ 64 - 1) (r.2 - Int.ofNat d.size) >>= fun left => (pure (.yield (r.1.push d, left)) : Option _)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have d0 : (0 : ℤ) ≤ Int.ofNat d.size := Int.natCast_nonneg _
  unfold Rs.checkedI
  by_cases c : 0 ≤ s.2 - Int.ofNat d.size ∧ s.2 - Int.ofNat d.size ≤ 2 ^ 64 - 1
  · rw [if_pos c, if_pos ⟨by omega, by omega⟩]
    intro v e
    cases e
    exact ⟨_, rfl, _, _, rfl, rfl, by rw [h1], by dsimp only; omega, by dsimp only; omega⟩
  · rw [if_neg c]
    exact fun _ e => by cases e

theorem x4_f64 (p t : Array ℤ) (o : ℤ) (b : Bool) : X4Same (f64_at (α := α) p o b) (f64_at (p ++ t) o b) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_f32 (p t : Array ℤ) (o : ℤ) (b : Bool) : X4Same (f32_at (α := α) p o b) (f32_at (p ++ t) o b) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_i32 (p t : Array ℤ) (o : ℤ) (b : Bool) : X4Same (i32_at (α := α) p o b) (i32_at (α := α) (p ++ t) o b) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_u16 (p t : Array ℤ) (o : ℤ) : X4Same (u16_at (α := α) p o) (u16_at (α := α) (p ++ t) o) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_u32 (p t : Array ℤ) (o : ℤ) : X4Same (u32_at (α := α) p o) (u32_at (α := α) (p ++ t) o) := x4_part p t _ _ _ _ fun _ => x4_same _
theorem x4_u16_eq (p t : Array ℤ) (o : ℤ) (h : o + 2 ≤ p.size) : u16_at (α := α) (p ++ t) o = u16_at (α := α) p o := x4_part_eq p t _ _ _ h
theorem x4_u32_eq (p t : Array ℤ) (o : ℤ) (h : o + 4 ≤ p.size) : u32_at (α := α) (p ++ t) o = u32_at (α := α) p o := x4_part_eq p t _ _ _ h
theorem x4_f64_eq (p t : Array ℤ) (o : ℤ) (b : Bool) (h : o + 8 ≤ p.size) : f64_at (α := α) (p ++ t) o b = f64_at p o b := x4_part_eq p t _ _ _ h

theorem x4_same_ahead {β : Type} {x y : Option (Array (Array ℤ) × ℤ)} {f g : Array (Array ℤ) × ℤ → Option β} (h : X4Rel X4Ahead x y)
    (k : ∀ b m n, X4Same (f (b, m)) (g (b, n))) : X4Same (x >>= f) (y >>= g) := by
  intro v e
  cases hx : x with
  | none => rw [hx] at e; cases e
  | some a =>
    rw [hx] at e
    obtain ⟨⟨b, n⟩, hb, r, -⟩ := h a hx
    obtain ⟨b', m⟩ := a
    dsimp only at r
    subst r
    rw [hb]; exact k _ m n v e

theorem x4_most_cap (p : Array ℤ) : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (Int.ofNat p.size * DEFLATE_MOST (α := α))) ≤ 2 ^ 64 - 1 := by
  unfold Rs.imax Rs.imin; omega

theorem x4_most_le (p t : Array ℤ) : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (Int.ofNat p.size * DEFLATE_MOST (α := α))) ≤
    Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (Int.ofNat (p ++ t).size * DEFLATE_MOST (α := α))) := by
  have a : (Int.ofNat (p ++ t).size : ℤ) = Int.ofNat p.size + Int.ofNat t.size := x4_size p t
  have b : (0 : ℤ) ≤ Int.ofNat t.size := Int.natCast_nonneg _
  rw [a]
  unfold Rs.imax Rs.imin DEFLATE_MOST; omega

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
    iterate 5 refine x4_same_bind (x4_same _) fun _ _ => ?_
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
  · have h : ¬ Int.tdiv (d.size : ℤ) 8 < _ := h
    show ¬ Int.tdiv ((d ++ t).size : ℤ) 8 < _
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)] at h ⊢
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

/-- A file whose directory passes `cut_off` has whole the lists whose absence would mean something. -/
theorem x4_kept (p : Array ℤ) (e : Entry) (h : cut_off (α := α) e p = false) (m : e.tag ∈ OPTIONAL_TAGS (α := α)) : X4Here p e := by
  unfold X4Here x4_width
  unfold cut_off at h
  simp only [id_run, id_pure, id_bind] at h
  have c : (OPTIONAL_TAGS (α := α)).contains e.tag = true := by simpa using m
  have last : ∀ w : ℤ, (decide (w * e.n > 4) && (OPTIONAL_TAGS (α := α)).contains e.tag &&
      !((Option.map (fun x => decide (x ≤ Int.ofNat p.size))
        (Except.toOption (if 0 ≤ e.raw + w * e.n ∧ e.raw + w * e.n ≤ 2 ^ 64 - 1 then Except.ok (e.raw + w * e.n) else (Except.error () : Except Unit ℤ)))).getD false)) = false →
      e.n * w ≤ 4 ∨ e.raw + e.n * w ≤ p.size := by
    intro w h
    rw [c, Bool.and_true, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · left; have := of_decide_eq_false h; rw [mul_comm]; omega
    · right
      split at h
      · simp only [Except.toOption, Option.map_some, Option.getD_some, Bool.not_eq_false', decide_eq_true_eq] at h
        rw [mul_comm]; exact h
      · simp [Except.toOption] at h
  split at h
  all_goals first
    | (rename_i k; rw [k]; exact last _ h)
    | (rename_i k1 k2 k3 k4
       rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, mul_zero]; left; norm_num)

/-- A list cut off in the whole is cut off in the part. -/
theorem x4_kept_whole (p t : Array ℤ) (e : Entry) (h : cut_off (α := α) (e) (p ++ t) = true) : cut_off (α := α) e p = true := by
  have sz := x4_size p t
  have t0 : (0 : ℤ) ≤ t.size := by positivity
  unfold cut_off at h ⊢
  simp only [id_run, id_pure, id_bind] at h ⊢
  have last : ∀ w : ℤ, (decide (w * e.n > 4) && (OPTIONAL_TAGS (α := α)).contains e.tag &&
      !((Option.map (fun x => decide (x ≤ Int.ofNat (p ++ t).size))
        (Except.toOption (if 0 ≤ e.raw + w * e.n ∧ e.raw + w * e.n ≤ 2 ^ 64 - 1 then Except.ok (e.raw + w * e.n) else (Except.error () : Except Unit ℤ)))).getD false)) = true →
      (decide (w * e.n > 4) && (OPTIONAL_TAGS (α := α)).contains e.tag &&
      !((Option.map (fun x => decide (x ≤ Int.ofNat p.size))
        (Except.toOption (if 0 ≤ e.raw + w * e.n ∧ e.raw + w * e.n ≤ 2 ^ 64 - 1 then Except.ok (e.raw + w * e.n) else (Except.error () : Except Unit ℤ)))).getD false)) = true := by
    intro w h
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    by_cases q : 0 ≤ e.raw + w * e.n ∧ e.raw + w * e.n ≤ 2 ^ 64 - 1
    · rw [if_pos q] at h ⊢
      simp only [Except.toOption, Option.map_some, Option.getD_some, Bool.not_eq_true', decide_eq_false_iff_not, Int.ofNat_eq_natCast] at h ⊢
      omega
    · rw [if_neg q]; rfl
  split at h
  all_goals first
    | exact last _ h
    | cases h

section entries
variable (es : Array Entry) (p t : Array ℤ) (tag : ℤ) (here : ∀ e ∈ es, e.tag = tag → X4Here p e)
include here

theorem x4_find (e : Entry) (h : find (α := α) es tag = some e) : X4Here p e := by
  refine here e (Array.mem_of_find?_eq_some h) ?_
  have := Array.find?_some h
  exact of_decide_eq_true this

theorem x4_shorts : entry_shorts (α := α) es (p ++ t) tag = entry_shorts (α := α) es p tag := by
  unfold entry_shorts
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p tag here e f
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

theorem x4_u32s : entry_u32s (α := α) es (p ++ t) tag = entry_u32s (α := α) es p tag := by
  unfold entry_u32s
  rw [x4_shorts (α := α) es p t tag here]
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p tag here e f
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

theorem x4_f64s : entry_f64s (α := α) es (p ++ t) tag = entry_f64s es p tag := by
  unfold entry_f64s
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p tag here e f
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

theorem x4_ascii : ascii (α := α) es (p ++ t) tag = ascii (α := α) es p tag := by
  unfold ascii
  cases f : find (α := α) es tag with
  | none => rfl
  | some e =>
    have k := x4_find (α := α) es p tag here e f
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

theorem x4_usize : entry_usize (α := α) es (p ++ t) tag = entry_usize (α := α) es p tag := by
  unfold entry_usize; rw [x4_u32s (α := α) es p t tag here]

end entries

theorem x4_bands (es : Array Entry) (p t : Array ℤ) (here : ∀ e ∈ es, e.tag = 42112 → X4Here p e) (n : ℤ) :
    gdal_bands (α := α) es (p ++ t) n = gdal_bands es p n := by
  unfold gdal_bands; rw [x4_ascii (α := α) es p t _ here]

theorem x4_nodata (es : Array Entry) (p t : Array ℤ) (here : ∀ e ∈ es, e.tag = 42113 → X4Here p e) :
    gdal_nodata (α := α) es (p ++ t) = gdal_nodata es p := by
  unfold gdal_nodata; rw [x4_ascii (α := α) es p t _ here]

/-- A list that is read in the part is the list of the whole, wherever it lies. -/
theorem x4_shorts_same (es : Array Entry) (p t : Array ℤ) (tag : ℤ) : X4Same (entry_shorts (α := α) es p tag) (entry_shorts (α := α) es (p ++ t) tag) := by
  unfold entry_shorts
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_if (fun _ => x4_same _) fun _ => ?_
  refine x4_same_if (fun _ => x4_same _) fun _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun _ _ => x4_same _
  exact x4_same_bind (x4_u16 p t _) fun _ _ => x4_same _

theorem x4_u32s_same (es : Array Entry) (p t : Array ℤ) (tag : ℤ) : X4Same (entry_u32s (α := α) es p tag) (entry_u32s (α := α) es (p ++ t) tag) := by
  unfold entry_u32s
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_if (fun _ => x4_same_bind (x4_shorts_same es p t tag) fun _ _ => x4_same _) fun _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_if (fun _ => x4_same _) fun _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun _ _ => x4_same _
  exact x4_same_bind (x4_u32 p t _) fun _ _ => x4_same _

theorem x4_f64s_same (es : Array Entry) (p t : Array ℤ) (tag : ℤ) : X4Same (entry_f64s (α := α) es p tag) (entry_f64s es (p ++ t) tag) := by
  unfold entry_f64s
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_check (fun h => h) fun _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun _ _ => x4_same _
  exact x4_same_bind (x4_f64 p t _ _) fun _ _ => x4_same _

theorem x4_usize_same (es : Array Entry) (p t : Array ℤ) (tag : ℤ) : X4Same (entry_usize (α := α) es p tag) (entry_usize (α := α) es (p ++ t) tag) := by
  unfold entry_usize
  refine x4_same_bind (x4_same _) fun _ _ => ?_
  refine x4_same_if (fun _ => x4_same _) fun _ => ?_
  exact x4_same_bind (x4_u32s_same es p t tag) fun _ _ => x4_same _

theorem x4_extent (es : Array Entry) (p t : Array ℤ) (keys : ∀ e ∈ es, e.tag = 34735 → X4Here p e) (matrix : ∀ e ∈ es, e.tag = 34264 → X4Here p e)
    (w h : ℤ) : X4Same (tiff_extent (α := α) es p w h) (tiff_extent es (p ++ t) w h) := by
  unfold tiff_extent
  rw [x4_shorts (α := α) es p t _ keys, x4_f64s (α := α) es p t _ matrix]
  cases entry_shorts (α := α) es p 34735 <;> cases entry_f64s (α := α) es p 34264 <;> dsimp only
  · refine x4_same_bind (x4_f64s_same (α := α) es p t _) fun _ _ => ?_
    exact x4_same_bind (x4_f64s_same (α := α) es p t _) fun _ _ => x4_same _
  · exact x4_same _
  · refine x4_same_check (fun h => h) fun _ => ?_
    refine x4_same_bind (x4_same _) fun r _ => ?_
    split
    · exact x4_same _
    refine x4_same_bind (x4_f64s_same (α := α) es p t _) fun _ _ => ?_
    exact x4_same_bind (x4_f64s_same (α := α) es p t _) fun _ _ => x4_same _
  · exact x4_same _

set_option maxHeartbeats 2000000 in
/-- A GeoTIFF of `deformation` that is read is read the same with anything after it: whatever is cut in its directory, its lists or its blocks refuses it. -/
theorem x4_tiff (p t : Array ℤ) : X4Same (open_tiff (α := α) p) (open_tiff (p ++ t)) := by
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
  refine x4_same_bind (x4_same_array _ _ _ (fun i s => ?_) _) fun r hr => ?_
  · refine x4_same_bind (x4_u16 p t _) fun _ _ => ?_
    refine x4_same_bind (x4_u16 p t _) fun _ _ => ?_
    refine x4_same_bind (x4_u32 p t _) fun _ _ => ?_
    refine x4_same_bind (x4_u32 p t _) fun _ _ => ?_
    exact x4_same _
  generalize r.2 = es
  refine x4_same_check (fun h k => h ?_) fun cut => ?_
  · rw [Array.any_eq_true] at k ⊢
    obtain ⟨i, hi, k⟩ := k
    exact ⟨i, hi, x4_kept_whole p t _ k⟩
  have kept : ∀ tag : ℤ, tag ∈ OPTIONAL_TAGS (α := α) → ∀ e ∈ es, e.tag = tag → X4Here p e := by
    intro tag m e he rfl
    refine x4_kept (α := α) p e ?_ m
    by_contra c
    apply cut
    rw [Array.any_eq_true]
    obtain ⟨i, hi, q⟩ := Array.mem_iff_getElem.mp he
    exact ⟨i, hi, by rw [q]; simpa using c⟩
  have u : ∀ tag : ℤ, tag ∈ OPTIONAL_TAGS (α := α) → entry_usize (α := α) es (p ++ t) tag = entry_usize (α := α) es p tag :=
    fun tag m => x4_usize (α := α) es p t tag (kept tag m)
  simp only [u 277 (by simp [OPTIONAL_TAGS]), u 278 (by simp [OPTIONAL_TAGS]), u 322 (by simp [OPTIONAL_TAGS]), u 323 (by simp [OPTIONAL_TAGS]),
    x4_bands (α := α) es p t (kept _ (by simp [OPTIONAL_TAGS])), x4_nodata (α := α) es p t (kept _ (by simp [OPTIONAL_TAGS]))]
  have extent := x4_extent (α := α) es p t (kept _ (by simp [OPTIONAL_TAGS])) (kept _ (by simp [OPTIONAL_TAGS]))
  generalize entry_usize (α := α) es p 322 = tw
  generalize entry_usize (α := α) es p 323 = th
  refine x4_same_bind (x4_usize_same es p t _) fun _ _ => ?_
  refine x4_same_bind (x4_usize_same es p t _) fun _ _ => ?_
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
    refine x4_same_bind (x4_shorts_same es p t _) fun _ _ => ?_
    refine x4_same_bind (x4_shorts_same es p t _) fun _ _ => ?_
    refine x4_same_check (fun h => h) fun _ => ?_
    refine x4_same_check (fun h => h) fun _ => ?_
    refine x4_same_bind (x4_u32s_same es p t _) fun _ _ => ?_
    refine x4_same_bind (x4_u32s_same es p t _) fun _ _ => ?_
    refine x4_same_check (fun h => h) fun _ => ?_
    iterate 3 refine x4_same_bind (x4_same _) fun _ _ => ?_
    refine x4_same_ahead (x4_rel_array _ X4Ahead _ _ (fun x s r h => ?_) _ _ ⟨rfl, ?_, ?_⟩) fun _ _ _ => ?_
    on_goal 4 =>
      refine x4_same_if (fun _ => ?_) fun _ => ?_
      · refine x4_same_bind (x4_same _) fun _ _ => ?_
        exact x4_same_bind (extent _ _) fun _ _ => x4_same _
      · exact x4_same_bind (extent _ _) fun _ _ => x4_same _
    on_goal 2 => exact x4_most_le p t
    on_goal 2 => exact x4_most_cap (p ++ t)
    refine x4_rel_same _ fun _ => x4_rel_same _ fun _ => x4_rel_part p t _ _ _ _ fun _ => ?_
    refine x4_rel_if (fun _ => ?_) fun _ => x4_ahead_step _ s r h
    exact x4_rel_same _ fun _ => x4_ahead_step _ s r h

/-- For any place `n` where such a file is cut: the part that is left is refused, or read as the whole. -/
theorem x4_cut (file : Array ℤ) (n : ℕ) :
    (∀ g : Grid α, open_gtx (file.extract 0 n) = some g → open_gtx file = some g) ∧
    (∀ g : Grid α, open_ctable2 (file.extract 0 n) = some g → open_ctable2 file = some g) ∧
    (∀ g : Grid α, open_tiff (file.extract 0 n) = some g → open_tiff file = some g) := by
  have e : file.extract 0 n ++ file.extract n file.size = file := by
    apply Array.ext'
    simp [List.extract_eq_take_drop]
  refine ⟨fun g h => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← e]; exact x4_gtx _ _ g h
  · rw [← e]; exact x4_ctable2 _ _ g h
  · rw [← e]; exact x4_tiff _ _ g h

end ProjModel.X4CutTiff
