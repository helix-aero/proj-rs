import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01

/-! # A decoded chunk goes to its place in the image -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.U6Place

open Gen.projections.gridshift.geotiff.samples Gen.projections.gridshift.tiles

variable {α : Type} [Num α]

/-- `Rs.setIdx` in a loop: the slots `at' 0`, `at' 1`, ... of `a` receive `v 0`, `v 1`, ... -/
def u6_fill {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) : ℕ → Array β
  | 0 => a
  | n + 1 => (u6_fill a at' v n).setIfInBounds (at' n) (v n)

theorem u6_fill_size {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) (n : ℕ) : (u6_fill a at' v n).size = a.size := by
  induction n with
  | zero => rfl
  | succ n ih => simp [u6_fill, ih]

theorem u6_fill_get {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) (n : ℕ) (inj : ∀ i < n, ∀ j < n, at' i = at' j → i = j) (fits : ∀ i < n, at' i < a.size) :
    (∀ i < n, (u6_fill a at' v n)[at' i]? = some (v i)) ∧ ∀ j, (∀ i < n, at' i ≠ j) → (u6_fill a at' v n)[j]? = a[j]? := by
  induction n with
  | zero => exact ⟨fun i h => by omega, fun j _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi j hj => inj i (by omega) j (by omega)) (fun i hi => fits i (by omega))
    have sz := u6_fill_size a at' v n
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · unfold u6_fill
      rw [Array.getElem?_setIfInBounds]
      by_cases e : i = n
      · subst e
        rw [ite_eq_left rfl, ite_eq_left (by rw [sz]; exact fits i (by omega))]
      · rw [ite_eq_right (fun c => e (inj n (by omega) i hi c).symm)]
        exact h1 i (by omega)
    · unfold u6_fill
      rw [Array.getElem?_setIfInBounds, ite_eq_right (hj n (by omega))]
      exact h2 j fun i hi => hj i (by omega)

theorem u6_fill_congr {β : Type} (a : Array β) (at' at₂ : ℕ → ℕ) (v v₂ : ℕ → β) (n : ℕ) (h : ∀ i < n, at' i = at₂ i ∧ v i = v₂ i) : u6_fill a at' v n = u6_fill a at₂ v₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold u6_fill
    rw [ih fun i hi => h i (by omega), (h n (by omega)).1, (h n (by omega)).2]

/-- A loop whose step `i` either writes the slot number `start + i` or refuses. -/
theorem u6_from {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) (good : ℕ → Prop) [DecidablePred good] (start : ℕ) (body : ℤ → Array β → Except Unit (ForInStep (Array β))) (m : ℕ) :
    ∀ k, (∀ i : ℕ, k ≤ i → i < k + m → ∀ s : Array β, s.size = a.size → body i s = if good (start + i) then .ok (.yield (s.setIfInBounds (at' (start + i)) (v (start + i)))) else .error ()) →
    forIn ((List.range' k m).map fun j : ℕ => (j : ℤ)) (u6_fill a at' v (start + k)) body =
      if ∀ i < m, good (start + k + i) then .ok (u6_fill a at' v (start + k + m)) else .error () := by
  induction m with
  | zero => intro k _; rw [ite_eq_left (fun i hi => by omega)]; rfl
  | succ m ih =>
    intro k h
    rw [List.range'_succ, List.map_cons, List.forIn_cons, h k le_rfl (by omega) _ (u6_fill_size _ _ _ _)]
    by_cases g : good (start + k)
    · rw [ite_eq_left g]
      refine (ih (k + 1) fun i h1 h2 => h i (by omega) (by omega)).trans ?_
      have e : (∀ i < m, good (start + (k + 1) + i)) ↔ ∀ i < m + 1, good (start + k + i) := by
        constructor
        · intro c i hi
          rcases i with _ | i
          · exact g
          · have := c i (by omega); rwa [show start + (k + 1) + i = start + k + (i + 1) by omega] at this
        · intro c i hi
          have := c (i + 1) (by omega); rwa [show start + k + (i + 1) = start + (k + 1) + i by omega] at this
      simp only [e, show start + (k + 1) + m = start + k + (m + 1) by omega]
    · rw [ite_eq_right g, ite_eq_right (fun c => g (c 0 (by omega)))]
      rfl

theorem u6_from_zero {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) (good : ℕ → Prop) [DecidablePred good] (start : ℕ) (body : ℤ → Array β → Except Unit (ForInStep (Array β))) (m : ℕ)
    (h : ∀ i : ℕ, i < m → ∀ s : Array β, s.size = a.size → body i s = if good (start + i) then .ok (.yield (s.setIfInBounds (at' (start + i)) (v (start + i)))) else .error ()) :
    forIn (Rs.rangeI 0 m) (u6_fill a at' v start) body = if ∀ i < m, good (start + i) then .ok (u6_fill a at' v (start + m)) else .error () := by
  rw [← Array.forIn_toList]
  have := u6_from a at' v good start body m 0 (fun i _ hi => h i (by omega))
  simpa [Rs.rangeI, List.range_eq_range'] using this

/-- The same slots written by a loop in a loop, `c` at a time. -/
theorem u6_nested {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) (good : ℕ → Prop) [DecidablePred good] (c : ℕ) (body : ℤ → Array β → Except Unit (ForInStep (Array β))) (m : ℕ)
    (h : ∀ i : ℕ, i < m → body i (u6_fill a at' v (i * c)) = if ∀ j < c, good (i * c + j) then .ok (.yield (u6_fill a at' v (i * c + c))) else .error ()) :
    forIn (Rs.rangeI 0 m) a body = if ∀ i < m * c, good i then .ok (u6_fill a at' v (m * c)) else .error () := by
  have l : ∀ n k, k + n = m → forIn ((List.range' k n).map fun j : ℕ => (j : ℤ)) (u6_fill a at' v (k * c)) body =
      if ∀ i, k * c ≤ i → i < m * c → good i then .ok (u6_fill a at' v (m * c)) else .error () := by
    intro n
    induction n with
    | zero => intro k hk; rw [show k = m by omega, ite_eq_left (fun i h1 h2 => by omega)]; rfl
    | succ n ih =>
      intro k hk
      have le : k * c + c ≤ m * c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c (by omega)
      rw [List.range'_succ, List.map_cons, List.forIn_cons, h k (by omega)]
      by_cases g : ∀ j < c, good (k * c + j)
      · rw [ite_eq_left g]
        have := ih (k + 1) (by omega)
        rw [Nat.succ_mul] at this
        refine this.trans ?_
        have e : (∀ i, k * c + c ≤ i → i < m * c → good i) ↔ ∀ i, k * c ≤ i → i < m * c → good i := by
          refine ⟨fun x i h1 h2 => ?_, fun x i h1 h2 => x i (by omega) h2⟩
          by_cases q : i < k * c + c
          · have := g (i - k * c) (by omega); rwa [show k * c + (i - k * c) = i by omega] at this
          · exact x i (by omega) h2
        simp only [e]
      · rw [ite_eq_right g, ite_eq_right (fun x => g fun j hj => x _ (by omega) (by omega))]
        rfl
  rw [← Array.forIn_toList]
  have := l m 0 (by omega)
  simpa [Rs.rangeI, List.range_eq_range', u6_fill] using this

/-- The rows one after the other: each writes `n` slots. -/
def u6_grid {β : Type} (a : Array β) (at' : ℕ → ℕ → ℕ) (v : ℕ → ℕ → β) (n : ℕ) : ℕ → Array β
  | 0 => a
  | h + 1 => u6_fill (u6_grid a at' v n h) (at' h) (v h) n

theorem u6_grid_size {β : Type} (a : Array β) (at' : ℕ → ℕ → ℕ) (v : ℕ → ℕ → β) (n h : ℕ) : (u6_grid a at' v n h).size = a.size := by
  induction h with
  | zero => rfl
  | succ h ih => rw [u6_grid, u6_fill_size, ih]

theorem u6_grid_get {β : Type} (a : Array β) (at' : ℕ → ℕ → ℕ) (v : ℕ → ℕ → β) (n h : ℕ)
    (inj : ∀ r < h, ∀ r' < h, ∀ i < n, ∀ i' < n, at' r i = at' r' i' → r = r' ∧ i = i') (fits : ∀ r < h, ∀ i < n, at' r i < a.size) :
    (∀ r < h, ∀ i < n, (u6_grid a at' v n h)[at' r i]? = some (v r i)) ∧ ∀ j, (∀ r < h, ∀ i < n, at' r i ≠ j) → (u6_grid a at' v n h)[j]? = a[j]? := by
  induction h with
  | zero => exact ⟨fun r hr => by omega, fun j _ => rfl⟩
  | succ h ih =>
    obtain ⟨h1, h2⟩ := ih (fun r hr r' hr' => inj r (by omega) r' (by omega)) (fun r hr => fits r (by omega))
    obtain ⟨g1, g2⟩ := u6_fill_get (u6_grid a at' v n h) (at' h) (v h) n (fun i hi j hj e => (inj h (by omega) h (by omega) i hi j hj e).2)
      (fun i hi => by rw [u6_grid_size]; exact fits h (by omega) i hi)
    refine ⟨fun r hr i hi => ?_, fun j hj => ?_⟩
    · by_cases e : r = h
      · subst e; exact g1 i hi
      · refine (g2 _ fun i' hi' c => e (inj h (by omega) r hr i' hi' i hi c).1.symm).trans (h1 r (by omega) i hi)
    · exact (g2 j fun i hi => hj h (by omega) i hi).trans (h2 j fun r hr => hj r (by omega))

theorem u6_rows {β : Type} (a : Array β) (at' : ℕ → ℕ → ℕ) (v : ℕ → ℕ → β) (n : ℕ) (good : ℕ → Prop) [DecidablePred good] (body : ℤ → Array β → Except Unit (ForInStep (Array β))) (h : ℕ)
    (hb : ∀ r : ℕ, r < h → ∀ s : Array β, s.size = a.size → body r s = if good r then .ok (.yield (u6_fill s (at' r) (v r) n)) else .error ()) :
    forIn (Rs.rangeI 0 h) a body = if ∀ r < h, good r then .ok (u6_grid a at' v n h) else .error () := by
  have l : ∀ m k, k + m = h → forIn ((List.range' k m).map fun j : ℕ => (j : ℤ)) (u6_grid a at' v n k) body = if ∀ r, k ≤ r → r < h → good r then .ok (u6_grid a at' v n h) else .error () := by
    intro m
    induction m with
    | zero => intro k hk; rw [show k = h by omega, ite_eq_left (fun i h1 h2 => by omega)]; rfl
    | succ m ih =>
      intro k hk
      rw [List.range'_succ, List.map_cons, List.forIn_cons, hb k (by omega) _ (u6_grid_size _ _ _ _ _)]
      by_cases g : good k
      · rw [ite_eq_left g]
        refine (ih (k + 1) (by omega)).trans ?_
        have e : (∀ r, k + 1 ≤ r → r < h → good r) ↔ ∀ r, k ≤ r → r < h → good r := by
          refine ⟨fun x r h1 h2 => ?_, fun x r h1 h2 => x r (by omega) h2⟩
          by_cases q : r = k
          · rw [q]; exact g
          · exact x r (by omega) h2
        simp only [e]
      · rw [ite_eq_right g, ite_eq_right (fun x => g (x k le_rfl (by omega)))]
        rfl
  rw [← Array.forIn_toList]
  have := l h 0 (by omega)
  simpa [Rs.rangeI, List.range_eq_range', u6_grid] using this

theorem u6_rows_bind {β : Type} (a : Array β) (at' : ℕ → ℕ → ℕ) (v : ℕ → ℕ → β) (n : ℕ) (good : ℕ → Prop) [DecidablePred good] (body : ℤ → Array β → Except Unit (ForInStep (Array β))) (h : ℕ)
    (hb : ∀ r : ℕ, r < h → ∀ s : Array β, s.size = a.size → body r s = if good r then .ok (.yield (u6_fill s (at' r) (v r) n)) else .error ()) :
    (forIn (Rs.rangeI 0 h) a body >>= fun t => pure t) = if ∀ r < h, good r then .ok (u6_grid a at' v n h) else .error () := by
  rw [u6_rows a at' v n good body h hb]
  split <;> rfl

theorem u6_fill_loop {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) (n : ℕ) (body : ℤ → Array β → Except Unit (ForInStep (Array β)))
    (hb : ∀ i : ℕ, i < n → ∀ s, body i s = .ok (.yield (s.setIfInBounds (at' i) (v i)))) : forIn (Rs.rangeI 0 n) a body = .ok (u6_fill a at' v n) := by
  have := u6_from_zero a at' v (fun _ => True) 0 body n (fun i hi s _ => by rw [ite_eq_left trivial, Nat.zero_add]; exact hb i hi s)
  rw [ite_eq_left (fun _ _ => trivial), Nat.zero_add] at this
  exact this

/-! ## The windows -/

/-- The slot of the image for the sample `s` of the pixel (`row`, `col`) of the window, and its slot in the chunk. A separate plane has one sample for each pixel, that goes to the sample `plane`. -/
def u6_dst (width spp x0 y0 : ℕ) (separate : Bool) (plane row col s : ℕ) : ℕ := ((y0 + row) * width + x0 + col) * spp + (if separate then plane else s)
def u6_src (spp data_w : ℕ) (separate : Bool) (row col s : ℕ) : ℕ := (row * data_w + col) * (if separate then 1 else spp) + s

theorem u6_stage {γ : Type} (x : ℤ) (h0 : 0 ≤ x) (K : ℤ → Except Unit γ) : (Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) x) () >>= K) = if x ≤ 2 ^ 64 - 1 then K x else .error () := by
  unfold Rs.checkedI
  by_cases h : x ≤ 2 ^ 64 - 1
  · rw [ite_eq_left ⟨h0, h⟩, ite_eq_left h]; rfl
  · rw [ite_eq_right (fun c => h c.2), ite_eq_right h]; rfl

theorem u6_stage_two {γ : Type} (x y : ℤ) (h0 : 0 ≤ x) (h1 : 0 ≤ y) (K : ℤ → Except Unit γ) :
    (Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) y).bind fun offset => Rs.checkedI 0 (2 ^ 64 - 1) (x + offset)) () >>= K) = if x + y ≤ 2 ^ 64 - 1 then K (x + y) else .error () := by
  by_cases h : y ≤ 2 ^ 64 - 1
  · rw [show Rs.checkedI 0 (2 ^ 64 - 1) y = some y from ite_eq_left ⟨h1, h⟩]
    exact u6_stage (x + y) (by omega) K
  · rw [show Rs.checkedI 0 (2 ^ 64 - 1) y = none from ite_eq_right (fun c => h c.2), ite_eq_right (by omega)]
    rfl

theorem u6_stage_slice {γ : Type} (chunk : Array α) (src len : ℤ) (h0 : 0 ≤ src) (h1 : 0 ≤ len) (hc : chunk.size < 2 ^ 64) (K : Array α → Except Unit γ) :
    (Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) (src + len)).bind fun stop => if src ≤ stop ∧ stop ≤ Int.ofNat chunk.size then some (Rs.slice chunk src stop) else none) () >>= K) =
      if src + len ≤ chunk.size then K (Rs.slice chunk src (src + len)) else .error () := by
  have c : (Int.ofNat chunk.size) = (chunk.size : ℤ) := rfl
  unfold Rs.checkedI
  by_cases h : src + len ≤ chunk.size
  · rw [ite_eq_left (by omega), ite_eq_left h]
    simp only [Option.bind]
    rw [ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right h]
    by_cases g : 0 ≤ src + len ∧ src + len ≤ 2 ^ 64 - 1
    · rw [ite_eq_left g]
      simp only [Option.bind]
      rw [ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right g]; rfl

theorem u6_slice_idx {β : Type} [Inhabited β] (a : Array β) (src len i : ℕ) (h : src + len ≤ a.size) (hi : i < len) : Rs.idx (Rs.slice a src ((src + len : ℕ) : ℤ)) i = Rs.idx a ((src + i : ℕ) : ℤ) := by
  simp only [Rs.idx, Rs.slice, Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [ite_eq_left (by omega)]

variable (dest chunk : Array α) (width spp plane x0 y0 data_w copy_w copy_h : ℕ)

/-- Every sample of the window is in the chunk, and its place is in the image. -/
def U6Fits (separate : Bool) (row : ℕ) : Prop :=
  ∀ i < copy_w * (if separate then 1 else spp), row * data_w * (if separate then 1 else spp) + i < chunk.size ∧
    ((y0 + row) * width + x0) * spp + (if separate then plane + i * spp else i) < dest.size

open Classical in
theorem u6_written_separate (hd : dest.size < 2 ^ 64) (hc : chunk.size < 2 ^ 64) (hw : 0 < copy_w) (hp : plane < spp) :
    place_written (α := α) dest width spp .Separate plane x0 y0 data_w copy_w copy_h chunk =
      if ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w true r then
        .ok (u6_grid dest (fun r i => ((y0 + r) * width + x0) * spp + (plane + i * spp)) (fun r i => Rs.idx chunk ((r * data_w + i : ℕ) : ℤ)) copy_w copy_h) else .error () := by
  unfold place_written
  dsimp only
  simp only [ite_true, true_and]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine u6_rows_bind dest (fun r i => ((y0 + r) * width + x0) * spp + (plane + i * spp)) (fun r i => Rs.idx chunk ((r * data_w + i : ℕ) : ℤ)) copy_w
    (U6Fits dest chunk width spp plane x0 y0 data_w copy_w true) _ copy_h (fun r hr s hs => ?_)
  have inner : ∀ from' : Array α, (∀ i : ℕ, i < copy_w → Rs.idx from' i = Rs.idx chunk ((r * data_w + i : ℕ) : ℤ)) →
      (forIn (Rs.rangeI 0 (copy_w : ℤ)) s fun column t => (pure (ForInStep.yield (Rs.setIdx t (((((y0 + r) * width + x0) * spp + plane : ℕ) : ℤ) + column * (spp : ℤ)) (Rs.idx from' column))) : Except Unit _)) =
        .ok (u6_fill s (fun i => ((y0 + r) * width + x0) * spp + (plane + i * spp)) (fun i => Rs.idx chunk ((r * data_w + i : ℕ) : ℤ)) copy_w) := by
    intro from' h
    refine u6_fill_loop s _ _ copy_w _ (fun i hi t => ?_)
    rw [h i hi, show (((((y0 + r) * width + x0) * spp + plane : ℕ) : ℤ) + (i : ℤ) * (spp : ℤ)) = ((((y0 + r) * width + x0) * spp + (plane + i * spp) : ℕ) : ℤ) by push_cast; ring]
    rfl
  have fits : U6Fits dest chunk width spp plane x0 y0 data_w copy_w true r ↔ r * data_w + copy_w ≤ chunk.size ∧ ((y0 + r) * width + x0) * spp + plane + (copy_w - 1) * spp < dest.size := by
    unfold U6Fits
    simp only [ite_true, mul_one]
    constructor
    · intro h
      have := h (copy_w - 1) (by omega)
      omega
    · rintro ⟨h1, h2⟩ i hi
      have : i * spp ≤ (copy_w - 1) * spp := Nat.mul_le_mul_right spp (by omega)
      omega
  have e1 : ((r : ℤ) * (data_w : ℤ) * 1) = ((r * data_w : ℕ) : ℤ) := by push_cast; ring
  have e2 : (((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) * (spp : ℤ) = ((((y0 + r) * width + x0) * spp : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((copy_w : ℤ) - 1) * (spp : ℤ) = (((copy_w - 1) * spp : ℕ) : ℤ) := by push_cast [Nat.cast_sub (show 1 ≤ copy_w from hw)]; ring
  rw [e1, e2, e3]
  generalize hS : r * data_w = A at *
  generalize hD : ((y0 + r) * width + x0) * spp = D at *
  generalize hE : (copy_w - 1) * spp = E at *
  rw [u6_stage (A : ℤ) (by omega), u6_stage (D : ℤ) (by omega), u6_stage_slice chunk (A : ℤ) (copy_w : ℤ) (by omega) (by omega) hc]
  have zs : (Int.ofNat s.size) = (dest.size : ℤ) := by rw [hs]; rfl
  have rest : ∀ x : ℤ, x = D + plane → (Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) x) () = if D + plane ≤ 2 ^ 64 - 1 then .ok ((D + plane : ℕ) : ℤ) else .error ()) := by
    intro x hx
    subst hx
    by_cases h : D + plane ≤ 2 ^ 64 - 1
    · rw [ite_eq_left h, show Rs.checkedI 0 (2 ^ 64 - 1) ((D : ℤ) + plane) = some ((D : ℤ) + plane) from ite_eq_left ⟨by omega, by omega⟩]
      push_cast; rfl
    · rw [ite_eq_right h, show Rs.checkedI 0 (2 ^ 64 - 1) ((D : ℤ) + plane) = none from ite_eq_right (by omega)]; rfl
  rw [rest _ rfl]
  by_cases G : A + copy_w ≤ chunk.size ∧ D + plane + E < dest.size
  · rw [ite_eq_left (fits.2 G), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    show (Rs.okOr _ _ >>= _) = _
    rw [u6_stage_two ((D + plane : ℕ) : ℤ) (E : ℤ) (by omega) (by omega), ite_eq_left (by omega), zs, ite_eq_right (by omega)]
    rw [show (A : ℤ) + (copy_w : ℤ) = ((A + copy_w : ℕ) : ℤ) from (Nat.cast_add _ _).symm, inner _ (fun i hi => u6_slice_idx chunk A copy_w i G.1 hi)]
    rfl
  · rw [ite_eq_right (fun c => G (fits.1 c))]
    split
    · split
      · split
        · split
          · show (Rs.okOr _ _ >>= _) = _
            rw [u6_stage_two ((D + plane : ℕ) : ℤ) (E : ℤ) (by omega) (by omega)]
            split
            · rw [zs, ite_eq_left (by omega)]; rfl
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl

open Classical in
theorem u6_written_chunky (hd : dest.size < 2 ^ 64) (hc : chunk.size < 2 ^ 64) (hw : 0 < copy_w) (hp : 0 < spp) :
    place_written (α := α) dest width spp .Chunky plane x0 y0 data_w copy_w copy_h chunk =
      if ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w false r then
        .ok (u6_grid dest (fun r i => ((y0 + r) * width + x0) * spp + i) (fun r i => Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ)) (copy_w * spp) copy_h) else .error () := by
  unfold place_written
  dsimp only
  simp only [Bool.false_eq_true, ite_false, false_and]
  rw [ite_eq_right (by omega)]
  refine u6_rows_bind dest (fun r i => ((y0 + r) * width + x0) * spp + i) (fun r i => Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ)) (copy_w * spp)
    (U6Fits dest chunk width spp plane x0 y0 data_w copy_w false) _ copy_h (fun r hr s hs => ?_)
  have pos : 0 < copy_w * spp := Nat.mul_pos hw hp
  have inner : ∀ from' : Array α, (∀ i : ℕ, i < copy_w * spp → Rs.idx from' i = Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ)) →
      (forIn (Rs.rangeI 0 ((copy_w * spp : ℕ) : ℤ)) s fun column t => (pure (ForInStep.yield (Rs.setIdx t (((((y0 + r) * width + x0) * spp : ℕ) : ℤ) + column) (Rs.idx from' column))) : Except Unit _)) =
        .ok (u6_fill s (fun i => ((y0 + r) * width + x0) * spp + i) (fun i => Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ)) (copy_w * spp)) := by
    intro from' h
    refine u6_fill_loop s _ _ (copy_w * spp) _ (fun i hi t => ?_)
    rw [h i hi]
    rfl
  have fits : U6Fits dest chunk width spp plane x0 y0 data_w copy_w false r ↔ r * data_w * spp + copy_w * spp ≤ chunk.size ∧ ((y0 + r) * width + x0) * spp + copy_w * spp ≤ dest.size := by
    unfold U6Fits
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro h
      have := h (copy_w * spp - 1) (by omega)
      omega
    · rintro ⟨h1, h2⟩ i hi
      omega
  have e1 : ((r : ℤ) * (data_w : ℤ) * (spp : ℤ)) = ((r * data_w * spp : ℕ) : ℤ) := by push_cast; ring
  have e2 : (((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) * (spp : ℤ) = ((((y0 + r) * width + x0) * spp : ℕ) : ℤ) := by push_cast; ring
  have e3 : (copy_w : ℤ) * (spp : ℤ) = ((copy_w * spp : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3]
  generalize hS : r * data_w * spp = A at *
  generalize hD : ((y0 + r) * width + x0) * spp = D at *
  generalize hE : copy_w * spp = E at *
  have zs : (Int.ofNat s.size) = (dest.size : ℤ) := by rw [hs]; rfl
  rw [u6_stage (A : ℤ) (by omega), u6_stage (D : ℤ) (by omega), u6_stage (E : ℤ) (by omega), u6_stage_slice chunk (A : ℤ) (E : ℤ) (by omega) (by omega) hc,
    u6_stage ((D : ℤ) + (E : ℤ)) (by omega), zs]
  by_cases G : A + E ≤ chunk.size ∧ D + E ≤ dest.size
  · rw [ite_eq_left (fits.2 G), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    rw [show (A : ℤ) + (E : ℤ) = ((A + E : ℕ) : ℤ) from (Nat.cast_add _ _).symm, inner _ (fun i hi => u6_slice_idx chunk A E i G.1 hi)]
    rfl
  · rw [ite_eq_right (fun c => G (fits.1 c))]
    split
    · split
      · split
        · split
          · split
            · rw [ite_eq_left (by omega)]; rfl
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl

/-! ## The stand-in -/

theorem u6_nested_row {β : Type} (a : Array β) (at' : ℕ → ℕ) (v : ℕ → β) (good : ℕ → Prop) [DecidablePred good] (c m : ℕ) (g : ℤ → ℤ → Array β → Except Unit (ForInStep (Array β)))
    (hg : ∀ i : ℕ, i < m → ∀ k : ℕ, k < c → ∀ s : Array β, s.size = a.size → g i k s = if good (i * c + k) then .ok (.yield (s.setIfInBounds (at' (i * c + k)) (v (i * c + k)))) else .error ()) :
    (forIn (Rs.rangeI 0 m) a (fun col t => forIn (Rs.rangeI 0 c) t (g col) >>= fun t => pure (ForInStep.yield t)) >>= fun t => pure (ForInStep.yield t)) =
      if ∀ i < m * c, good i then .ok (.yield (u6_fill a at' v (m * c))) else .error () := by
  rw [u6_nested a at' v good c _ m (fun i hi => ?_)]
  · split <;> rfl
  · rw [u6_from_zero a at' v good (i * c) (g i) c (hg i hi)]
    split <;> rfl

open Classical in
theorem u6_plain_separate (hp : plane < spp) :
    place (α := α) dest width spp .Separate plane x0 y0 data_w copy_w copy_h chunk =
      if ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w true r then
        .ok (u6_grid dest (fun r i => ((y0 + r) * width + x0) * spp + (plane + i * spp)) (fun r i => Rs.idx chunk ((r * data_w + i : ℕ) : ℤ)) copy_w copy_h) else .error () := by
  unfold place
  dsimp only
  simp only [ite_true, true_and]
  rw [ite_eq_right (by omega)]
  refine u6_rows_bind dest (fun r i => ((y0 + r) * width + x0) * spp + (plane + i * spp)) (fun r i => Rs.idx chunk ((r * data_w + i : ℕ) : ℤ)) copy_w
    (U6Fits dest chunk width spp plane x0 y0 data_w copy_w true) _ copy_h (fun r hr s hs => ?_)
  have := u6_nested_row s (fun i => ((y0 + r) * width + x0) * spp + (plane + i * spp)) (fun i => Rs.idx chunk ((r * data_w + i : ℕ) : ℤ))
    (fun i => r * data_w * 1 + i < chunk.size ∧ ((y0 + r) * width + x0) * spp + (plane + i * spp) < dest.size) 1 copy_w (fun col k t =>
      if ((r : ℤ) * (data_w : ℤ) + col) * 1 + k ≥ Int.ofNat chunk.size ∨ ((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + col) * (spp : ℤ) + (plane : ℤ) ≥ Int.ofNat t.size then
        throw () >>= fun _ : PUnit => pure (ForInStep.yield (Rs.setIdx t ((((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + col) * (spp : ℤ)) + (plane : ℤ)) (Rs.idx chunk (((r : ℤ) * (data_w : ℤ) + col) * 1 + k))))
      else pure (ForInStep.yield (Rs.setIdx t ((((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + col) * (spp : ℤ)) + (plane : ℤ)) (Rs.idx chunk (((r : ℤ) * (data_w : ℤ) + col) * 1 + k)))))
      (fun i hi k hk t ht => ?_)
  · refine this.trans ?_
    unfold U6Fits
    simp only [mul_one, ite_true]
  · obtain rfl : k = 0 := by omega
    have a1 : ((r : ℤ) * (data_w : ℤ) + (i : ℤ)) * 1 + ((0 : ℕ) : ℤ) = ((r * data_w * 1 + (i * 1 + 0) : ℕ) : ℤ) := by push_cast; ring
    have a2 : ((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + (i : ℤ)) * (spp : ℤ) + (plane : ℤ) = ((((y0 + r) * width + x0) * spp + (plane + (i * 1 + 0) * spp) : ℕ) : ℤ) := by push_cast; ring
    have a3 : (Int.ofNat t.size) = (dest.size : ℤ) := by rw [ht, hs]; rfl
    have a4 : (Int.ofNat chunk.size) = (chunk.size : ℤ) := rfl
    rw [a1, a2, a3, a4]
    by_cases G : r * data_w * 1 + (i * 1 + 0) < chunk.size ∧ ((y0 + r) * width + x0) * spp + (plane + (i * 1 + 0) * spp) < dest.size
    · rw [ite_eq_left G, ite_eq_right (by omega)]
      simp only [mul_one]
      rfl
    · rw [ite_eq_right G, ite_eq_left (by omega)]; rfl

open Classical in
theorem u6_plain_chunky :
    place (α := α) dest width spp .Chunky plane x0 y0 data_w copy_w copy_h chunk =
      if ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w false r then
        .ok (u6_grid dest (fun r i => ((y0 + r) * width + x0) * spp + i) (fun r i => Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ)) (copy_w * spp) copy_h) else .error () := by
  unfold place
  dsimp only
  simp only [Bool.false_eq_true, ite_false, false_and]
  refine u6_rows_bind dest (fun r i => ((y0 + r) * width + x0) * spp + i) (fun r i => Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ)) (copy_w * spp)
    (U6Fits dest chunk width spp plane x0 y0 data_w copy_w false) _ copy_h (fun r hr s hs => ?_)
  have := u6_nested_row s (fun i => ((y0 + r) * width + x0) * spp + i) (fun i => Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ))
    (fun i => r * data_w * spp + i < chunk.size ∧ ((y0 + r) * width + x0) * spp + i < dest.size) spp copy_w (fun col k t =>
      if ((r : ℤ) * (data_w : ℤ) + col) * (spp : ℤ) + k ≥ Int.ofNat chunk.size ∨ ((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + col) * (spp : ℤ) + k ≥ Int.ofNat t.size then
        throw () >>= fun _ : PUnit => pure (ForInStep.yield (Rs.setIdx t ((((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + col) * (spp : ℤ)) + k) (Rs.idx chunk (((r : ℤ) * (data_w : ℤ) + col) * (spp : ℤ) + k))))
      else pure (ForInStep.yield (Rs.setIdx t ((((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + col) * (spp : ℤ)) + k) (Rs.idx chunk (((r : ℤ) * (data_w : ℤ) + col) * (spp : ℤ) + k)))))
      (fun i hi k hk t ht => ?_)
  · refine this.trans ?_
    unfold U6Fits
    simp only [Bool.false_eq_true, ite_false]
  · have a1 : ((r : ℤ) * (data_w : ℤ) + (i : ℤ)) * (spp : ℤ) + (k : ℤ) = ((r * data_w * spp + (i * spp + k) : ℕ) : ℤ) := by push_cast; ring
    have a2 : ((((y0 : ℤ) + (r : ℤ)) * (width : ℤ) + (x0 : ℤ)) + (i : ℤ)) * (spp : ℤ) + (k : ℤ) = ((((y0 + r) * width + x0) * spp + (i * spp + k) : ℕ) : ℤ) := by push_cast; ring
    have a3 : (Int.ofNat t.size) = (dest.size : ℤ) := by rw [ht, hs]; rfl
    have a4 : (Int.ofNat chunk.size) = (chunk.size : ℤ) := rfl
    rw [a1, a2, a3, a4]
    by_cases G : r * data_w * spp + (i * spp + k) < chunk.size ∧ ((y0 + r) * width + x0) * spp + (i * spp + k) < dest.size
    · rw [ite_eq_left G, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right G, ite_eq_left (by omega)]; rfl

/-! ## What the caller sees -/

theorem u6_grid_nothing {β : Type} (a : Array β) (at' : ℕ → ℕ → ℕ) (v : ℕ → ℕ → β) (h : ℕ) : u6_grid a at' v 0 h = a := by
  induction h with
  | zero => rfl
  | succ h ih => rw [u6_grid, ih]; rfl

theorem u6_pair (n a b a' b' : ℕ) (hb : b < n) (hb' : b' < n) (h : a * n + b = a' * n + b') : a = a' ∧ b = b' := by
  have e : ∀ x y : ℕ, y < n → (x * n + y) / n = x := by
    intro x y hy
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, Nat.zero_add]
  have : a = a' := by rw [← e a b hb, ← e a' b' hb', h]
  subst this
  exact ⟨rfl, by omega⟩

/-- For arrays that fit the memory, the copy that the source writes, a row at a time with its products checked on 64 bits, gives for every window what the stand-in gives sample by sample: the same image, or
the same refusal. -/
theorem u6_place_same (storage : Storage) (hd : dest.size < 2 ^ 64) (hc : chunk.size < 2 ^ 64) :
    place_written (α := α) dest width spp storage plane x0 y0 data_w copy_w copy_h chunk = place dest width spp storage plane x0 y0 data_w copy_w copy_h chunk := by
  cases storage with
  | Separate =>
    by_cases hp : plane < spp
    · by_cases hw : copy_w = 0
      · subst hw
        have v : ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w 0 true r := fun r _ i hi => by simp at hi
        rw [u6_plain_separate _ _ _ _ _ _ _ _ _ _ hp, u6_grid_nothing, ite_eq_left v]
        unfold place_written
        dsimp only
        simp only [ite_true, true_and]
        rw [ite_eq_right (by omega), ite_eq_left (.inl rfl)]
        rfl
      · rw [u6_plain_separate _ _ _ _ _ _ _ _ _ _ hp, u6_written_separate _ _ _ _ _ _ _ _ _ _ hd hc (by omega) hp]
    · have one : place_written (α := α) dest width spp .Separate plane x0 y0 data_w copy_w copy_h chunk = .error () := by
        unfold place_written
        dsimp only
        simp only [ite_true, true_and]
        rw [ite_eq_left (by omega)]; rfl
      have two : place (α := α) dest width spp .Separate plane x0 y0 data_w copy_w copy_h chunk = .error () := by
        unfold place
        dsimp only
        simp only [ite_true, true_and]
        rw [ite_eq_left (by omega)]; rfl
      rw [one, two]
  | Chunky =>
    by_cases z : copy_w * spp = 0
    · have v : ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w false r := fun r _ i hi => by
        simp only [Bool.false_eq_true, ite_false] at hi; omega
      rw [u6_plain_chunky, z, u6_grid_nothing, ite_eq_left v]
      unfold place_written
      dsimp only
      simp only [Bool.false_eq_true, ite_false, false_and]
      rw [ite_eq_left (by rcases Nat.mul_eq_zero.1 z with h | h <;> [left; right] <;> exact_mod_cast h)]
      rfl
    · rw [u6_plain_chunky, u6_written_chunky _ _ _ _ _ _ _ _ _ _ hd hc (Nat.pos_of_ne_zero fun c => z (by rw [c, Nat.zero_mul])) (Nat.pos_of_ne_zero fun c => z (by rw [c, Nat.mul_zero]))]

theorem u6_some (i : ℕ) (h : i < chunk.size) : some (Rs.idx chunk (i : ℤ)) = chunk[i]? := by
  simp [Rs.idx, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]

/-- A chunk put in the image. It is refused exactly when its plane is not a sample of the image, or when a sample of the window is past the end of the chunk or has its place past the end of the image.
Otherwise, for a window inside the width of the image, each sample of the window is in its place, every other number of the image is as it was, and the image has the same size. -/
theorem u6_place (storage : Storage) (hd : dest.size < 2 ^ 64) (hc : chunk.size < 2 ^ 64) :
    let separate := decide (storage = .Separate)
    let samples := if separate then 1 else spp
    let dst := u6_dst width spp x0 y0 separate plane
    let src := u6_src spp data_w separate
    (place_written (α := α) dest width spp storage plane x0 y0 data_w copy_w copy_h chunk = .error () ↔
        (storage = .Separate ∧ spp ≤ plane) ∨ ∃ row < copy_h, ∃ col < copy_w, ∃ s < samples, chunk.size ≤ src row col s ∨ dest.size ≤ dst row col s) ∧
      ∀ r, place_written (α := α) dest width spp storage plane x0 y0 data_w copy_w copy_h chunk = .ok r → r.size = dest.size ∧ (x0 + copy_w ≤ width →
        (∀ row < copy_h, ∀ col < copy_w, ∀ s < samples, src row col s < chunk.size ∧ r[dst row col s]? = chunk[src row col s]?) ∧
          ∀ j, (∀ row < copy_h, ∀ col < copy_w, ∀ s < samples, dst row col s ≠ j) → r[j]? = dest[j]?) := by
  dsimp only
  rw [u6_place_same dest chunk width spp plane x0 y0 data_w copy_w copy_h storage hd hc]
  cases storage with
  | Separate =>
    simp only [decide_true, ite_true, true_and]
    by_cases hp : plane < spp
    · have cells : (∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w true r) ↔ ∀ row < copy_h, ∀ col < copy_w, ∀ s < 1,
          u6_src spp data_w true row col s < chunk.size ∧ u6_dst width spp x0 y0 true plane row col s < dest.size := by
        unfold U6Fits u6_src u6_dst
        simp only [ite_true, mul_one]
        refine forall₂_congr fun r hr => forall₂_congr fun i hi => ⟨fun h s hs => ?_, fun h => ?_⟩
        · rw [add_mul _ i spp]; obtain rfl : s = 0 := by omega
          omega
        · have := h 0 (by omega); rw [add_mul _ i spp] at this; omega
      rw [u6_plain_separate _ _ _ _ _ _ _ _ _ _ hp]
      by_cases G : ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w true r
      · rw [ite_eq_left G]
        refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun r hr => ?_⟩
        · rcases h with h | ⟨row, h1, col, h2, s, h3, h4⟩
          · omega
          · have := cells.1 G row h1 col h2 s h3; omega
        · injection hr with hr
          subst hr
          refine ⟨u6_grid_size _ _ _ _ _, fun hx => ?_⟩
          have at' : ∀ row col, ((y0 + row) * width + x0) * spp + (plane + col * spp) = u6_dst width spp x0 y0 true plane row col 0 := by
            intro row col; unfold u6_dst; simp only [ite_true]; ring
          obtain ⟨g1, g2⟩ := u6_grid_get dest (fun r i => ((y0 + r) * width + x0) * spp + (plane + i * spp)) (fun r i => Rs.idx chunk ((r * data_w + i : ℕ) : ℤ)) copy_w copy_h (by
              intro r hr r' hr' i hi i' hi' e
              have e : ((y0 + r) * width + (x0 + i)) * spp + plane = ((y0 + r') * width + (x0 + i')) * spp + plane := by linarith
              have := (u6_pair spp _ _ _ _ hp hp e).1
              have := u6_pair width _ _ _ _ (by omega) (by omega) this
              omega) (by
              intro r hr i hi
              have := (cells.1 G r hr i hi 0 (by omega)).2
              rw [← at'] at this; exact this)
          refine ⟨fun row h1 col h2 s h3 => ?_, fun j hj => g2 j fun r hr i hi => ?_⟩
          · obtain rfl : s = 0 := by omega
            have fit := (cells.1 G row h1 col h2 0 (by omega)).1
            refine ⟨fit, ?_⟩
            have := g1 row h1 col h2
            rw [at'] at this
            rw [this, ← u6_some chunk _ fit]
            unfold u6_src; simp
          · rw [at']; exact hj r hr i hi 0 (by omega)
      · rw [ite_eq_right G]
        refine ⟨⟨fun _ => .inr ?_, fun _ => rfl⟩, fun r hr => (by cases hr)⟩
        by_contra c
        refine G (cells.2 fun row h1 col h2 s h3 => ?_)
        by_contra d
        exact c ⟨row, h1, col, h2, s, h3, by omega⟩
    · have : place (α := α) dest width spp .Separate plane x0 y0 data_w copy_w copy_h chunk = .error () := by
        unfold place
        dsimp only
        simp only [ite_true, true_and]
        rw [ite_eq_left (by omega)]
        rfl
      rw [this]
      exact ⟨⟨fun _ => .inl (by omega), fun _ => rfl⟩, fun r hr => (by cases hr)⟩
  | Chunky =>
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, false_and, false_or]
    have split' : ∀ i, i < copy_w * spp → i / spp < copy_w ∧ i % spp < spp ∧ i / spp * spp + i % spp = i := by
      intro i hi
      have : 0 < spp := Nat.pos_of_ne_zero fun c => by rw [c, Nat.mul_zero] at hi; omega
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi), Nat.mod_lt _ this, by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _⟩
    have join : ∀ col s, col < copy_w → s < spp → col * spp + s < copy_w * spp := by
      intro col s h1 h2
      have := Nat.mul_le_mul_right spp (show col + 1 ≤ copy_w from h1)
      rw [Nat.succ_mul] at this; omega
    have at' : ∀ row col s, ((y0 + row) * width + x0) * spp + (col * spp + s) = u6_dst width spp x0 y0 false plane row col s := by
      intro row col s; unfold u6_dst; simp only [Bool.false_eq_true, ite_false]; ring
    have from' : ∀ row col s, row * data_w * spp + (col * spp + s) = u6_src spp data_w false row col s := by
      intro row col s; unfold u6_src; simp only [Bool.false_eq_true, ite_false]; ring
    have cells : (∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w false r) ↔ ∀ row < copy_h, ∀ col < copy_w, ∀ s < spp,
        u6_src spp data_w false row col s < chunk.size ∧ u6_dst width spp x0 y0 false plane row col s < dest.size := by
      unfold U6Fits
      simp only [Bool.false_eq_true, ite_false]
      refine forall₂_congr fun r hr => ⟨fun h col h1 s h2 => ?_, fun h i hi => ?_⟩
      · rw [← at', ← from']; exact h _ (join col s h1 h2)
      · obtain ⟨h1, h2, h3⟩ := split' i hi
        have := h _ h1 _ h2
        rwa [← at', ← from', h3] at this
    rw [u6_plain_chunky]
    by_cases G : ∀ r < copy_h, U6Fits dest chunk width spp plane x0 y0 data_w copy_w false r
    · rw [ite_eq_left G]
      refine ⟨⟨fun h => (by cases h), fun ⟨row, h1, col, h2, s, h3, h4⟩ => ?_⟩, fun r hr => ?_⟩
      · have := cells.1 G row h1 col h2 s h3; omega
      · injection hr with hr
        subst hr
        refine ⟨u6_grid_size _ _ _ _ _, fun hx => ?_⟩
        obtain ⟨g1, g2⟩ := u6_grid_get dest (fun r i => ((y0 + r) * width + x0) * spp + i) (fun r i => Rs.idx chunk ((r * data_w * spp + i : ℕ) : ℤ)) (copy_w * spp) copy_h (by
            intro r hr r' hr' i hi i' hi' e
            obtain ⟨h1, h2, h3⟩ := split' i hi
            obtain ⟨k1, k2, k3⟩ := split' i' hi'
            have e : ((y0 + r) * width + (x0 + i / spp)) * spp + i % spp = ((y0 + r') * width + (x0 + i' / spp)) * spp + i' % spp := by linarith
            obtain ⟨e1, e2⟩ := u6_pair spp _ _ _ _ h2 k2 e
            obtain ⟨e3, e4⟩ := u6_pair width _ _ _ _ (by omega) (by omega) e1
            refine ⟨by omega, ?_⟩
            rw [← h3, ← k3, e2, show i / spp = i' / spp by omega]) (by
            intro r hr i hi
            exact ((G r hr) i hi).2)
        refine ⟨fun row h1 col h2 s h3 => ?_, fun j hj => g2 j fun r hr i hi => ?_⟩
        · have fit := (cells.1 G row h1 col h2 s h3).1
          refine ⟨fit, ?_⟩
          have := g1 row h1 _ (join col s h2 h3)
          rw [at', from'] at this
          rw [this, ← u6_some chunk _ fit]
        · obtain ⟨h1, h2, h3⟩ := split' i hi
          have := hj r hr _ h1 _ h2
          rwa [← at', h3] at this
    · rw [ite_eq_right G]
      refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun r hr => (by cases hr)⟩
      by_contra c
      refine G (cells.2 fun row h1 col h2 s h3 => ?_)
      by_contra d
      exact c ⟨row, h1, col, h2, s, h3, by omega⟩

end ProjModel.U6Place
