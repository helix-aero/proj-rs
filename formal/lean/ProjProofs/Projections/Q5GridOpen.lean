import ProjProofs.Projections.GrTree
import ProjModel.Gen.projections.gridshift.public'.s11

/-! # A grid file opened by the shifts: what each kind accepts, and the band every grid then has -/

namespace ProjModel.Gen.projections.gridshift.Q5Open

open ProjModel ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.GrTree

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

variable {α : Type} [Num α]

/-! ## Entering a grid keeps what is said of the bands -/

/-- Every grid of the set has the property `Q`. -/
def q5_each (Q : Node α → Prop) (S : GridSet α) : Prop := ∀ i : ℕ, ∀ h : i < S.nodes.size, Q S.nodes[i]

/-- A property that does not look at the place of the grid in the tree. -/
def q5_free (Q : Node α → Prop) : Prop := ∀ (m : Node α) ch inh, Q m → Q { m with children := ch, inherit := inh }

theorem q5_idx (Q : Node α → Prop) (a : Array (Node α)) (p : Int) (h : p.toNat < a.size) : Rs.idx a p = a[p.toNat] := by
  simp [Rs.idx, Array.getD, h]

theorem q5_push_kid (Q : Node α → Prop) (free : q5_free Q) (S : GridSet α) (p i : Int) (h : q5_each Q S) :
    q5_each Q { S with nodes := Rs.setIdx S.nodes p { Rs.idx S.nodes p with children := (Rs.idx S.nodes p).children.push i } } := by
  intro k hk
  simp only [Rs.setIdx, Array.size_setIfInBounds] at hk ⊢
  rw [Array.getElem_setIfInBounds hk]
  split
  · rename_i e
    have hp : p.toNat < S.nodes.size := by omega
    rw [q5_idx Q _ _ hp]
    exact free _ _ _ (h _ hp)
  · exact h k hk

theorem q5_nest (Q : Node α → Prop) (free : q5_free Q) (n : ℕ) : ∀ (S : GridSet α) (p i : Int), q5_each Q S →
    q5_each Q (GridSet.nest.deep n S p i) := by
  induction n with
  | zero => intro S p i _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro S p i h
    show q5_each Q (GridSet.nest.once (GridSet.nest.deep n) S p i)
    unfold GridSet.nest.once
    dsimp only
    split
    · exact ih _ _ _ h
    · exact q5_push_kid Q free S p i h

theorem q5_nest_all (Q : Node α → Prop) (free : q5_free Q) (S : GridSet α) (p i : Int) (h : q5_each Q S) :
    q5_each Q (GridSet.nest S p i) := by
  show q5_each Q (GridSet.nest.deep (Rs.loopFuel + 1) S p i)
  exact q5_nest Q free _ S p i h

theorem q5_note_root (S : GridSet α) (i : Int) : (GridSet.note_root S i).nodes = S.nodes := by
  unfold GridSet.note_root
  dsimp only
  split <;> rfl

attribute [local irreducible] GridSet.nest GridSet.note_root GridSet.find_name GridSet.kind_of Extent.contains in
theorem q5_insert (Q : Node α → Prop) (free : q5_free Q) (S : GridSet α) (n : Node α) (attach : Attach) (h : q5_each Q S)
    (hn : Q n) : q5_each Q (GridSet.insert S n attach) := by
  have push : ∀ inh, ∀ i : ℕ, ∀ hi : i < (S.nodes.push { n with inherit := inh }).size,
      Q (S.nodes.push { n with inherit := inh })[i] := by
    intro inh i hi
    rw [Array.getElem_push]
    split
    · exact h i ‹_›
    · exact free n n.children inh hn
  have root : ∀ (T : GridSet α) (i j : Int), q5_each Q T → q5_each Q (GridSet.note_root { T with roots := T.roots.push i } j) := by
    intro T i j hT
    unfold q5_each
    rw [q5_note_root]
    exact hT
  unfold GridSet.insert
  dsimp only
  generalize (if (Node.own_meta (α := α) n (-1) "TYPE").isEmpty = true then _ else none : Option Int) = inh
  have hp : q5_each Q { S with nodes := S.nodes.push { n with inherit := inh } } := push inh
  clear push
  generalize S.nodes.push { n with inherit := inh } = N at hp ⊢
  repeat first
    | exact q5_push_kid Q free { S with nodes := N } _ _ hp
    | exact q5_nest_all Q free _ _ _ hp
    | exact root _ _ _ hp
    | split

theorem q5_fresh (Q : Node α → Prop) : q5_each Q (GridSet.fresh (α := α)) := fun i h => absurd h (by simp [GridSet.fresh])

/-! ## Loops that may fail -/

/-- What holds of the answer, when there is one. -/
def q5_ok {ε β : Type} (Q : β → Prop) (x : Except ε β) : Prop := ∀ r, x = .ok r → Q r

theorem q5_ok_bind {ε β γ : Type} {Q : γ → Prop} {x : Except ε β} {k : β → Except ε γ}
    (h : ∀ b, x = .ok b → q5_ok Q (k b)) : q5_ok Q (x >>= k) := fun r e => by
  cases x with
  | error e' => cases e
  | ok b => exact h b rfl r e

theorem q5_ok_pure {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : q5_ok Q (pure b : Except ε β) := fun _ e => by
  cases e; exact h

theorem q5_ok_ok {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : q5_ok Q (.ok b : Except ε β) := fun _ e => by
  cases e; exact h

theorem q5_ok_throw {ε β : Type} {Q : β → Prop} {e : ε} : q5_ok Q (throw e : Except ε β) := fun _ h => by cases h

theorem q5_ok_throw_bind {ε β γ : Type} {Q : γ → Prop} {e : ε} {k : β → Except ε γ} :
    q5_ok Q ((throw e : Except ε β) >>= k) := fun _ h => by cases h

theorem q5_ok_ite {ε β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (hx : c → q5_ok Q x)
    (hy : ¬ c → q5_ok Q y) : q5_ok Q (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- A loop whose rounds all end with `yield`. -/
def q5_step {σ : Type} (I : σ → Prop) (r : ForInStep σ) : Prop := ∃ s, r = .yield s ∧ I s

theorem q5_ok_loop {ε ι σ : Type} {I : σ → Prop} (r : Array ι) (f : ι → σ → Except ε (ForInStep σ))
    (step : ∀ a s, I s → q5_ok (q5_step I) (f a s)) (init : σ) (h : I init) : q5_ok I (forIn r init f) := by
  rw [← Array.forIn_toList]
  generalize r.toList = l
  induction l generalizing init with
  | nil => exact q5_ok_pure h
  | cons a l ih =>
    rw [List.forIn_cons]
    refine q5_ok_bind fun b hb => ?_
    obtain ⟨s, rfl, hs⟩ := step a init h b hb
    exact ih s hs

/-! ## The bands of the grids of a set -/

/-- The grid has a band of latitude shifts and one of longitude shifts, among those of the file. -/
def q5_hbands (n : Node α) : Prop := ∃ s, n.horizontal = some s ∧ s.lat < n.spp ∧ s.lon < n.spp

/-- The grid has a band of heights, among those of the file. -/
def q5_vband (n : Node α) : Prop := ∃ b, n.vertical = some b ∧ b < n.spp

theorem q5_tiff_horizontal (ifds : Array (geotiff.RawIfd α)) :
    q5_ok (q5_each q5_hbands) (GridSet.from_tiff_horizontal ifds) := by
  unfold GridSet.from_tiff_horizontal
  dsimp only
  refine q5_ok_bind fun t ht => ?_
  have k := q5_ok_loop (I := fun s => q5_each q5_hbands s.1) _ _ ?_ _ (q5_fresh _) t ht
  · exact q5_ok_ite (fun _ => q5_ok_throw) (fun _ => q5_ok_pure k)
  intro a s hs
  refine q5_ok_bind fun b _ => q5_ok_ite (fun _ => q5_ok_pure ⟨_, rfl, hs⟩) fun _ => ?_
  refine q5_ok_ite (fun _ => q5_ok_ite (fun _ => q5_ok_throw) fun _ => q5_ok_pure ⟨_, rfl, hs⟩) fun _ => ?_
  refine q5_ok_bind fun u _ => ?_
  refine q5_ok_ite (fun _ => q5_ok_ite (fun _ => q5_ok_throw) fun _ => q5_ok_pure ⟨_, rfl, hs⟩) fun _ => ?_
  refine q5_ok_ite (fun _ => q5_ok_throw) fun c => ?_
  repeat first
    | exact q5_ok_throw
    | exact q5_ok_pure ⟨_, rfl, q5_insert _ (fun _ _ _ h => h) _ _ _ hs ⟨_, rfl, by
        simp only [not_or, not_le, ge_iff_le] at c; exact ⟨c.1.2, c.2⟩⟩⟩
    | refine q5_ok_bind fun _ _ => ?_
    | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
    | split

theorem q5_tiff_vertical (ifds : Array (geotiff.RawIfd α)) :
    q5_ok (q5_each q5_vband) (GridSet.from_tiff_vertical ifds) := by
  unfold GridSet.from_tiff_vertical
  dsimp only
  refine q5_ok_bind fun t ht => ?_
  have k := q5_ok_loop (I := fun s => q5_each q5_vband s.1) _ _ ?_ _ (q5_fresh _) t ht
  · exact q5_ok_ite (fun _ => q5_ok_throw) (fun _ => q5_ok_pure k)
  intro a s hs
  refine q5_ok_bind fun b _ => q5_ok_ite (fun _ => q5_ok_pure ⟨_, rfl, hs⟩) fun _ => ?_
  refine q5_ok_bind fun u _ => ?_
  refine q5_ok_ite (fun _ => q5_ok_ite (fun _ => q5_ok_throw) fun _ => q5_ok_pure ⟨_, rfl, hs⟩) fun _ => ?_
  exact q5_ok_ite (fun _ => q5_ok_throw) fun c =>
    q5_ok_pure ⟨_, rfl, q5_insert _ (fun _ _ _ h => h) _ _ _ hs ⟨_, rfl, not_le.mp c⟩⟩

theorem q5_from_ntv2 (grids : Array (ntv2.NtvGrid α)) : q5_each q5_hbands (GridSet.from_ntv2 grids) := by
  unfold GridSet.from_ntv2
  dsimp only
  rw [← Array.forIn_toList]
  generalize grids.toList = l
  change q5_each _ (Id.run (forIn l (GridSet.fresh (α := α)) _))
  generalize h : GridSet.fresh (α := α) = S
  have hS : q5_each q5_hbands S := h ▸ q5_fresh _
  clear h
  induction l generalizing S with
  | nil => exact hS
  | cons a l ih =>
    rw [List.forIn_cons]
    exact ih _ (q5_insert _ (fun _ _ _ h => h) _ _ _ hS ⟨_, rfl, by norm_num, by norm_num⟩)

theorem q5_from_ctable2 (bytes : Array Int) : q5_ok (q5_each q5_hbands) (GridSet.from_ctable2 (α := α) bytes) := by
  unfold GridSet.from_ctable2
  dsimp only
  repeat first
    | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
    | refine q5_ok_bind fun _ _ => ?_
    | exact q5_ok_throw
    | exact q5_ok_pure (q5_insert _ (fun _ _ _ h => h) _ _ _ (q5_fresh _) ⟨_, rfl, by norm_num, by norm_num⟩)

theorem q5_from_gtx (bytes : Array Int) : q5_ok (q5_each q5_vband) (GridSet.from_gtx (α := α) bytes) := by
  unfold GridSet.from_gtx
  dsimp only
  repeat first
    | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
    | refine q5_ok_bind fun _ _ => ?_
    | exact q5_ok_throw
    | exact q5_ok_pure (q5_insert _ (fun _ _ _ h => h) _ _ _ (q5_fresh _) ⟨_, rfl, by norm_num⟩)

/-! ## The three ways to open a file -/

attribute [local irreducible] GridSet.from_tiff_horizontal GridSet.from_tiff_vertical GridSet.from_ctable2 GridSet.from_gtx
  GridSet.from_ntv2 read_grid geotiff.load ntv2.load ntv1.load ntv2.is_ntv2 ntv1.is_ntv1 geotiff.is_tiff is_ctable2 gtx_name
  opened_name

/-- **Every grid of a set opened for a horizontal shift has its two bands**: whatever the format of the file (NTv2, NTv1, GeoTIFF,
CTable2, or the null grid, which has no grid), a grid of the set names a band of latitude shifts and one of longitude shifts,
both below its number of bands. -/
theorem q5_open_horizontal (name : String) (S : GridSet α) (h : open_horizontal name = .ok S) (i : ℕ) (hi : i < S.nodes.size) :
    ∃ s, S.nodes[i].horizontal = some s ∧ s.lat < S.nodes[i].spp ∧ s.lon < S.nodes[i].spp := by
  have k : q5_ok (q5_each q5_hbands) (open_horizontal (α := α) name) := by
    unfold open_horizontal
    dsimp only
    repeat first
      | exact q5_ok_pure (q5_from_ntv2 _)
      | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
      | exact q5_ok_throw
      | exact q5_tiff_horizontal _
      | exact q5_from_ctable2 _
      | refine q5_ok_bind fun _ _ => ?_
      | split
      | exact q5_ok_pure (fun i h => absurd h (Nat.not_lt_zero i))
  exact k S h i hi

/-- **Every grid of a set opened for a vertical shift has its band of heights**, below its number of bands, whatever the format
of the file (GeoTIFF, GTX, or the null grid, which has no grid). -/
theorem q5_open_vertical (name : String) (S : GridSet α) (h : open_vertical name = .ok S) (i : ℕ) (hi : i < S.nodes.size) :
    ∃ b, S.nodes[i].vertical = some b ∧ b < S.nodes[i].spp := by
  have k : q5_ok (q5_each q5_vband) (open_vertical (α := α) name) := by
    unfold open_vertical
    dsimp only
    repeat first
      | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
      | exact q5_ok_throw
      | exact q5_tiff_vertical _
      | exact q5_from_gtx _
      | refine q5_ok_bind fun _ _ => ?_
      | split
      | exact q5_ok_pure (fun i h => absurd h (Nat.not_lt_zero i))
  exact k S h i hi

/-! ## The format told -/

theorem q5_map_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {b : β} (h : Except.mapError f x = .ok b) : x = .ok b := by
  cases x with
  | error e => cases h
  | ok a => cases h; rfl

/-- **The format told is that of a reader which took the file**: a set opened names its format, never an empty text, and it is
one that this kind of shift reads: `null`, `gtiff`, `ntv2`, `ntv1`, `ctable2` for a horizontal one, `null`, `gtiff`, `gtx` for a
vertical one, `null`, `gtiff` for a generic one; `null` only for the request `null`. -/
theorem q5_opened_format (kind : public'.Kind) (request : String) (o : public'.Opened α)
    (h : public'.Opened.open' kind request = .ok o) :
    o.request = request ∧ (o.format = "null" ↔ request = "null") ∧
      o.format ∈ (match kind with
        | .Horizontal => ["null", "gtiff", "ntv2", "ntv1", "ctable2"]
        | .Vertical => ["null", "gtiff", "gtx"]
        | .Generic => ["null", "gtiff"]) := by
  unfold public'.Opened.open' at h
  obtain ⟨S, hS, h⟩ := except_bind h
  cases h
  have hS := q5_map_ok hS
  refine ⟨rfl, ?_⟩
  dsimp only
  unfold public'.format_of
  dsimp only
  by_cases n : request = "null"
  · rw [if_pos n]; cases kind <;> simp [n]
  rw [if_neg n]
  cases kind with
  | Horizontal =>
    unfold open_horizontal at hS
    dsimp only at hS
    rw [if_neg n] at hS
    obtain ⟨src, hr, hS⟩ := except_bind hS
    rw [hr]
    cases src with
    | Tiles ifds => simp [n]
    | Bytes bytes =>
      by_cases c1 : ntv2.is_ntv2 (α := α) bytes = true
      · simp [c1, n]
      by_cases c2 : ntv1.is_ntv1 (α := α) bytes = true
      · simp [c1, c2, n]
      by_cases c3 : geotiff.is_tiff (α := α) bytes = true
      · simp [c1, c2, c3, n]
      by_cases c4 : is_ctable2 (α := α) bytes = true
      · simp [c1, c2, c3, c4, n]
      · simp [c1, c2, c3, c4] at hS
  | Vertical =>
    unfold open_vertical at hS
    dsimp only at hS
    rw [if_neg n] at hS
    obtain ⟨src, hr, hS⟩ := except_bind hS
    rw [hr]
    cases src with
    | Tiles ifds => simp [n]
    | Bytes bytes =>
      by_cases c3 : geotiff.is_tiff (α := α) bytes = true
      · simp [c3, n]
      by_cases c4 : gtx_name (α := α) (opened_name (α := α) request) = true
      · simp [c3, c4, n]
      · simp [c3, c4] at hS
  | Generic =>
    unfold open_generic at hS
    dsimp only at hS
    rw [if_neg n] at hS
    obtain ⟨src, hr, hS⟩ := except_bind hS
    rw [hr]
    cases src with
    | Tiles ifds => simp [n]
    | Bytes bytes =>
      by_cases c3 : geotiff.is_tiff (α := α) bytes = true
      · simp [c3, n]
      · simp [c3] at hS

end ProjModel.Gen.projections.gridshift.Q5Open
