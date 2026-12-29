import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.s06

/-! # The tree of grids of a set: where a point is looked for, where a new grid goes -/

namespace ProjModel.Gen.projections.gridshift.GrTree

open ProjModel ProjModel.Gen.projections.gridshift

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {α : Type} [Num α]

/-- The grids directly under grid `i`. -/
def kids (S : GridSet α) (i : Int) : Array Int := (Rs.idx S.nodes i).children

/-- Grid `c` holds the point, with the tolerance of the search mode. -/
def holds (S : GridSet α) (m : Eps) (x y : α) (c : Int) : Bool :=
  point_in (Rs.idx S.nodes c).extent x y
    (match m with | .Horizontal => Extent.epsilon (Rs.idx S.nodes c).extent | .Strict => 0.0)

/-- Every child is a grid of the set, entered after its parent. -/
def Ordered (S : GridSet α) : Prop :=
  ∀ i : Int, 0 ≤ i → i < S.nodes.size → ∀ c ∈ kids S i, i < c ∧ c < S.nodes.size

/-- Descent from `i` to `j` through children that hold the point. -/
inductive Descent (S : GridSet α) (m : Eps) (x y : α) : Int → Int → Prop
  | here (i : Int) : Descent S m x y i i
  | down (i c j : Int) : c ∈ kids S i → holds S m x y c = true → Descent S m x y c j → Descent S m x y i j

theorem deepest_once (rec' : GridSet α → Int → α → α → Eps → Int) (S : GridSet α) (i : Int) (x y : α) (m : Eps) :
    GridSet.deepest.once rec' S i x y m
      = match (kids S i).toList.find? (holds S m x y) with
        | some c => rec' S c x y m
        | none => i := by
  unfold GridSet.deepest.once kids
  rw [← Array.forIn_toList]
  cases m <;>
  induction (Rs.idx S.nodes i).children.toList with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.find?_cons]
    cases h : holds S _ x y a with
    | true =>
      have h' := h
      unfold holds at h'
      simp only [h', if_true]
      rfl
    | false =>
      have h' := h
      unfold holds at h'
      simp only [h', Bool.false_eq_true, if_false]
      exact ih

/-- What a search from grid `i` ends on: a grid of the set, reached from `i` through children that hold the point,
none of whose own children holds it. -/
structure Found (S : GridSet α) (m : Eps) (x y : α) (i r : Int) : Prop where
  descent : Descent S m x y i r
  after : i ≤ r
  inside : r < S.nodes.size
  finest : ∀ c ∈ kids S r, holds S m x y c = false

theorem deepest_deep (S : GridSet α) (ord : Ordered S) (m : Eps) (x y : α) (n : ℕ) :
    ∀ i : Int, 0 ≤ i → i < S.nodes.size → S.nodes.size - i ≤ n →
      Found S m x y i (GridSet.deepest.deep n S i x y m) := by
  induction n with
  | zero => intro i _ h1 h2; omega
  | succ n ih =>
    intro i h0 h1 h2
    show Found S m x y i (GridSet.deepest.once (GridSet.deepest.deep n) S i x y m)
    rw [deepest_once]
    cases h : (kids S i).toList.find? (holds S m x y) with
    | none =>
      refine ⟨.here i, le_refl _, h1, fun c hc => ?_⟩
      have := List.find?_eq_none.mp h c (by simpa using hc)
      simpa using this
    | some c =>
      have hc : c ∈ kids S i := by simpa using List.mem_of_find?_eq_some h
      have hh : holds S m x y c = true := List.find?_some h
      obtain ⟨o1, o2⟩ := ord i h0 h1 c hc
      obtain ⟨a, b, d, e⟩ := ih c (by omega) o2 (by omega)
      exact ⟨.down i c _ hc hh a, by show i ≤ GridSet.deepest.deep n S c x y m; omega, d, e⟩

/-- **The grid found under a grid is the finest on its way down**: it is reached from it through children that hold the
point, it is a grid of the set, and none of its own children holds the point. -/
theorem deepest_spec (S : GridSet α) (ord : Ordered S) (size : S.nodes.size ≤ Rs.loopFuel) (m : Eps) (x y : α) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < S.nodes.size) :
    Found S m x y i (GridSet.deepest S i x y m) :=
  deepest_deep S ord m x y (Rs.loopFuel + 1) i h0 h1 (by omega)

theorem Descent.holds_last {S : GridSet α} {m : Eps} {x y : α} {i j : Int} (d : Descent S m x y i j)
    (h : holds S m x y i = true) : holds S m x y j = true := by
  induction d with
  | here => exact h
  | down i c j _ hc _ ih => exact ih hc

/-! ## Entering a grid -/

/-- `id` added at the end of the children of `p`. -/
def pushKid (S : GridSet α) (p id' : Int) : GridSet α :=
  { S with nodes := Rs.setIdx S.nodes p { Rs.idx S.nodes p with children := (Rs.idx S.nodes p).children.push id' } }

/-- The envelope of `c` holds that of `i`. -/
def around (S : GridSet α) (i c : Int) : Bool := Extent.contains (Rs.idx S.nodes c).extent (Rs.idx S.nodes i).extent

theorem nest_once (rec' : GridSet α → Int → Int → GridSet α) (S : GridSet α) (p i : Int) :
    GridSet.nest.once rec' S p i
      = match (kids S p).find? (around S i) with
        | some c => rec' S c i
        | none => pushKid S p i := by
  unfold GridSet.nest.once
  have e : (Rs.idx S.nodes p).children.find?
      (fun child => (Rs.idx S.nodes child).extent.contains (Rs.idx S.nodes i).extent) = (kids S p).find? (around S i) := rfl
  simp only [e]
  cases (kids S p).find? (around S i) <;> rfl

theorem nest_deep (S : GridSet α) (i : Int)
    (ord : ∀ p : Int, 0 ≤ p → p < i → ∀ c ∈ kids S p, p < c ∧ c < i) (n : ℕ) :
    ∀ p : Int, 0 ≤ p → p < i → i - p ≤ n →
      ∃ q : Int, p ≤ q ∧ q < i ∧ GridSet.nest.deep n S p i = pushKid S q i ∧
        (around S i p = true → around S i q = true) ∧ ∀ c ∈ kids S q, around S i c = false := by
  induction n with
  | zero => intro p _ h1 h2; omega
  | succ n ih =>
    intro p h0 h1 h2
    show ∃ q : Int, p ≤ q ∧ q < i ∧ GridSet.nest.once (GridSet.nest.deep n) S p i = pushKid S q i ∧ _
    rw [nest_once]
    cases h : (kids S p).find? (around S i) with
    | none =>
      exact ⟨p, le_refl _, h1, rfl, id, fun c hc => by simpa using Array.find?_eq_none.mp h c hc⟩
    | some c =>
      have hc : c ∈ kids S p := Array.mem_of_find?_eq_some h
      have hh : around S i c = true := Array.find?_some h
      obtain ⟨o1, o2⟩ := ord p h0 h1 c hc
      obtain ⟨q, a, b, e, f, g⟩ := ih c (by omega) o2 (by omega)
      exact ⟨q, by omega, b, e, fun _ => f hh, g⟩

/-- **A grid is entered once, as deep as it fits**: `nest` changes nothing but the children of one grid `q`, to which
it adds the new one; `q` holds the envelope of the new grid when the grid it started from does, and no child of `q`
holds it. -/
theorem nest_spec (S : GridSet α) (p i : Int) (ord : ∀ p : Int, 0 ≤ p → p < i → ∀ c ∈ kids S p, p < c ∧ c < i)
    (h0 : 0 ≤ p) (h1 : p < i) (size : i ≤ Rs.loopFuel) :
    ∃ q : Int, p ≤ q ∧ q < i ∧ GridSet.nest S p i = pushKid S q i ∧
      (around S i p = true → around S i q = true) ∧ ∀ c ∈ kids S q, around S i c = false :=
  nest_deep S i ord (Rs.loopFuel + 1) p h0 h1 (by push_cast; omega)

/-! ## The set after a grid is entered -/

/-- A sound tree: children come after their parent, and every grid is a root or the child of one grid, once. -/
structure Tree (S : GridSet α) : Prop where
  ordered : Ordered S
  once : (S.roots.toList ++ S.nodes.toList.flatMap (·.children.toList)).Perm ((List.range S.nodes.size).map Int.ofNat)

/-- The envelope of every grid lies in the envelope of its parent. -/
def Nested (S : GridSet α) : Prop :=
  ∀ i : Int, 0 ≤ i → i < S.nodes.size → ∀ c ∈ kids S i, around S c i = true

theorem idx_push_lt {β : Type} [Inhabited β] (a : Array β) (b : β) (i : Int) (h0 : 0 ≤ i) (h : i < a.size) :
    Rs.idx (a.push b) i = Rs.idx a i := by
  unfold Rs.idx
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt (by omega),
    Array.getElem?_eq_getElem]

theorem idx_push_eq {β : Type} [Inhabited β] (a : Array β) (b : β) : Rs.idx (a.push b) (a.size : Int) = b := by
  unfold Rs.idx
  simp

theorem idx_set {β : Type} [Inhabited β] (a : Array β) (b : β) (i j : Int) (h0 : 0 ≤ i) (h1 : 0 ≤ j)
    (h : i < a.size) : Rs.idx (Rs.setIdx a i b) j = if j = i then b else Rs.idx a j := by
  unfold Rs.idx Rs.setIdx
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases c : j = i
  · subst c; simp [show j.toNat < a.size by omega]
  · rw [if_neg (by omega), if_neg c]

theorem Tree.root_range {S : GridSet α} (t : Tree S) : ∀ r ∈ S.roots, 0 ≤ r ∧ r < S.nodes.size := by
  intro r hr
  have : r ∈ (List.range S.nodes.size).map Int.ofNat := t.once.mem_iff.mp (by simp [hr])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp this
  rw [List.mem_range] at hk
  exact ⟨by simp, by simpa using hk⟩

/-- `n` entered in `S` as a root, or under one grid `q`. -/
def Placed (S : GridSet α) (n : Node α) (attach : Attach) (T : GridSet α) : Prop :=
  ∃ n' : Node α, n' = { n with inherit := n'.inherit } ∧ T.null = S.null ∧
    ((T.nodes = S.nodes.push n' ∧ T.roots = S.roots.push (S.nodes.size : Int)) ∨
      ∃ q : Int, 0 ≤ q ∧ q < S.nodes.size ∧ T = pushKid { S with nodes := S.nodes.push n' } q (S.nodes.size : Int) ∧
        (attach = Attach.Extent → Extent.contains (Rs.idx S.nodes q).extent n.extent = true))

theorem note_root_same (U : GridSet α) (i : Int) : (GridSet.note_root U i).nodes = U.nodes ∧
    (GridSet.note_root U i).roots = U.roots ∧ (GridSet.note_root U i).null = U.null := by
  unfold GridSet.note_root
  by_cases c : U.first_root.isNone = true <;> simp [c, Id.run, pure]

theorem find_name_range (U : GridSet α) (name : String) (skip pid : Int) (h : GridSet.find_name U name skip = some pid) :
    0 ≤ pid ∧ pid < U.nodes.size ∧ pid ≠ skip := by
  unfold GridSet.find_name at h
  obtain ⟨x, hx, hv⟩ := Array.exists_of_findSome?_eq_some h
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  simp only [Array.getElem_mapIdx] at hv
  split at hv
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    injection hv with hv
    subst hv
    refine ⟨by simp, by simpa using hi, c.1⟩
  · cases hv

theorem insert_placed (S : GridSet α) (n : Node α) (attach : Attach) (t : Tree S)
    (size : S.nodes.size ≤ Rs.loopFuel) : Placed S n attach (GridSet.insert S n attach) := by
  have asRoot : ∀ (I : Option Int) (U : GridSet α), U.nodes = S.nodes.push { n with inherit := I } →
      U.roots = S.roots.push (S.nodes.size : Int) →
      U.null = S.null → Placed S n attach (GridSet.note_root U (S.nodes.size : Int)) := by
    intro I U a b c
    obtain ⟨a', b', c'⟩ := note_root_same U (S.nodes.size : Int)
    exact ⟨_, rfl, by rw [c', c], .inl ⟨by rw [a', a], by rw [b', b]⟩⟩
  have asKid : ∀ (I : Option Int) (q : Int), 0 ≤ q → q < S.nodes.size →
      (attach = Attach.Extent → Extent.contains (Rs.idx S.nodes q).extent n.extent = true) →
      Placed S n attach (pushKid { S with nodes := S.nodes.push { n with inherit := I } } q (S.nodes.size : Int)) :=
    fun I q h0 h1 h => ⟨_, rfl, rfl, .inr ⟨q, h0, h1, rfl, h⟩⟩
  have tail : ∀ (I : Option Int) (f : Int → Bool)
      (hf : ∀ r, f r = true → Extent.contains (Rs.idx (S.nodes.push { n with inherit := I }) r).extent
        (Rs.idx (S.nodes.push { n with inherit := I }) (S.nodes.size : Int)).extent = true),
      Placed S n attach
        (match S.roots.find? f with
        | some root => GridSet.nest { S with nodes := S.nodes.push { n with inherit := I } } root (S.nodes.size : Int)
        | _ => GridSet.note_root
            { S with nodes := S.nodes.push { n with inherit := I }, roots := S.roots.push (S.nodes.size : Int) }
            (S.nodes.size : Int)) := by
    intro I f hf
    cases h : S.roots.find? f with
    | none => exact asRoot I _ rfl rfl rfl
    | some root =>
      obtain ⟨r0, r1⟩ := t.root_range root (Array.mem_of_find?_eq_some h)
      have ord : ∀ p : Int, 0 ≤ p → p < S.nodes.size →
          ∀ c ∈ kids { S with nodes := S.nodes.push { n with inherit := I } } p, p < c ∧ c < S.nodes.size := by
        intro p p0 p1 c hc
        unfold kids at hc
        rw [idx_push_lt _ _ _ p0 p1] at hc
        exact t.ordered p p0 p1 c hc
      obtain ⟨q, q0, q1, e, cont, _⟩ := nest_spec { S with nodes := S.nodes.push { n with inherit := I } } root
        (S.nodes.size : Int) ord r0 r1 (by exact_mod_cast size)
      show Placed S n attach (GridSet.nest _ root _)
      rw [e]
      refine asKid I q (by omega) q1 fun _ => ?_
      have := cont (hf root (Array.find?_some h))
      unfold around at this
      rwa [idx_push_lt _ _ _ (by omega) q1, idx_push_eq] at this
  unfold GridSet.insert
  simp only [Id.run, pure, bind, Int.ofNat_eq_natCast]
  generalize (if (Node.own_meta n (-1) "TYPE").isEmpty = true then _ else _ : Option Int) = I
  split
  · split
    · rename_i pid hp
      obtain ⟨p0, p1, p2⟩ := find_name_range _ _ _ _ hp
      simp only [Array.size_push, Nat.cast_add, Nat.cast_one] at p1
      have p1' : pid < S.nodes.size := by omega
      cases attach with
      | ParentName => exact asKid I pid p0 p1' fun ha => by cases ha
      | Extent =>
        dsimp only
        simp only [Bool.false_eq_true, false_or]
        split
        · rename_i c
          refine asKid I pid p0 p1' fun _ => ?_
          rwa [idx_push_lt _ _ _ p0 p1', idx_push_eq] at c
        · exact tail I _ fun r h => (Bool.and_eq_true_iff.mp h).2
    · split
      · exact asRoot I _ rfl rfl rfl
      · exact tail I _ fun r h => (Bool.and_eq_true_iff.mp h).2
  · split
    · exact asRoot I _ rfl rfl rfl
    · exact tail I _ fun r h => (Bool.and_eq_true_iff.mp h).2

omit [Num α] in
theorem flat_set (l : List (Node α)) (p : ℕ) (h : p < l.length) (c : Int) :
    ((l.set p { l[p] with children := l[p].children.push c }).flatMap (·.children.toList)).Perm
      (c :: l.flatMap (·.children.toList)) := by
  induction l generalizing p with
  | nil => simp at h
  | cons a l ih =>
    cases p with
    | zero =>
      simp only [List.set_cons_zero, List.flatMap_cons, List.getElem_cons_zero, Array.toList_push,
        List.append_assoc, List.singleton_append]
      exact List.perm_middle
    | succ p =>
      simp only [List.set_cons_succ, List.flatMap_cons, List.getElem_cons_succ]
      exact ((ih p (by simpa using h)).append_left _).trans List.perm_middle

theorem pushKid_refs (U : GridSet α) (q i : Int) (h0 : 0 ≤ q) (h1 : q < U.nodes.size) :
    ((pushKid U q i).nodes.toList.flatMap (·.children.toList)).Perm (i :: U.nodes.toList.flatMap (·.children.toList)) := by
  have hq : q.toNat < U.nodes.toList.length := by simp; omega
  have e : Rs.idx U.nodes q = U.nodes.toList[q.toNat] := by
    unfold Rs.idx
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hq)]
    simp
  have := flat_set U.nodes.toList q.toNat hq i
  rw [← e] at this
  unfold pushKid Rs.setIdx
  simpa [Array.toList_setIfInBounds] using this

/-- **Entering a grid keeps the tree sound**: one grid more, every other grid keeps its envelope, every grid is still
a root or the child of one grid, once, and children still come after their parent. When grids are placed by their
envelope, that of every grid still lies in that of its parent. -/
theorem insert_tree (S : GridSet α) (n : Node α) (attach : Attach) (t : Tree S) (hn : n.children = #[])
    (size : S.nodes.size ≤ Rs.loopFuel) :
    let T := GridSet.insert S n attach
    Tree T ∧ T.null = S.null ∧ T.nodes.size = S.nodes.size + 1 ∧
      (∀ i : Int, 0 ≤ i → i < S.nodes.size → (Rs.idx T.nodes i).extent = (Rs.idx S.nodes i).extent) ∧
      (Rs.idx T.nodes (S.nodes.size : Int)).extent = n.extent ∧
      (Nested S → attach = Attach.Extent → Nested T) := by
  intro T
  obtain ⟨n', en, null, placed⟩ : Placed S n attach T := insert_placed S n attach t size
  have hn' : n'.children = #[] := by rw [en]; exact hn
  have ex' : n'.extent = n.extent := by rw [en]
  have range : (List.range (S.nodes.size + 1)).map Int.ofNat
      = (List.range S.nodes.size).map Int.ofNat ++ [(S.nodes.size : Int)] := by
    simp [List.range_succ]
  have old : ∀ i : Int, 0 ≤ i → i < S.nodes.size → Rs.idx (S.nodes.push n') i = Rs.idx S.nodes i :=
    fun i a b => idx_push_lt _ _ _ a b
  have new : Rs.idx (S.nodes.push n') (S.nodes.size : Int) = n' := idx_push_eq _ _
  rcases placed with ⟨nodes, roots⟩ | ⟨q, q0, q1, e, fit⟩
  · have sz : T.nodes.size = S.nodes.size + 1 := by rw [nodes]; simp
    have kidsT : ∀ i : Int, 0 ≤ i → i < T.nodes.size → ∀ c ∈ kids T i, i < S.nodes.size ∧ c ∈ kids S i := by
      intro i i0 i1 c hc
      unfold kids at hc ⊢
      rw [nodes] at hc
      by_cases h : i < S.nodes.size
      · exact ⟨h, by rwa [old i i0 h] at hc⟩
      · have : i = S.nodes.size := by omega
        rw [this, new, hn'] at hc
        simp at hc
    refine ⟨⟨fun i i0 i1 c hc => ?_, ?_⟩, null, sz, fun i i0 i1 => by rw [nodes, old i i0 i1], by rw [nodes, new, ex'],
      fun nest _ i i0 i1 c hc => ?_⟩
    · obtain ⟨a, b⟩ := kidsT i i0 i1 c hc
      have := t.ordered i i0 a c b
      omega
    · rw [sz, range, nodes, roots]
      simp only [Array.toList_push, List.append_assoc, List.flatMap_append, List.flatMap_cons, hn', List.flatMap_nil,
        List.append_nil, List.singleton_append]
      exact List.perm_middle.trans ((t.once.cons _).trans (List.perm_append_singleton _ _).symm)
    · obtain ⟨a, b⟩ := kidsT i i0 i1 c hc
      have r := t.ordered i i0 a c b
      have := nest i i0 a c b
      unfold around at this ⊢
      rwa [nodes, old i i0 a, old c (by omega) r.2]
  · have nodes : T.nodes = Rs.setIdx (S.nodes.push n') q
        { Rs.idx (S.nodes.push n') q with children := (Rs.idx (S.nodes.push n') q).children.push (S.nodes.size : Int) } := by
      rw [e]; rfl
    have sz : T.nodes.size = S.nodes.size + 1 := by rw [nodes]; simp [Rs.setIdx]
    have at_i : ∀ i : Int, 0 ≤ i → Rs.idx T.nodes i = if i = q then { Rs.idx S.nodes q with
        children := (Rs.idx S.nodes q).children.push (S.nodes.size : Int) } else Rs.idx (S.nodes.push n') i := by
      intro i i0
      rw [nodes, idx_set _ _ _ _ q0 i0 (by simp; omega), old q q0 q1]
    have ext : ∀ i : Int, 0 ≤ i → i < S.nodes.size → (Rs.idx T.nodes i).extent = (Rs.idx S.nodes i).extent := by
      intro i i0 i1
      rw [at_i i i0]
      split
      · rename_i h; rw [h]
      · rw [old i i0 i1]
    have extN : (Rs.idx T.nodes (S.nodes.size : Int)).extent = n.extent := by
      rw [at_i _ (by simp), if_neg (by omega), new, ex']
    have kidsT : ∀ i : Int, 0 ≤ i → i < T.nodes.size → ∀ c ∈ kids T i,
        i < S.nodes.size ∧ (c ∈ kids S i ∨ (c = S.nodes.size ∧ i = q)) := by
      intro i i0 i1 c hc
      unfold kids at hc ⊢
      rw [at_i i i0] at hc
      split at hc
      · rename_i h
        subst h
        rcases Array.mem_push.mp hc with hc | hc
        · exact ⟨q1, .inl hc⟩
        · exact ⟨q1, .inr ⟨hc, rfl⟩⟩
      · by_cases h : i < S.nodes.size
        · exact ⟨h, .inl (by rwa [old i i0 h] at hc)⟩
        · have : i = S.nodes.size := by omega
          rw [this, new, hn'] at hc
          simp at hc
    refine ⟨⟨fun i i0 i1 c hc => ?_, ?_⟩, null, sz, ext, extN, fun nest ha i i0 i1 c hc => ?_⟩
    · obtain ⟨a, b | b⟩ := kidsT i i0 i1 c hc
      · have := t.ordered i i0 a c b
        omega
      · omega
    · rw [sz, range]
      have r : T.roots = S.roots := by rw [e]; rfl
      have pk := pushKid_refs { S with nodes := S.nodes.push n' } q (S.nodes.size : Int) q0 (by simp; omega)
      rw [← e] at pk
      simp only [Array.toList_push, List.flatMap_append, List.flatMap_cons, hn', List.flatMap_nil, List.append_nil] at pk
      rw [r]
      exact (pk.append_left _).trans (List.perm_middle.trans ((t.once.cons _).trans (List.perm_append_singleton _ _).symm))
    · obtain ⟨a, b | ⟨b, b'⟩⟩ := kidsT i i0 i1 c hc
      · have r := t.ordered i i0 a c b
        have := nest i i0 a c b
        unfold around at this ⊢
        rwa [ext i i0 a, ext c (by omega) r.2]
      · unfold around
        rw [b, extN, ext i i0 a, b']
        exact fit ha

/-! ## The sets read from files -/

/-- A loop that may fail: an invariant that counts the elements seen, kept by every round that does not fail. -/
theorem except_loop {ε σ β : Type} (l : List β) (f : β → σ → Except ε (ForInStep σ)) (P : ℕ → σ → Prop)
    (step : ∀ k (h : k < l.length) s r, P k s → f l[k] s = .ok r → ∃ s', r = .yield s' ∧ P (k + 1) s') :
    ∀ init s, P 0 init → forIn l init f = .ok s → P l.length s := by
  induction l generalizing P with
  | nil =>
    intro init s h e
    cases e
    exact h
  | cons a l ih =>
    intro init s h e
    rw [List.forIn_cons] at e
    cases hf : f a init with
    | error b => rw [hf] at e; cases e
    | ok r =>
      rw [hf] at e
      obtain ⟨s', rfl, h'⟩ := step 0 (by simp) init r h hf
      exact ih (fun k => P (k + 1)) (fun k hk s r p q => step (k + 1) (by simpa using hk) s r p q) s' s h' e

/-- Entering a grid changes nothing in the others but their children, and in the new one but the grid it takes its
missing metadata from. -/
theorem insert_fields (S : GridSet α) (n : Node α) (attach : Attach) (t : Tree S) (size : S.nodes.size ≤ Rs.loopFuel) :
    (∀ i : Int, 0 ≤ i → i < S.nodes.size →
      ∃ ch, Rs.idx (GridSet.insert S n attach).nodes i = { Rs.idx S.nodes i with children := ch }) ∧
    ∃ ch inh, Rs.idx (GridSet.insert S n attach).nodes (S.nodes.size : Int)
      = { n with children := ch, inherit := inh } := by
  obtain ⟨n', en, _, placed⟩ : Placed S n attach (GridSet.insert S n attach) := insert_placed S n attach t size
  have old : ∀ i : Int, 0 ≤ i → i < S.nodes.size → Rs.idx (S.nodes.push n') i = Rs.idx S.nodes i :=
    fun i a b => idx_push_lt _ _ _ a b
  have new : Rs.idx (S.nodes.push n') (S.nodes.size : Int) = n' := idx_push_eq _ _
  rcases placed with ⟨nodes, _⟩ | ⟨q, q0, q1, e, _⟩
  · rw [nodes]
    exact ⟨fun i a b => ⟨_, by rw [old i a b]⟩, n.children, n'.inherit, by rw [new]; exact en⟩
  · have nodes : (GridSet.insert S n attach).nodes = Rs.setIdx (S.nodes.push n') q
        { Rs.idx (S.nodes.push n') q with children := (Rs.idx (S.nodes.push n') q).children.push (S.nodes.size : Int) } := by
      rw [e]; rfl
    rw [nodes]
    refine ⟨fun i a b => ?_, n.children, n'.inherit, ?_⟩
    · rw [idx_set _ _ _ _ q0 a (by simp; omega)]
      split
      · rename_i h; subst h; exact ⟨_, by rw [old i a b]⟩
      · exact ⟨_, by rw [old i a b]⟩
    · rw [idx_set _ _ _ _ q0 (by simp) (by simp; omega), if_neg (by omega), new]
      exact en

theorem except_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- What the loaders keep: a sound tree of at most `k` grids, each within its parent, each with property `Q`. -/
structure Kept (Q : Node α → Prop) (k : ℕ) (S : GridSet α) : Prop where
  tree : Tree S
  nested : Nested S
  live : S.null = false
  few : S.nodes.size ≤ k
  each : ∀ i : Int, 0 ≤ i → i < S.nodes.size → Q (Rs.idx S.nodes i)

theorem kept_fresh (Q : Node α → Prop) : Kept Q 0 (GridSet.fresh (α := α)) := by
  refine ⟨⟨fun i i0 i1 => ?_, by simp [GridSet.fresh]⟩, fun i i0 i1 => ?_, rfl, by simp [GridSet.fresh],
    fun i i0 i1 => ?_⟩ <;>
  · simp [GridSet.fresh] at i1
    omega

theorem Kept.more {Q : Node α → Prop} {k : ℕ} {S : GridSet α} (h : Kept Q k S) : Kept Q (k + 1) S :=
  ⟨h.tree, h.nested, h.live, by have := h.few; omega, h.each⟩

theorem Kept.insert {Q : Node α → Prop} {k : ℕ} {S : GridSet α} (h : Kept Q k S) (hk : k ≤ Rs.loopFuel) (n : Node α)
    (hn : n.children = #[]) (hQ : ∀ (m : Node α) ch inh, Q m → Q { m with children := ch, inherit := inh }) (hq : Q n) :
    Kept Q (k + 1) (GridSet.insert S n Attach.Extent) := by
  obtain ⟨a, b, c, _, _, d⟩ := insert_tree S n Attach.Extent h.tree hn (le_trans h.few hk)
  obtain ⟨f, ch, inh, g⟩ := insert_fields S n Attach.Extent h.tree (le_trans h.few hk)
  refine ⟨a, d h.nested rfl, by rw [b, h.live], by have := h.few; omega, fun i i0 i1 => ?_⟩
  by_cases hi : i < S.nodes.size
  · obtain ⟨ch, e⟩ := f i i0 hi
    rw [e]
    exact hQ _ ch _ (h.each i i0 hi)
  · rw [show i = S.nodes.size by omega, g]
    exact hQ _ ch inh hq

/-- **A set read from a TIFF of any number of generic grids is a sound tree**: every image kept is a root or the child
of one grid, once, inside the envelope of its parent. -/
theorem from_tiff_generic_kept (ifds : Array (geotiff.RawIfd α)) (size : ifds.size ≤ Rs.loopFuel) (S : GridSet α)
    (h : GridSet.from_tiff_generic ifds = .ok S) : Kept (fun _ => True) ifds.size S := by
  unfold GridSet.from_tiff_generic at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨T, hl, h⟩ := except_bind h
  have e : T = S := by
    split at h
    · cases h
    · cases h; rfl
  subst e
  have k := except_loop _ _ (Kept fun _ => True) ?_ _ T (kept_fresh _) hl
  · simpa using k
  · intro k hk s r P e
    generalize (Array.mapIdx _ ifds).toList[k] = x at e
    simp only [Array.length_toList, Array.size_mapIdx] at hk
    obtain ⟨b, _, e⟩ := except_bind e
    split at e
    · cases e; exact ⟨_, rfl, P.more⟩
    · cases e; exact ⟨_, rfl, P.insert (by omega) _ rfl (fun _ _ _ _ => trivial) trivial⟩

/-- The descriptions of the bands `from_tiff_vertical` reads heights from. -/
def isHeight (d : String) : Prop :=
  d = "geoid_undulation" ∨ d = "vertical_offset" ∨ d = "hydroid_height" ∨ d = "ellipsoidal_height_offset"

def heightB (d : String) : Bool :=
  match d with
  | "geoid_undulation" | "vertical_offset" | "hydroid_height" | "ellipsoidal_height_offset" => true
  | _ => false

theorem isHeight_of (d : String) (h : heightB d = true) : isHeight d := by
  unfold heightB at h
  unfold isHeight
  split at h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · cases h

/-- What the file says of band `b` of a grid. -/
def described (n : Node α) (b : Int) : String := lookup (α := α) n.meta' (i32_band (α := α) b) "DESCRIPTION"

/-- The band heights are read from exists, and is described as a height unless no band of the grid is described. -/
def HeightBand (n : Node α) : Prop :=
  ∃ b : Int, n.vertical = some b ∧ b < n.spp ∧
    ((0 ≤ b ∧ isHeight (described n b)) ∨ ∀ c : Int, 0 ≤ c → c < n.spp → described n c = "")

/-- **A set read from a TIFF of any number of vertical grids**: the tree is sound, and every grid of it reads its heights
from a band it has, described as a height unless the file describes no band of that grid. -/
theorem from_tiff_vertical_kept (ifds : Array (geotiff.RawIfd α)) (size : ifds.size ≤ Rs.loopFuel) (S : GridSet α)
    (h : GridSet.from_tiff_vertical ifds = .ok S) : Kept HeightBand ifds.size S := by
  unfold GridSet.from_tiff_vertical at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨T, hl, h⟩ := except_bind h
  have e : T.1 = S := by
    split at h
    · cases h
    · cases h; rfl
  subst e
  have k := except_loop _ _ (fun k s => Kept HeightBand k s.1) ?_ _ T (kept_fresh _) hl
  · simpa using k
  · intro k hk s r P e
    generalize (Array.mapIdx _ ifds).toList[k] = x at e
    simp only [Array.length_toList, Array.size_mapIdx] at hk
    obtain ⟨b, _, e⟩ := except_bind e
    split at e
    · cases e; exact ⟨_, rfl, P.more⟩
    · obtain ⟨u, hu, e⟩ := except_bind e
      have inner := except_loop _ _ (fun (j : ℕ) (v : Int × Bool × Bool) =>
        (v.2.2 = true → 0 ≤ v.1 ∧ v.1 < x.2.spp ∧
          isHeight (lookup (α := α) x.2.meta' (i32_band (α := α) v.1) "DESCRIPTION")) ∧
        (v.2.1 = false → ∀ c : Int, 0 ≤ c → c < j →
          lookup (α := α) x.2.meta' (i32_band (α := α) c) "DESCRIPTION" = "")) ?_ _ u
        ⟨fun h => by simp at h, fun _ c c0 c1 => absurd c1 (by simpa using c0)⟩ hu
      · split at e
        · split at e
          · cases e
          · cases e; exact ⟨_, rfl, P.more⟩
        · split at e
          · cases e
          · rename_i c1 c2
            cases e
            refine ⟨_, rfl, P.insert (by omega) _ rfl (fun m ch inh => id) ⟨_, rfl, by simpa [node_from_ifd] using c2, ?_⟩⟩
            obtain ⟨i1, i2⟩ := inner
            cases hs : u.2.2 with
            | true => exact .inl ⟨(i1 hs).1, (i1 hs).2.2⟩
            | false =>
              refine .inr fun c c0 c3 => i2 (by simpa [hs] using c1) c c0 ?_
              simp only [node_from_ifd] at c3
              simp [Rs.rangeI]
              omega
      · intro j hj v r Q e
        have hj' : (j : Int) < x.2.spp := by simp [Rs.rangeI] at hj; omega
        rw [show (Rs.rangeI 0 x.2.spp).toList[j] = (j : Int) by simp [Rs.rangeI]] at e
        change (if ¬(lookup (α := α) x.2.meta' (i32_band (α := α) j) "DESCRIPTION").isEmpty = true then
          (if heightB (lookup (α := α) x.2.meta' (i32_band (α := α) j) "DESCRIPTION") = true then _ else _) else
          (if heightB (lookup (α := α) x.2.meta' (i32_band (α := α) j) "DESCRIPTION") = true then _ else _)) = _ at e
        generalize hd : lookup (α := α) x.2.meta' (i32_band (α := α) j) "DESCRIPTION" = d at e
        obtain ⟨q1, q2⟩ := Q
        have next : ∀ c : Int, 0 ≤ c → c < ((j + 1 : ℕ) : Int) → c < j ∨ c = j := fun c _ h => by push_cast at h; omega
        split at e
        · rename_i some'
          split at e
          · rename_i c
            cases e
            exact ⟨_, rfl, fun _ => ⟨by simp, hj', by
              show isHeight (lookup (α := α) _ (i32_band (α := α) j) _)
              rw [hd]
              exact isHeight_of _ c⟩, fun h => by cases h⟩
          · cases e
            exact ⟨_, rfl, q1, fun h => by cases h⟩
        · rename_i empty
          have hempty : d = "" := by simpa using empty
          split at e
          · rename_i c
            subst hempty
            cases c
          · cases e
            refine ⟨_, rfl, q1, fun h c c0 c1 => ?_⟩
            rcases next c c0 c1 with c2 | c2
            · exact q2 h c c0 c2
            · rw [c2, hd, hempty]

/-! ## The grid of a point -/

theorem locate_eq (S : GridSet α) (x y : α) (m : Eps) (live : S.null = false) :
    GridSet.locate S x y m = (S.roots.toList.find? (holds S m x y)).map fun r => Hit.Grid (GridSet.deepest S r x y m) := by
  unfold GridSet.locate
  rw [← Array.forIn_toList]
  simp only [live, Bool.false_eq_true, if_false]
  cases m <;>
  induction S.roots.toList with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.find?_cons]
    cases h : holds S _ x y a with
    | true =>
      have h' := h
      unfold holds at h'
      simp only [h', if_true]
      rfl
    | false =>
      have h' := h
      unfold holds at h'
      simp only [h', Bool.false_eq_true, if_false]
      exact ih

theorem locate_type_eq (S : GridSet α) (kind : String) (x y : α) (live : S.null = false) :
    GridSet.locate_type S kind x y
      = (S.roots.toList.find? fun r => decide (S.kind_of r = kind) && holds S .Strict x y r).map
          fun r => Hit.Grid (GridSet.deepest S r x y .Strict) := by
  unfold GridSet.locate_type
  rw [← Array.forIn_toList]
  simp only [live, Bool.false_eq_true, if_false]
  induction S.roots.toList with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.find?_cons]
    by_cases k : S.kind_of a = kind
    · cases h : holds S .Strict x y a with
      | true =>
        have h' := h
        unfold holds at h'
        simp only [h', k, if_true, ne_eq, not_true_eq_false, if_false, decide_true, Bool.true_and]
        rfl
      | false =>
        have h' := h
        unfold holds at h'
        simp only [h', k, Bool.false_eq_true, ne_eq, not_true_eq_false, if_false, decide_true, Bool.true_and]
        exact ih
    · simp only [k, ne_eq, not_false_eq_true, if_true, decide_false, Bool.false_and]
      exact ih

/-- What a point is given in a sound set: a grid of the set that holds it, under a root that holds it, none of whose
children holds it; nothing only when no root holds it. -/
theorem locate_spec (S : GridSet α) (t : Tree S) (size : S.nodes.size ≤ Rs.loopFuel) (live : S.null = false)
    (x y : α) (m : Eps) :
    (∃ root ∈ S.roots, ∃ i, GridSet.locate S x y m = some (.Grid i) ∧ holds S m x y root = true ∧
        Found S m x y root i ∧ holds S m x y i = true) ∨
      (GridSet.locate S x y m = none ∧ ∀ root ∈ S.roots, holds S m x y root = false) := by
  rw [locate_eq S x y m live]
  cases h : S.roots.toList.find? (holds S m x y) with
  | none => exact .inr ⟨rfl, fun r hr => by simpa using List.find?_eq_none.mp h r (by simpa using hr)⟩
  | some root =>
    have hr : root ∈ S.roots := by simpa using List.mem_of_find?_eq_some h
    have hh : holds S m x y root = true := List.find?_some h
    obtain ⟨r0, r1⟩ := t.root_range root hr
    have f := deepest_spec S t.ordered size m x y root r0 r1
    exact .inl ⟨root, hr, _, rfl, hh, f, f.descent.holds_last hh⟩

/-- The same for a set of generic grids asked for one kind: the root is of that kind, no tolerance is given. -/
theorem locate_type_spec (S : GridSet α) (t : Tree S) (size : S.nodes.size ≤ Rs.loopFuel) (live : S.null = false)
    (kind : String) (x y : α) :
    (∃ root ∈ S.roots, ∃ i, GridSet.locate_type S kind x y = some (.Grid i) ∧ S.kind_of root = kind ∧
        holds S .Strict x y root = true ∧ Found S .Strict x y root i ∧ holds S .Strict x y i = true) ∨
      (GridSet.locate_type S kind x y = none ∧
        ∀ root ∈ S.roots, S.kind_of root = kind → holds S .Strict x y root = false) := by
  rw [locate_type_eq S kind x y live]
  cases h : S.roots.toList.find? (fun r => decide (S.kind_of r = kind) && holds S .Strict x y r) with
  | none =>
    refine .inr ⟨rfl, fun r hr k => ?_⟩
    have := List.find?_eq_none.mp h r (by simpa using hr)
    simpa [k] using this
  | some root =>
    have hr : root ∈ S.roots := by simpa using List.mem_of_find?_eq_some h
    have hh := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨r0, r1⟩ := t.root_range root hr
    have f := deepest_spec S t.ordered size .Strict x y root r0 r1
    exact .inl ⟨root, hr, _, rfl, hh.1, hh.2, f, f.descent.holds_last hh.2⟩

/-- `j` is under `i`, at any depth. -/
inductive Under (S : GridSet α) : Int → Int → Prop
  | child (i c : Int) : c ∈ kids S i → Under S i c
  | deeper (i c j : Int) : c ∈ kids S i → Under S c j → Under S i j

/-- A point is in an envelope, with no tolerance, up to one turn on a geographic one. -/
theorem point_in_iff (e : Extent ℝ) (x y : ℝ) : point_in e x y (0.0 : ℝ) = true ↔
    (e.south ≤ y ∧ y ≤ e.north) ∧ (e.full_world = true ∨
      (e.geographic = false ∧ e.west ≤ x ∧ x ≤ e.east) ∨
      (e.geographic = true ∧ ((x < e.west ∧ e.west ≤ x + 2 * Real.pi ∧ x + 2 * Real.pi ≤ e.east) ∨
        (e.west ≤ x ∧ e.east < x ∧ e.west ≤ x - 2 * Real.pi ∧ x - 2 * Real.pi ≤ e.east) ∨
        (e.west ≤ x ∧ x ≤ e.east)))) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have tau : (Rs.tau : ℝ) = 2 * Real.pi := by
    show (2.0 : ℝ) * Real.pi = _
    norm_num
  have ad : ∀ a b : ℝ, (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b) = a + b := fun _ _ => rfl
  have su : ∀ a b : ℝ, (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b) = a - b := fun _ _ => rfl
  have le' : ∀ a b : ℝ, (@LE.le ℝ Num.toLE a b) ↔ a ≤ b := fun _ _ => Iff.rfl
  have ge' : ∀ a b : ℝ, (@GE.ge ℝ Num.toLE a b) ↔ b ≤ a := fun _ _ => Iff.rfl
  have lt' : ∀ a b : ℝ, (@LT.lt ℝ Num.toLT a b) ↔ a < b := fun _ _ => Iff.rfl
  have gt' : ∀ a b : ℝ, (@GT.gt ℝ Num.toLT a b) ↔ b < a := fun _ _ => Iff.rfl
  unfold point_in
  simp only [z, tau, Id.run, pure, ad, su, le', ge', lt', gt', add_zero, sub_zero]
  by_cases h1 : e.south ≤ y ∧ y ≤ e.north
  · by_cases h2 : e.full_world = true
    · simp [h1, h2]
    · cases h3 : e.geographic with
      | false => simp [h1, h2]
      | true =>
        by_cases h4 : x < e.west
        · simp [h1, h2, h4, not_le.mpr h4]
        · by_cases h5 : e.east < x
          · simp [h1, h2, h4, h5, not_lt.mp h4, not_le.mpr h5]
          · simp [h1, h2, h4, h5, not_lt.mp h4, not_lt.mp h5]
  · simp [h1]

/-- A point strictly within an envelope is within every envelope around it, when that one is of the same kind and no
finer. -/
theorem point_in_mono (a b : Extent ℝ) (x y : ℝ) (h : Extent.contains a b = true) (geo : a.geographic = b.geographic)
    (res : b.res_x ≤ a.res_x) (hp : point_in b x y (0.0 : ℝ) = true) : point_in a x y (0.0 : ℝ) = true := by
  rw [point_in_iff] at hp ⊢
  have c : ((a.west ≤ b.west ∧ b.east ≤ a.east) ∧ a.south ≤ b.south) ∧ b.north ≤ a.north := by
    unfold Extent.contains at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  obtain ⟨⟨⟨w, e⟩, s⟩, n⟩ := c
  obtain ⟨⟨y0, y1⟩, hx⟩ := hp
  have pi := Real.pi_pos
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [geo]
  rcases hx with full | ⟨g, x0, x1⟩ | ⟨g, hx⟩
  · left
    unfold Extent.full_world at full ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, geo] at full ⊢
    refine ⟨full.1, ?_⟩
    have f := full.2
    change _ ≤ (b.east - b.west) + b.res_x at f
    change _ ≤ (a.east - a.west) + a.res_x
    linarith
  · exact .inr (.inl ⟨g, by linarith, by linarith⟩)
  · refine .inr (.inr ⟨g, ?_⟩)
    rcases hx with ⟨x0, x1, x2⟩ | ⟨x0, x1, x2, x3⟩ | ⟨x0, x1⟩
    · by_cases k : x < a.west
      · exact .inl ⟨k, by linarith, by linarith⟩
      · exact .inr (.inr ⟨not_lt.mp k, by linarith⟩)
    · by_cases k : a.east < x
      · exact .inr (.inl ⟨by linarith, k, by linarith, by linarith⟩)
      · exact .inr (.inr ⟨by linarith, not_lt.mp k⟩)
    · exact .inr (.inr ⟨by linarith, by linarith⟩)

/-- **No finer grid is left out**: with no tolerance (heights, generic grids), in a set where each grid lies in the
envelope of its parent and is of the same kind and no coarser, no grid at any depth under the one found holds the
point. -/
theorem none_finer (S : GridSet ℝ) (t : Tree S) (nest : Nested S)
    (fine : ∀ i : Int, 0 ≤ i → i < S.nodes.size → ∀ c ∈ kids S i,
      (Rs.idx S.nodes i).extent.geographic = (Rs.idx S.nodes c).extent.geographic ∧
      (Rs.idx S.nodes c).extent.res_x ≤ (Rs.idx S.nodes i).extent.res_x)
    (x y : ℝ) (r i : Int) (h0 : 0 ≤ i) (f : Found S .Strict x y r i) (j : Int) (u : Under S i j) :
    holds S .Strict x y j = false := by
  have up : ∀ i j, Under S i j → 0 ≤ i → i < S.nodes.size → holds S .Strict x y j = true →
      ∃ c ∈ kids S i, holds S .Strict x y c = true := by
    intro i j u
    induction u with
    | child i c hc => exact fun _ _ h => ⟨c, hc, h⟩
    | deeper i c j hc _ ih =>
      intro i0 i1 h
      obtain ⟨o0, o1⟩ := t.ordered i i0 i1 c hc
      obtain ⟨d, hd, hh⟩ := ih (by omega) o1 h
      obtain ⟨g, res⟩ := fine c (by omega) o1 d hd
      exact ⟨c, hc, point_in_mono _ _ x y (nest c (by omega) o1 d hd) g res hh⟩
  by_contra c
  obtain ⟨d, hd, hh⟩ := up i j u h0 f.inside (by simpa using c)
  rw [f.finest d hd] at hh
  cases hh

end ProjModel.Gen.projections.gridshift.GrTree
