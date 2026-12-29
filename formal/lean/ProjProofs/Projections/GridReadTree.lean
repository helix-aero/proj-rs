import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s05

/-! # NTv2: the tree of sub-grids built from a file -/

namespace ProjModel.Gen.projections.gridshift.ReadJ4

open ProjModel.LotC ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.ntv2

/-- The node `from_ntv2` makes of one sub-grid. -/
noncomputable def ntvNode (g : NtvGrid ℝ) : Node ℝ :=
  { width := g.width, height := g.height, extent := g.extent, bottom_up := true, spp := 2,
    samples := tiles.Samples.Flat g.samples, scale := #[], offset := #[], nodata := none, meta' := #[],
    grid_name := g.grid_name, parent_name := g.parent_name, children := #[], inherit := none,
    horizontal := some { lat := 0, lon := 1, to_radian := 1.0, positive_east := true }, vertical := none }

/-- A node with the given children. -/
def withChildren (n : Node ℝ) (ch : Array Int) : Node ℝ := { n with children := ch }

private theorem isEmpty_iff' (s : String) : s.isEmpty = true ↔ s = "" := by
  simp

/-- What inserting a named sub-grid does: it becomes a child of an earlier grid whose name is its parent name, or a
root when no earlier grid has that name. -/
private theorem insert_named (S : GridSet ℝ) (n : Node ℝ) (hn : n.grid_name ≠ "") (hm : n.meta' = #[])
    (hi0 : n.inherit = none)
    (hS : ∀ i : Int, (Rs.idx S.nodes i).meta' = #[]) :
    let T := GridSet.insert S n Attach.ParentName
    T.null = S.null ∧
    ((∃ (p : ℕ) (h : p < S.nodes.size), S.nodes[p].grid_name = n.parent_name ∧ n.parent_name ≠ "" ∧
        T.roots = S.roots ∧
        T.nodes = (S.nodes.push n).set p
          (withChildren S.nodes[p] (S.nodes[p].children.push (S.nodes.size : Int)))
          (by simp; omega)) ∨
      (T.nodes = S.nodes.push n ∧ T.roots = S.roots.push (S.nodes.size : Int) ∧
        (n.parent_name ≠ "" → ∀ i (h : i < S.nodes.size), S.nodes[i].grid_name ≠ n.parent_name))) := by
  intro T
  have hmeta : Node.own_meta n (-1) "TYPE" = "" := by
    simp [Node.own_meta, hm, Rs.mapGet]
  have inh : ({ n with inherit := none } : Node ℝ) = n := by
    cases n; simp_all
  have nofilter : Option.filter (fun root => !(S.local_type root).isEmpty) S.first_root = none := by
    rw [Option.filter_eq_none_iff]
    intro root _
    have : S.local_type root = "" := by
      unfold GridSet.local_type Node.own_meta
      rw [hS root]
      simp [Rs.mapGet]
    simp [this]
  have note : ∀ (U : GridSet ℝ) (i : Int), (GridSet.note_root U i).nodes = U.nodes ∧
      (GridSet.note_root U i).roots = U.roots ∧ (GridSet.note_root U i).null = U.null := by
    intro U i
    unfold GridSet.note_root
    by_cases c : U.first_root.isNone = true <;> simp [c, Id.run, pure, bind]
  have ne : ¬ n.grid_name.isEmpty = true := by rw [isEmpty_iff']; exact hn
  by_cases hp : n.parent_name = ""
  · have pe : n.parent_name.isEmpty = true := (isEmpty_iff' _).mpr hp
    have e : T = GridSet.note_root
        { S with nodes := S.nodes.push n, roots := S.roots.push (S.nodes.size : Int) }
        (S.nodes.size : Int) := by
      show GridSet.insert S n Attach.ParentName = _
      unfold GridSet.insert
      simp [hmeta, inh, nofilter, pe, ne, Id.run, pure, bind]
    obtain ⟨a, b, c⟩ := note
      { S with nodes := S.nodes.push n, roots := S.roots.push (S.nodes.size : Int) } (S.nodes.size : Int)
    rw [← e] at a b c
    exact ⟨c, .inr ⟨a, b, fun h => absurd hp h⟩⟩
  have pe : ¬ n.parent_name.isEmpty = true := by rw [isEmpty_iff']; exact hp
  cases hf : GridSet.find_name { S with nodes := S.nodes.push n } n.parent_name (S.nodes.size : Int) with
  | none =>
    have e : T = GridSet.note_root
        { S with nodes := S.nodes.push n, roots := S.roots.push (S.nodes.size : Int) }
        (S.nodes.size : Int) := by
      show GridSet.insert S n Attach.ParentName = _
      unfold GridSet.insert
      simp [hmeta, inh, nofilter, pe, hf, Id.run, pure, bind]
    obtain ⟨a, b, c⟩ := note
      { S with nodes := S.nodes.push n, roots := S.roots.push (S.nodes.size : Int) } (S.nodes.size : Int)
    rw [← e] at a b c
    refine ⟨c, .inr ⟨a, b, fun _ i hi name => ?_⟩⟩
    unfold GridSet.find_name at hf
    rw [Array.findSome?_eq_none_iff] at hf
    have mem : ((i : Int), S.nodes[i]) ∈ (S.nodes.push n).mapIdx fun k x => ((k : Int), x) := by
      rw [Array.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp [Array.getElem_push, hi]⟩
    have := hf _ mem
    have ne' : (i : Int) ≠ (S.nodes.size : Int) := by omega
    simp [name, ne'] at this
  | some pid =>
    have found : ∃ (p : ℕ) (h : p < S.nodes.size), pid = (p : Int) ∧ S.nodes[p].grid_name = n.parent_name := by
      unfold GridSet.find_name at hf
      obtain ⟨x, hx, hv⟩ := Array.exists_of_findSome?_eq_some hf
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
      simp only [Array.getElem_mapIdx] at hv
      split at hv
      · rename_i c
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        injection hv with hv
        have hi' : i < S.nodes.size := by
          simp only [Array.size_mapIdx, Array.size_push] at hi
          have : i ≠ S.nodes.size := fun h => c.1 (by exact_mod_cast h)
          omega
        refine ⟨i, hi', hv.symm, ?_⟩
        simpa [Array.getElem_push, hi'] using c.2
      · cases hv
    obtain ⟨p, hpl, rfl, hname⟩ := found
    have at_p : Rs.idx (S.nodes.push n) (p : Int) = S.nodes[p] := by
      rw [idx_eq _ _ (by simp; omega)]
      simp [Array.getElem_push, hpl]
    have e : T = { S with nodes := ((S.nodes.push n).set p
        (withChildren S.nodes[p] (S.nodes[p].children.push (S.nodes.size : Int))) (by simp; omega)) } := by
      show GridSet.insert S n Attach.ParentName = _
      unfold GridSet.insert
      simp [hmeta, inh, nofilter, pe, hf, at_p, Id.run, pure, bind, Rs.setIdx, Array.setIfInBounds,
        show p < S.nodes.size + 1 by omega]
      rfl
    rw [e]
    exact ⟨rfl, .inl ⟨p, hpl, hname, hp, rfl, rfl⟩⟩

/-- All the places a grid is referred to: as a root or as a child. -/
private def refs (S : GridSet ℝ) : List Int := S.roots.toList ++ S.nodes.toList.flatMap (·.children.toList)

private theorem flat_set (l : List (Node ℝ)) (p : ℕ) (h : p < l.length) (c : Int) :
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

/-- What holds after the sub-grids `gs` are inserted. -/
private structure Tree (gs : List (NtvGrid ℝ)) (S : GridSet ℝ) : Prop where
  size : S.nodes.size = gs.length
  live : S.null = false
  perm : (refs S).Perm ((List.range gs.length).map Int.ofNat)
  node : ∀ i (h : i < S.nodes.size) (h' : i < gs.length), ∃ ch : Array Int, S.nodes[i] = withChildren (ntvNode (gs[i]'h')) ch
  child : ∀ p (h : p < S.nodes.size), ∀ c ∈ S.nodes[p].children, ∃ (k : ℕ) (hk : k < gs.length) (hp : p < gs.length),
    c = (k : Int) ∧ p < k ∧ gs[p].grid_name = gs[k].parent_name
  root : ∀ r ∈ S.roots, ∃ (k : ℕ) (hk : k < gs.length), r = (k : Int) ∧
    (gs[k].parent_name ≠ "" → ∀ i (hi : i < k), (gs[i]'(by omega)).grid_name ≠ gs[k].parent_name)

private theorem tree_step (gs : List (NtvGrid ℝ)) (g : NtvGrid ℝ) (S : GridSet ℝ) (hn : g.grid_name ≠ "")
    (t : Tree gs S) : Tree (gs ++ [g]) (GridSet.insert S (ntvNode g) Attach.ParentName) := by
  have metas : ∀ i : Int, (Rs.idx S.nodes i).meta' = #[] := by
    intro i
    by_cases c : i.toNat < S.nodes.size
    · rw [idx_eq _ _ c]
      obtain ⟨ch, e⟩ := t.node i.toNat c (by rw [← t.size]; exact c)
      rw [e]; rfl
    · unfold Rs.idx
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      rfl
  obtain ⟨hnull, hcase⟩ := insert_named S (ntvNode g) hn rfl rfl metas
  have hrange : (List.range (gs ++ [g]).length).map Int.ofNat
      = (List.range gs.length).map Int.ofNat ++ [(S.nodes.size : Int)] := by
    simp [List.range_succ, t.size]
  have old : ∀ i (h : i < gs.length), (gs ++ [g])[i]'(by simp; omega) = gs[i] := fun i h =>
    List.getElem_append_left h
  have new : ∀ (h : S.nodes.size < (gs ++ [g]).length), (gs ++ [g])[S.nodes.size] = g := by
    intro h
    simp [t.size]
  have sz := t.size
  have oldnode : ∀ i (h : i < S.nodes.size), ∃ ch : Array Int, S.nodes[i] = withChildren (ntvNode ((gs ++ [g])[i]'(by simp; omega))) ch := by
    intro i h
    obtain ⟨ch, e⟩ := t.node i h (by omega)
    exact ⟨ch, by rw [old i (by omega)]; exact e⟩
  have oldchild : ∀ p (h : p < S.nodes.size), ∀ c ∈ S.nodes[p].children,
      ∃ (k : ℕ) (hk : k < (gs ++ [g]).length) (hp : p < (gs ++ [g]).length),
        c = (k : Int) ∧ p < k ∧ (gs ++ [g])[p].grid_name = (gs ++ [g])[k].parent_name := by
    intro p h c hc
    obtain ⟨k, hk, hp, e1, e2, e3⟩ := t.child p h c hc
    exact ⟨k, by simp; omega, by simp; omega, e1, e2, by rw [old p hp, old k hk]; exact e3⟩
  have oldroot : ∀ r ∈ S.roots, ∃ (k : ℕ) (hk : k < (gs ++ [g]).length), r = (k : Int) ∧
      ((gs ++ [g])[k].parent_name ≠ "" → ∀ i (hi : i < k),
        ((gs ++ [g])[i]'(by omega)).grid_name ≠ (gs ++ [g])[k].parent_name) := by
    intro r hr
    obtain ⟨k, hk, e, h⟩ := t.root r hr
    refine ⟨k, by simp; omega, e, fun hp i hi => ?_⟩
    rw [old k hk] at hp ⊢
    rw [old i (by omega)]
    exact h hp i hi
  rcases hcase with ⟨p, hp, hname, hpne, hroots, hnodes⟩ | ⟨hnodes, hroots, hnone⟩
  · have size : (GridSet.insert S (ntvNode g) Attach.ParentName).nodes.size = (gs ++ [g]).length := by
      rw [hnodes]; simp [sz]
    refine ⟨size, by rw [hnull, t.live], ?_, ?_, ?_, ?_⟩
    · have e : refs (GridSet.insert S (ntvNode g) Attach.ParentName)
          = S.roots.toList ++ (((S.nodes.toList.set p
              (withChildren S.nodes[p] (S.nodes[p].children.push (S.nodes.size : Int))))).flatMap
                (·.children.toList)) := by
        unfold ReadJ4.refs
        rw [hroots, hnodes]
        rw [Array.toList_set, Array.toList_push, List.set_append_left _ _ (by simpa using hp), List.flatMap_append]
        simp [ntvNode]
      have fs := flat_set S.nodes.toList p (by simpa using hp) (S.nodes.size : Int)
      simp only [Array.getElem_toList] at fs
      rw [e, hrange]
      refine (fs.append_left _).trans (List.perm_middle.trans ?_)
      exact (t.perm.cons _).trans (List.perm_append_singleton _ _).symm
    · intro i h h'
      simp only [hnodes, Array.getElem_set, Array.getElem_push]
      split
      · rename_i e
        subst e
        obtain ⟨ch, e⟩ := oldnode p hp
        exact ⟨_, by rw [e]; rfl⟩
      · split
        · rename_i c; exact oldnode i c
        · have : i = S.nodes.size := by simp at h'; omega
          subst this
          exact ⟨#[], by rw [new]; rfl⟩
    · intro q h c hc
      simp only [hnodes, Array.getElem_set, Array.getElem_push] at hc
      split at hc
      · rename_i e
        subst e
        rcases Array.mem_push.mp hc with hc | hc
        · exact oldchild p hp c hc
        · refine ⟨S.nodes.size, by simp [sz], by simp; omega, hc, hp, ?_⟩
          rw [new, old p (by omega)]
          obtain ⟨ch, e⟩ := t.node p hp (by omega)
          rw [e] at hname
          exact hname
      · split at hc
        · rename_i c'; exact oldchild q c' c hc
        · simp [ntvNode] at hc
    · intro r hr
      rw [hroots] at hr
      exact oldroot r hr
  · have size : (GridSet.insert S (ntvNode g) Attach.ParentName).nodes.size = (gs ++ [g]).length := by
      rw [hnodes]; simp [sz]
    refine ⟨size, by rw [hnull, t.live], ?_, ?_, ?_, ?_⟩
    · have e : refs (GridSet.insert S (ntvNode g) Attach.ParentName)
          = S.roots.toList ++ (S.nodes.size : Int) :: S.nodes.toList.flatMap (·.children.toList) := by
        unfold ReadJ4.refs
        rw [hroots, hnodes]
        simp [ntvNode]
      rw [e, hrange]
      exact List.perm_middle.trans ((t.perm.cons _).trans (List.perm_append_singleton _ _).symm)
    · intro i h h'
      simp only [hnodes, Array.getElem_push]
      split
      · rename_i c; exact oldnode i c
      · have : i = S.nodes.size := by simp at h'; omega
        subst this
        exact ⟨#[], by rw [new]; rfl⟩
    · intro q h c hc
      simp only [hnodes, Array.getElem_push] at hc
      split at hc
      · rename_i c'; exact oldchild q c' c hc
      · simp [ntvNode] at hc
    · intro r hr
      rw [hroots] at hr
      rcases Array.mem_push.mp hr with hr | hr
      · exact oldroot r hr
      · refine ⟨S.nodes.size, by simp [sz], hr, fun hp i hi => ?_⟩
        rw [new] at hp ⊢
        rw [old i (by omega)]
        obtain ⟨ch, e⟩ := t.node i hi (by omega)
        have := hnone hp i hi
        rw [e] at this
        exact this

/-- **The set made of the sub-grids of an NTv2 file** (all named): node `i` is sub-grid `i` with its samples, in
arc-seconds converted, longitude first east positive; every grid is referred to exactly once, as a root or as a child;
a child's parent is an earlier grid bearing its parent name; a root has no earlier grid of that name. -/
theorem from_ntv2_tree (grids : Array (NtvGrid ℝ)) (hn : ∀ g ∈ grids, g.grid_name ≠ "") :
    let S := GridSet.from_ntv2 grids
    S.null = false ∧ S.nodes.size = grids.size ∧
    (S.roots.toList ++ S.nodes.toList.flatMap (·.children.toList)).Perm ((List.range grids.size).map Int.ofNat) ∧
    (∀ i (h : i < S.nodes.size) (h' : i < grids.size),
      ∃ ch : Array Int, S.nodes[i] = withChildren (ntvNode (grids[i]'h')) ch) ∧
    (∀ p (h : p < S.nodes.size), ∀ c ∈ S.nodes[p].children, ∃ (k : ℕ) (hk : k < grids.size) (hp : p < grids.size),
      c = (k : Int) ∧ p < k ∧ grids[p].grid_name = grids[k].parent_name) ∧
    (∀ r ∈ S.roots, ∃ (k : ℕ) (hk : k < grids.size), r = (k : Int) ∧
      (grids[k].parent_name ≠ "" → ∀ i (hi : i < k), (grids[i]'(by omega)).grid_name ≠ grids[k].parent_name)) := by
  intro S
  have e : S = grids.toList.foldl (fun s g => GridSet.insert s (ntvNode g) Attach.ParentName) GridSet.fresh := by
    show GridSet.from_ntv2 grids = _
    unfold GridSet.from_ntv2
    simp only [Array.forIn_pure_yield_eq_foldl, Array.foldl_toList]
    rfl
  have build : ∀ l : List (NtvGrid ℝ), (∀ g ∈ l, g.grid_name ≠ "") →
      Tree l (l.foldl (fun s g => GridSet.insert s (ntvNode g) Attach.ParentName) GridSet.fresh) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨rfl, rfl, by simp [ReadJ4.refs, GridSet.fresh], fun i h => by simp [GridSet.fresh] at h,
        fun p h => by simp [GridSet.fresh] at h, fun r h => by simp [GridSet.fresh] at h⟩
    | append_singleton l g ih =>
      intro h
      rw [List.foldl_append]
      exact tree_step l g _ (h g (by simp)) (ih fun x hx => h x (by simp [hx]))
  have t := build grids.toList (fun g hg => hn g (by simpa using hg))
  rw [← e] at t
  refine ⟨t.live, by simpa using t.size, by simpa [ReadJ4.refs] using t.perm, ?_, ?_, ?_⟩
  · intro i h h'
    exact t.node i h (by simpa using h')
  · intro p h c hc
    simpa using t.child p h c hc
  · intro r hr
    simpa using t.root r hr

end ProjModel.Gen.projections.gridshift.ReadJ4
