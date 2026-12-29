import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.s06

/-! # A generic grid shift: which grid is read, and no-data never enters a mean -/

namespace ProjModel.Gen.projections.gridshift.GrApply

open ProjModel ProjModel.Gen.projections.gridshift

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section any
variable {α : Type} [Num α]

/-- **A sample that is no-data is refused**: what is read is the value of the node, and it is neither the no-data value
of the grid nor not a number. -/
theorem sample_raw_spec (n : Node α) (b x y : Int) (v : α) :
    sample_raw n b x y = some v ↔ n.value b x y = some v ∧ n.nodata_value v = false := by
  unfold sample_raw
  cases h : n.value b x y with
  | none => simp
  | some w =>
    by_cases c : n.nodata_value w = true
    · simp [c]; rintro rfl; exact c
    · simp [c]; rintro rfl; simpa using c

theorem id_loop {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P : Nat → σ → Prop) (R Q : σ → Prop)
    (last : ∀ s, P l.length s → R s)
    (step : ∀ k (hk : k < l.length) s, P k s →
      (∃ s', f l[k] s = .yield s' ∧ P (k + 1) s') ∨ ∃ s', f l[k] s = .done s' ∧ Q s')
    (init : σ) (h0 : P 0 init) : R (Id.run (forIn l init f)) ∨ Q (Id.run (forIn l init f)) := by
  induction l generalizing init P with
  | nil => exact Or.inl (last _ h0)
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases step 0 (by simp) init h0 with ⟨s', e, h⟩ | ⟨s', e, h⟩
    · change f a init = _ at e
      rw [e]
      exact ih (fun k s => P (k + 1) s) last (fun k hk s p => step (k + 1) (by simpa using hk) s p) s' h
    · change f a init = _ at e
      rw [e]
      exact Or.inr h

theorem settle {β : Type} (C : Option β → Prop) (L : Id (Option (Option β) × Unit))
    (F : Option (Option β) × Unit → Id (Option β)) (F1 : ∀ r u, F (some r, u) = r) (F2 : ∀ u, F (none, u) = none)
    (h : ((Id.run L).1 = none ∧ C none) ∨ ∃ r, (Id.run L).1 = some r ∧ C r) : C (Id.run (L >>= F)) := by
  change (Prod.fst L = none ∧ _) ∨ ∃ r, Prod.fst L = some r ∧ _ at h
  obtain ⟨a, u⟩ := L
  rcases h with ⟨h, c⟩ | ⟨r, h, c⟩
  · change a = none at h
    subst h
    change C (F (none, u))
    rw [F2]; exact c
  · change a = some r at h
    subst h
    change C (F (some r, u))
    rw [F1]; exact c

/-- The answer of `find_typed`: a grid of the first set in which one of the kind asked for holds the point, the null grid
included; nothing when no set has one. -/
def FirstOf (sets : Array (GridSet α)) (kind : String) (x y : α) : Option (Located α) → Prop
  | none => ∀ k (hk : k < sets.size), GridSet.locate_type sets[k] kind x y = none
  | some l => ∃ (k : Nat) (hk : k < sets.size), (∀ j (hj : j < k), GridSet.locate_type sets[j] kind x y = none) ∧
      ((l = Located.Null ∧ GridSet.locate_type sets[k] kind x y = some Hit.Null) ∨
        ∃ i, l = Located.At sets[k] i ∧ GridSet.locate_type sets[k] kind x y = some (Hit.Grid i))

/-- **The grid used is the first that holds the point.** -/
theorem find_typed_spec (sets : Array (GridSet α)) (kind : String) (x y : α) :
    FirstOf sets kind x y (find_typed sets kind x y) := by
  unfold find_typed
  simp only [← Array.forIn_toList]
  refine settle (FirstOf sets kind x y) _ _ (fun _ _ => rfl) (fun _ => rfl) ?_
  refine id_loop sets.toList _
    (fun k s => s.1 = none ∧ ∀ j (hj : j < k) (hs : j < sets.size), GridSet.locate_type sets[j] kind x y = none)
    (fun s => s.1 = none ∧ FirstOf sets kind x y none)
    (fun s => ∃ r, s.1 = some r ∧ FirstOf sets kind x y r) ?_ ?_ (none, ()) ⟨rfl, fun j hj => by omega⟩
  · rintro s ⟨a, b⟩
    exact ⟨a, fun k hk => b k (by simpa using hk) hk⟩
  · rintro k hk s ⟨a, b⟩
    have hk' : k < sets.size := by simpa using hk
    rw [Array.getElem_toList]
    cases h : GridSet.locate_type sets[k] kind x y with
    | none =>
      refine Or.inl ⟨_, rfl, rfl, fun j hj hs => ?_⟩
      by_cases q : j = k
      · subst q; exact h
      · exact b j (by omega) hs
    | some hit =>
      refine Or.inr ⟨_, rfl, _, rfl, k, hk', fun j hj => b j hj (by omega), ?_⟩
      cases hit with
      | Null => exact Or.inl ⟨rfl, h⟩
      | Grid i => exact Or.inr ⟨i, rfl, h⟩

theorem except_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem okOr_ok {ε β : Type} {o : Option β} {e : ε} {b : β} (h : Rs.okOr o e = .ok b) : o = some b := by
  cases o with
  | none => cases h
  | some a => cases h; rfl

/-- The step made by one grid. -/
def Shifted (g : Generic α) (sets : Array (GridSet α)) (way : Way) (kind : String) (pass : Pass)
    (a b : engine.Coord α) : Prop :=
  ∃ l, find_typed sets kind a.x a.y = some l ∧ g.one sets kind pass a way l = .ok b

theorem tail_ok (g : Generic α) (sets : Array (GridSet α)) (way : Way) (kind : String) (pass : Pass) (f : Bool)
    (c out : engine.Coord α) (l : Located α) (hl : find_typed sets kind c.x c.y = some l)
    (h : (do
      let t ← g.one sets kind pass c way l
      if (¬ (f = true)) ∧ (¬ (g.model.aux.isEmpty = true)) then do
        let a ← Rs.okOr (find_typed sets g.model.aux t.x t.y) engine.TransformError.OutsideGrid
        g.one sets g.model.aux Pass.Vertical t way a >>= fun r => pure r
      else pure t) = Except.ok out) :
    ∃ mid, Shifted g sets way kind pass c mid ∧ (((f = true ∨ g.model.aux.isEmpty = true) ∧ out = mid) ∨
      (f = false ∧ g.model.aux.isEmpty = false ∧ Shifted g sets way g.model.aux Pass.Vertical mid out)) := by
  obtain ⟨mid, h1, h⟩ := except_bind h
  refine ⟨mid, ⟨l, hl, h1⟩, ?_⟩
  split at h
  · rename_i q
    obtain ⟨a, h2, h⟩ := except_bind h
    obtain ⟨r, h3, h⟩ := except_bind h
    cases h
    exact Or.inr ⟨by simpa using q.1, by simpa using q.2, a, okOr_ok h2, h3⟩
  · rename_i q
    cases h
    refine Or.inl ⟨?_, rfl⟩
    by_contra c
    exact q ⟨fun h => c (Or.inl h), fun h => c (Or.inr h)⟩

/-- **No shift without a grid**: when `apply` answers, there were grids, and the answer is the step of a grid of the main
kind found at the point (or, for a model with both kinds, of a horizontal grid when no grid of the main kind holds it),
followed, unless that grid already gave the height or the model has no second kind, by the step of a grid of the second
kind found at the shifted point. In any other case the point is refused. -/
theorem apply_spec (g : Generic α) (sets : Array (GridSet α)) (coord out : engine.Coord α) (way : Way)
    (h : g.apply sets coord way = .ok out) :
    sets.isEmpty = false ∧ g.model.main.isEmpty = false ∧ ∃ c mid : engine.Coord α, ∃ kind, ∃ found3d : Bool,
      (if g.model.space = Domain.Projected then c = coord else enter engine.Prepare.Run way coord = .ok c) ∧
      ((kind = g.model.main ∧ found3d = g.model.mix.geog3d) ∨
        (kind = "HORIZONTAL_OFFSET" ∧ found3d = false ∧ g.model.mix.geog3d = true ∧ g.model.mix.horizontal = true ∧
          find_typed sets g.model.main c.x c.y = none)) ∧
      Shifted g sets way kind (if (g.model.mix.geog3d || g.model.mix.horizontal) = true then Pass.Full else Pass.Vertical)
        c mid ∧
      (((found3d = true ∨ g.model.aux.isEmpty = true) ∧ out = mid) ∨
        (found3d = false ∧ g.model.aux.isEmpty = false ∧ Shifted g sets way g.model.aux Pass.Vertical mid out)) := by
  unfold Generic.apply at h
  dsimp only at h
  have pass : (if (!(g.model.mix.geog3d || g.model.mix.horizontal)) = true then Pass.Vertical else Pass.Full) =
      if (g.model.mix.geog3d || g.model.mix.horizontal) = true then Pass.Full else Pass.Vertical := by
    cases (g.model.mix.geog3d || g.model.mix.horizontal) <;> rfl
  split at h
  on_goal 1 =>
    rename_i sp
    split at h
    · cases h
    obtain ⟨c, hcc⟩ : ∃ c, c = coord := ⟨_, rfl⟩
    rw [← hcc] at h
    have hc : (if g.model.space = Domain.Projected then c = coord
        else enter engine.Prepare.Run way coord = .ok c) := by rw [if_pos sp]; exact hcc
  on_goal 2 =>
    rename_i sp
    obtain ⟨c, h0, h⟩ := except_bind h
    have hc : (if g.model.space = Domain.Projected then c = coord
        else enter engine.Prepare.Run way coord = .ok c) := by rw [if_neg sp]; exact h0
  all_goals
    split at h
    · cases h
    rename_i ne
    rw [pass] at h
    refine ⟨by simpa using fun q => ne (Or.inl q), by simpa using fun q => ne (Or.inr q), c, ?_⟩
    cases hf : find_typed sets g.model.main c.x c.y with
    | some hit =>
      simp only [hf] at h
      cases h3 : g.model.mix.geog3d with
      | true =>
        rw [if_pos h3] at h
        obtain ⟨mid, a, b⟩ := tail_ok g sets way _ _ true c out hit hf h
        rw [h3] at a
        exact ⟨mid, _, true, hc, Or.inl ⟨rfl, rfl⟩, a, b⟩
      | false =>
        rw [if_neg (by simp [h3])] at h
        obtain ⟨mid, a, b⟩ := tail_ok g sets way _ _ false c out hit hf h
        rw [h3] at a
        exact ⟨mid, _, false, hc, Or.inl ⟨rfl, rfl⟩, a, b⟩
    | none =>
      simp only [hf] at h
      split at h
      · rename_i q
        obtain ⟨l, h1, h⟩ := except_bind h
        obtain ⟨mid, a, b⟩ := tail_ok g sets way _ _ false c out l (okOr_ok h1) h
        exact ⟨mid, _, false, hc, Or.inr ⟨rfl, rfl, q.1, q.2, rfl⟩, a, b⟩
      · cases h

end any

section reals

local notation "R4" => remaining_corners (α := ℝ)

/-- The four corners of a cell and their weights. -/
noncomputable def corner (ix iy : Int) (fx fy : ℝ) (k : Fin 4) : Int × Int × ℝ :=
  match k with
  | 0 => (ix, iy, (1 - fx) * (1 - fy))
  | 1 => (ix + 1, iy, fx * (1 - fy))
  | 2 => (ix, iy + 1, (1 - fx) * fy)
  | 3 => (ix + 1, iy + 1, fx * fy)

/-- The value and the weight a corner brings: nothing when its sample is refused. -/
noncomputable def part (n : Node ℝ) (b : Int) (c : Int × Int × ℝ) : ℝ × ℝ :=
  match sample_raw n b c.1 c.2.1 with
  | some v => (v * c.2.2, c.2.2)
  | none => (0, 0)

theorem remaining_corners_eq (n : Node ℝ) (b ix iy : Int) (fx fy : ℝ) :
    R4 n b (ix, iy) (fx, fy) =
      let p := fun k => part n b (corner ix iy fx fy k)
      let total := (p 0).2 + (p 1).2 + (p 2).2 + (p 3).2
      if 0 < total then some (((p 0).1 + (p 1).1 + (p 2).1 + (p 3).1) / total) else none := by
  unfold remaining_corners
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
  have z : ((0.0 : ℝ)) = 0 := by norm_num
  have o : ((1.0 : ℝ)) = 1 := by norm_num
  have zn : (@OfScientific.ofScientific ℝ Num.toOfScientific 0 true 1 : ℝ) = 0 := by
    rw [num_ofScientific]; norm_num
  have on : (@OfScientific.ofScientific ℝ Num.toOfScientific 10 true 1 : ℝ) = 1 := by
    rw [num_ofScientific]; norm_num
  have ad : ∀ a b : ℝ, (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b) = a + b := fun _ _ => rfl
  have su : ∀ a b : ℝ, (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b) = a - b := fun _ _ => rfl
  have mu : ∀ a b : ℝ, (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b) = a * b := fun _ _ => rfl
  have di : ∀ a b : ℝ, (@HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b) = a / b := fun _ _ => rfl
  have gt' : ∀ a b : ℝ, (@GT.gt ℝ Num.toLT a b) ↔ b < a := fun _ _ => Iff.rfl
  unfold part corner
  cases h0 : sample_raw n b ix iy <;> cases h1 : sample_raw n b (ix + 1) iy <;>
    cases h2 : sample_raw n b ix (iy + 1) <;> cases h3 : sample_raw n b (ix + 1) (iy + 1) <;>
    simp [z, o, zn, on, ad, su, mu, di, gt', h0, h1, h2, h3, Id.run, pure, bind]

/-- The weights are those of the bilinear formula: none is negative and they sum to one. -/
theorem corner_weights (ix iy : Int) (fx fy : ℝ) (x0 : 0 ≤ fx) (x1 : fx ≤ 1) (y0 : 0 ≤ fy) (y1 : fy ≤ 1) :
    (∀ k, 0 ≤ (corner ix iy fx fy k).2.2) ∧ (corner ix iy fx fy 0).2.2 + (corner ix iy fx fy 1).2.2 +
      (corner ix iy fx fy 2).2.2 + (corner ix iy fx fy 3).2.2 = 1 := by
  have a := sub_nonneg.2 x1
  have b := sub_nonneg.2 y1
  refine ⟨fun k => ?_, by unfold corner; ring⟩
  fin_cases k <;> exact mul_nonneg (by assumption) (by assumption)

/-- **No-data never enters the mean**: near a hole of the grid, the height given lies between the lowest and the highest
of the corners which have one. A corner without data can only be left out, never counted as a number. -/
theorem remaining_corners_between (n : Node ℝ) (b ix iy : Int) (fx fy lo hi z : ℝ)
    (x0 : 0 ≤ fx) (x1 : fx ≤ 1) (y0 : 0 ≤ fy) (y1 : fy ≤ 1)
    (h : R4 n b (ix, iy) (fx, fy) = some z)
    (hv : ∀ k v, sample_raw n b (corner ix iy fx fy k).1 (corner ix iy fx fy k).2.1 = some v → lo ≤ v ∧ v ≤ hi) :
    lo ≤ z ∧ z ≤ hi := by
  rw [remaining_corners_eq] at h
  dsimp only at h
  have w := (corner_weights ix iy fx fy x0 x1 y0 y1).1
  have p : ∀ k, lo * (part n b (corner ix iy fx fy k)).2 ≤ (part n b (corner ix iy fx fy k)).1 ∧
      (part n b (corner ix iy fx fy k)).1 ≤ hi * (part n b (corner ix iy fx fy k)).2 := by
    intro k
    unfold part
    cases e : sample_raw n b (corner ix iy fx fy k).1 (corner ix iy fx fy k).2.1 with
    | none => simp
    | some v =>
      obtain ⟨a, c⟩ := hv k v e
      exact ⟨mul_le_mul_of_nonneg_right a (w k), mul_le_mul_of_nonneg_right c (w k)⟩
  split at h
  · rename_i t
    cases h
    have p0 := p 0; have p1 := p 1; have p2 := p 2; have p3 := p 3
    rw [le_div_iff₀ t, div_le_iff₀ t]
    constructor <;> nlinarith
  · cases h

/-- With its four corners the cell gives the bilinear value. -/
theorem remaining_corners_all (n : Node ℝ) (b ix iy : Int) (fx fy v00 v10 v01 v11 : ℝ)
    (h0 : sample_raw n b ix iy = some v00) (h1 : sample_raw n b (ix + 1) iy = some v10)
    (h2 : sample_raw n b ix (iy + 1) = some v01) (h3 : sample_raw n b (ix + 1) (iy + 1) = some v11) :
    R4 n b (ix, iy) (fx, fy) = some (v00 * ((1 - fx) * (1 - fy)) + v10 * (fx * (1 - fy)) + v01 * ((1 - fx) * fy) +
      v11 * (fx * fy)) := by
  rw [remaining_corners_eq]
  simp only [part, corner, h0, h1, h2, h3]
  have t : (1 - fx) * (1 - fy) + fx * (1 - fy) + (1 - fx) * fy + fx * fy = 1 := by ring
  rw [t]
  norm_num

/-- A cell without a single corner that has data is refused. -/
theorem remaining_corners_none (n : Node ℝ) (b ix iy : Int) (fx fy : ℝ)
    (h : ∀ k, sample_raw n b (corner ix iy fx fy k).1 (corner ix iy fx fy k).2.1 = none) :
    R4 n b (ix, iy) (fx, fy) = none := by
  rw [remaining_corners_eq]
  simp only [part, h]
  norm_num

end reals

end ProjModel.Gen.projections.gridshift.GrApply
