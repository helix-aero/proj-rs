import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s00

/-! # `tinshift::parse_json`: the vertices and the triangles are those of the file -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R4Tin

open Gen.projections.models Gen.projections.models.tinshift LotC

variable {α : Type} [Num α]

theorem r4_run {β σ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (P : List β → σ → Prop)
    (step : ∀ pre a s t, a ∈ l → P pre s → f a s = some t → ∃ s', t = .yield s' ∧ P (pre ++ [a]) s') :
    ∀ s r, P [] s → forIn l s f = some r → P l r := by
  have gen : ∀ (suf pre : List β), (∀ a ∈ suf, a ∈ l) → ∀ s r, P pre s → forIn suf s f = some r → P (pre ++ suf) r := by
    intro suf
    induction suf with
    | nil => intro pre _ s r hs h; cases h; simpa using hs
    | cons a suf ih =>
      intro pre hm s r hs h
      rw [List.forIn_cons] at h
      obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s', rfl, h3⟩ := step pre a s t (hm a (by simp)) hs h1
      have := ih (pre ++ [a]) (fun b hb => hm b (by simp [hb])) s' r h3 h2
      simpa using this
  intro s r hs h
  simpa using gen l [] (fun _ h => h) s r hs h

theorem r4_ob {β γ : Type} {x : Option β} {k : β → Option γ} {r : γ} (hx : (x >>= k) = some r) : ∃ a, x = some a ∧ k a = some r :=
  Option.bind_eq_some_iff.1 hx

theorem r4_peel {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hx : x = none) :
    ¬ c ∧ y = some r := by
  split at h
  · rw [hx] at h; cases h
  · exact ⟨‹_›, h⟩

/-- The cell of a row under the column with this name. -/
def Cell (columns row : Array (json.Value α)) (name : String) (cell : json.Value α) : Prop :=
  ∃ (i : ℕ) (c : json.Value α), columns[i]? = some c ∧ c.as_str = some name ∧ row[i]? = some cell

/-- The number under the column with this name. -/
def Number (columns row : Array (json.Value α)) (name : String) (v : α) : Prop :=
  ∃ cell, Cell columns row name cell ∧ cell.as_f64 = some v

/-- What is kept of a vertex of the file: its place, the place it moves to, and how much its height changes. -/
def VertexOf (columns : Array (json.Value α)) (hor ver : Bool) (vertex : json.Value α) (kept : List α) : Prop :=
  ∃ row x y m z, vertex.as_array = some row ∧ row.size = columns.size ∧ kept = [x, y] ++ m ++ z ∧
    Number columns row "source_x" x ∧ Number columns row "source_y" y ∧
    (hor = false ∧ m = [] ∨ hor = true ∧ ∃ x' y', m = [x', y'] ∧ Number columns row "target_x" x' ∧ Number columns row "target_y" y') ∧
    (ver = false ∧ z = [] ∨ ver = true ∧ ∃ d, z = [d] ∧ (Number columns row "offset_z" d ∨
      ∃ s t, Number columns row "source_z" s ∧ Number columns row "target_z" t ∧ d = t - s))

/-- What is kept of a triangle of the file: its three vertices, each one a vertex of the file. -/
def TriangleOf (columns : Array (json.Value α)) (n : ℕ) (triangle : json.Value α) (kept : Array ℤ) : Prop :=
  ∃ row a b c, triangle.as_array = some row ∧ row.size = columns.size ∧ kept = #[a, b, c] ∧
    (∃ cell, Cell columns row "idx_vertex1" cell ∧ index_of cell = some a) ∧
    (∃ cell, Cell columns row "idx_vertex2" cell ∧ index_of cell = some b) ∧
    (∃ cell, Cell columns row "idx_vertex3" cell ∧ index_of cell = some c) ∧ 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n ∧ 0 ≤ c ∧ c < n

/-- `o` is the number of a column with this name, if anything. -/
def Col (columns : Array (json.Value α)) (name : String) (o : Option ℤ) : Prop :=
  ∀ i, o = some i → ∃ (n : ℕ) (c : json.Value α), i = n ∧ columns[n]? = some c ∧ c.as_str = some name

theorem col_none (columns : Array (json.Value α)) (name : String) : Col columns name none := fun i h => by cases h

theorem col_cell {columns row : Array (json.Value α)} {name : String} {o : Option ℤ} {i : ℤ} {cell : json.Value α} (h : Col columns name o)
    (h1 : o = some i) (h2 : Rs.getO row i = some cell) : Cell columns row name cell := by
  obtain ⟨n, c, rfl, h3, h4⟩ := h i h1
  exact ⟨n, c, h3, h4, by simpa [Rs.getO] using h2⟩

theorem index_nonneg (v : json.Value α) (i : ℤ) (h : index_of v = some i) : 0 ≤ i := by
  unfold index_of at h
  obtain ⟨x, _, h⟩ := r4_ob h
  obtain ⟨_, h⟩ := r4_peel h rfl
  cases h
  unfold Rs.satInt
  dsimp only
  split
  · exact le_rfl
  · split <;> omega

omit [Num α] in
theorem mem_mapIdx (columns : Array (json.Value α)) (a : ℤ × json.Value α) (h : a ∈ (columns.mapIdx fun k x => ((k : ℤ), x)).toList) :
    ∃ n : ℕ, a.1 = n ∧ columns[n]? = some a.2 := by
  rw [Array.toList_mapIdx, List.mem_mapIdx] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, rfl, by simp⟩

/-- The seven columns of a vertex. -/
def Cols (columns : Array (json.Value α)) (s : Option ℤ × Option ℤ × Option ℤ × Option ℤ × Option ℤ × Option ℤ × Option ℤ) : Prop :=
  Col columns "source_x" s.1 ∧ Col columns "source_y" s.2.1 ∧ Col columns "source_z" s.2.2.1 ∧ Col columns "target_x" s.2.2.2.1 ∧
    Col columns "target_y" s.2.2.2.2.1 ∧ Col columns "target_z" s.2.2.2.2.2.1 ∧ Col columns "offset_z" s.2.2.2.2.2.2

set_option maxHeartbeats 1000000 in
/-- Every triangulation that is read is the one of the file: the vertices, one after the other in the order of the file, each
with the numbers written under the columns `source_x`, `source_y`, then `target_x` and `target_y` when it moves the point, then
`offset_z`, or `target_z` less `source_z`, when it moves the height; and the triangles in the order of the file, each naming
three vertices of the file under the columns `idx_vertex1` to `idx_vertex3`. -/
theorem r4_parse_json (text : String) (tin : Tin α) (h : parse_json text = some tin) :
    ∃ value root columns names raw tris, json.parse (α := α) text = some value ∧ value.as_object = some root ∧
      json.arr root "vertices_columns" = some columns ∧ json.arr root "triangles_columns" = some names ∧
      json.arr root "vertices" = some raw ∧ json.arr root "triangles" = some tris ∧
      (∃ rows : List (List α), tin.vertices.toList = rows.flatten ∧
        List.Forall₂ (VertexOf columns tin.horizontal tin.vertical) raw.toList rows) ∧
      List.Forall₂ (TriangleOf names raw.size) tris.toList tin.triangles.toList := by
  unfold parse_json at h
  obtain ⟨value, e1, h1⟩ := r4_ob h
  clear h
  obtain ⟨root, e2, h2⟩ := r4_ob h1
  clear h1
  obtain ⟨ft, -, h1⟩ := r4_ob h2
  clear h2
  obtain ⟨-, h2⟩ := r4_peel h1 rfl
  clear h1
  obtain ⟨version, -, h1⟩ := r4_ob h2
  clear h2
  obtain ⟨-, h2⟩ := r4_peel h1 rfl
  clear h1
  rcases ite_eq_iff.mp h2 with ⟨-, h1⟩ | ⟨-, h1⟩
  on_goal 1 =>
    clear h2
    obtain ⟨-, h2⟩ := r4_peel h1 rfl
    clear h1
    obtain ⟨word, -, h1⟩ := r4_ob h2
    clear h2
    split at h1
  on_goal 4 => cases h1
  all_goals
    try clear h2
    obtain ⟨comps, -, h2⟩ := r4_ob h1
    clear h1
    obtain ⟨⟨o1, hor, ver⟩, l1, h1⟩ := r4_ob h2
    clear h2
    rw [← Array.forIn_toList] at l1
    have n1 := r4_run comps.toList _ (fun _ (s : Option (Tin α) × Bool × Bool) => s.1 = none) (by
      rintro - a s t - hs e
      obtain ⟨w, -, e⟩ := r4_ob e
      split at e <;> cases e <;> exact ⟨_, rfl, rfl⟩) _ _ rfl l1
    simp only at n1
    subst n1
    clear l1
    obtain ⟨columns, e3, h2⟩ := r4_ob h1
    clear h1
    obtain ⟨⟨sx, sy, sz, tx, ty, tz, oz⟩, l2, h1⟩ := r4_ob h2
    clear h2
    rw [← Array.forIn_toList] at l2
    have n2 := r4_run _ _ (fun _ s => Cols columns s) (by
      rintro - ⟨i, a⟩ ⟨s1, s2, s3, s4, s5, s6, s7⟩ t ha ⟨c1, c2, c3, c4, c5, c6, c7⟩ e
      obtain ⟨n, hn, hc⟩ := mem_mapIdx _ _ ha
      dsimp only at hn hc c1 c2 c3 c4 c5 c6 c7
      obtain ⟨w, hw, e⟩ := r4_ob e
      split at e <;> cases e <;> refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | (rintro j ⟨⟩; exact ⟨n, a, hn, hc, hw⟩)) _ _
      ⟨col_none _ _, col_none _ _, col_none _ _, col_none _ _, col_none _ _, col_none _ _, col_none _ _⟩ l2
    clear l2
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := n2
    dsimp only at c1 c2 c3 c4 c5 c6 c7
    obtain ⟨vx, hvx, h2⟩ := r4_ob h1
    clear h1
    obtain ⟨vy, hvy, h1⟩ := r4_ob h2
    clear h2
    obtain ⟨-, h2⟩ := r4_peel h1 rfl
    clear h1
    obtain ⟨-, h1⟩ := r4_peel h2 rfl
    clear h2
    obtain ⟨names, e4, h2⟩ := r4_ob h1
    clear h1
    obtain ⟨⟨i1, i2, i3⟩, l3, h1⟩ := r4_ob h2
    clear h2
    rw [← Array.forIn_toList] at l3
    have n3 := r4_run _ _ (fun _ (s : Option ℤ × Option ℤ × Option ℤ) =>
        Col names "idx_vertex1" s.1 ∧ Col names "idx_vertex2" s.2.1 ∧ Col names "idx_vertex3" s.2.2) (by
      rintro - ⟨i, a⟩ ⟨s1, s2, s3⟩ t ha ⟨c1, c2, c3⟩ e
      obtain ⟨n, hn, hc⟩ := mem_mapIdx _ _ ha
      dsimp only at hn hc c1 c2 c3
      obtain ⟨w, hw, e⟩ := r4_ob e
      split at e <;> cases e <;> refine ⟨_, rfl, ?_, ?_, ?_⟩ <;>
        first | assumption | (rintro j ⟨⟩; exact ⟨n, a, hn, hc, hw⟩)) _ _
      ⟨col_none _ _, col_none _ _, col_none _ _⟩ l3
    clear l3
    obtain ⟨d1, d2, d3⟩ := n3
    dsimp only at d1 d2 d3
    obtain ⟨j1, hj1, h2⟩ := r4_ob h1
    clear h1
    obtain ⟨j2, hj2, h1⟩ := r4_ob h2
    clear h2
    obtain ⟨j3, hj3, h2⟩ := r4_ob h1
    clear h1
    dsimp (config := { zeta := false }) only at h2 hvx hvy hj1 hj2 hj3
    extract_lets st0 vs0 tr0 textOf header jr jq st1 at h2
    have key : ∀ st, jr () st = some tin → ∃ value root columns names raw tris, json.parse (α := α) text = some value ∧
        value.as_object = some root ∧
        json.arr root "vertices_columns" = some columns ∧ json.arr root "triangles_columns" = some names ∧
        json.arr root "vertices" = some raw ∧ json.arr root "triangles" = some tris ∧
        (∃ rows : List (List α), tin.vertices.toList = rows.flatten ∧
          List.Forall₂ (VertexOf columns tin.horizontal tin.vertical) raw.toList rows) ∧
        List.Forall₂ (TriangleOf names raw.size) tris.toList tin.triangles.toList := by
      clear h2 jq
      intro st h
      unfold jr at h
      beta_reduce at h
      obtain ⟨raw, e5, h⟩ := r4_ob h
      obtain ⟨⟨o2, verts⟩, l2, h⟩ := r4_ob h
      rw [← Array.forIn_toList] at l2
      have n2 := r4_run raw.toList _ (fun pre (s : Option (Tin α) × Array α) => s.1 = none ∧
          ∃ rows : List (List α), s.2.toList = rows.flatten ∧ List.Forall₂ (VertexOf columns hor ver) pre rows) (by
        rintro pre a ⟨s1, s2⟩ t ha ⟨hs, rows, q1, q2⟩ e
        dsimp only at hs q1
        subst hs
        have grow : ∀ kept : List α, VertexOf columns hor ver a kept → ∃ rows : List (List α),
            s2.toList ++ kept = rows.flatten ∧ List.Forall₂ (VertexOf columns hor ver) (pre ++ [a]) rows := by
          intro kept hk
          exact ⟨rows ++ [kept], by simp [q1], List.rel_append q2 (.cons hk .nil)⟩
        obtain ⟨row, r1, e⟩ := r4_ob e
        obtain ⟨r2, e⟩ := r4_peel e rfl
        replace r2 : row.size = columns.size := by simpa using r2
        obtain ⟨cx, r3, e⟩ := r4_ob e
        obtain ⟨x, r4, e⟩ := r4_ob e
        obtain ⟨cy, r5, e⟩ := r4_ob e
        obtain ⟨y, r6, e⟩ := r4_ob e
        extract_lets v2 jp at e
        have nx : Number columns row "source_x" x := ⟨cx, col_cell c1 hvx r3, r4⟩
        have ny : Number columns row "source_y" y := ⟨cy, col_cell c2 hvy r5, r6⟩
        have last : ∀ (m : List α) (v : Array α), v.toList = s2.toList ++ ([x, y] ++ m) →
            (hor = false ∧ m = [] ∨ hor = true ∧ ∃ x' y', m = [x', y'] ∧ Number columns row "target_x" x' ∧ Number columns row "target_y" y') →
            jp () v = some t → ∃ s', t = .yield s' ∧ s'.1 = none ∧ ∃ rows : List (List α), s'.2.toList = rows.flatten ∧
              List.Forall₂ (VertexOf columns hor ver) (pre ++ [a]) rows := by
          clear e
          intro m v hv hm e
          unfold jp at e
          beta_reduce at e
          split at e
          · next hver =>
            cases oz with
            | some i =>
              obtain ⟨cd, r7, e⟩ := r4_ob e
              obtain ⟨d, r8, e⟩ := r4_ob e
              cases e
              obtain ⟨rows', g1, g2⟩ := grow ([x, y] ++ m ++ [d]) ⟨row, x, y, m, [d], r1, r2, rfl, nx, ny, hm,
                .inr ⟨hver, d, rfl, .inl ⟨cd, col_cell c7 rfl r7, r8⟩⟩⟩
              exact ⟨_, rfl, rfl, rows', by rw [← g1]; simp [hv], g2⟩
            | none =>
              obtain ⟨i, hi, e⟩ := r4_ob e
              obtain ⟨cs, r7, e⟩ := r4_ob e
              obtain ⟨zs, r8, e⟩ := r4_ob e
              obtain ⟨k, hk, e⟩ := r4_ob e
              obtain ⟨ct, r9, e⟩ := r4_ob e
              obtain ⟨zt, r10, e⟩ := r4_ob e
              cases e
              obtain ⟨rows', g1, g2⟩ := grow ([x, y] ++ m ++ [zt - zs]) ⟨row, x, y, m, [zt - zs], r1, r2, rfl, nx, ny, hm,
                .inr ⟨hver, _, rfl, .inr ⟨zs, zt, ⟨cs, col_cell c3 hi r7, r8⟩, ⟨ct, col_cell c6 hk r9, r10⟩, rfl⟩⟩⟩
              exact ⟨_, rfl, rfl, rows', by rw [← g1]; simp [hv], g2⟩
          · next hver =>
            cases e
            obtain ⟨rows', g1, g2⟩ := grow ([x, y] ++ m ++ []) ⟨row, x, y, m, [], r1, r2, rfl, nx, ny, hm,
              .inl ⟨by simpa using hver, rfl⟩⟩
            exact ⟨_, rfl, rfl, rows', by rw [← g1]; simp [hv], g2⟩
        clear_value jp
        split at e
        · next hhor =>
          obtain ⟨i, hi, e⟩ := r4_ob e
          obtain ⟨ca, r7, e⟩ := r4_ob e
          obtain ⟨x', r8, e⟩ := r4_ob e
          obtain ⟨k, hk, e⟩ := r4_ob e
          obtain ⟨cb, r9, e⟩ := r4_ob e
          obtain ⟨y', r10, e⟩ := r4_ob e
          refine last [x', y'] _ (by simp [v2]) (.inr ⟨hhor, x', y', rfl, ⟨ca, col_cell c4 hi r7, r8⟩, ⟨cb, col_cell c5 hk r9, r10⟩⟩) e
        · next hhor => exact last [] _ (by simp [v2]) (.inl ⟨by simpa using hhor, rfl⟩) e) _ _
        ⟨rfl, [], rfl, .nil⟩ l2
      clear l2
      obtain ⟨n2, n3⟩ := n2
      dsimp only at n2 n3
      subst n2
      obtain ⟨tris, e6, h⟩ := r4_ob h
      obtain ⟨⟨o3, triangles⟩, l3, h⟩ := r4_ob h
      rw [← Array.forIn_toList] at l3
      have n4 := r4_run tris.toList _ (fun pre (s : Option (Tin α) × Array (Array ℤ)) => s.1 = none ∧
          List.Forall₂ (TriangleOf names raw.size) pre s.2.toList) (by
        rintro pre x ⟨s1, s2⟩ t hx ⟨hs, hz⟩ e
        dsimp only at hs hz
        obtain ⟨row, r1, e⟩ := r4_ob e
        obtain ⟨r2, e⟩ := r4_peel e rfl
        replace r2 : row.size = names.size := by simpa using r2
        obtain ⟨ca, r3, e⟩ := r4_ob e
        obtain ⟨a, r4, e⟩ := r4_ob e
        obtain ⟨cb, r5, e⟩ := r4_ob e
        obtain ⟨b, r6, e⟩ := r4_ob e
        obtain ⟨cc, r7, e⟩ := r4_ob e
        obtain ⟨c, r8, e⟩ := r4_ob e
        obtain ⟨big, e⟩ := r4_peel e rfl
        cases e
        simp only [Int.ofNat_eq_natCast, not_or, ge_iff_le, not_le] at big
        refine ⟨_, rfl, rfl, ?_⟩
        rw [Array.toList_push]
        exact List.rel_append hz (.cons ⟨row, a, b, c, r1, r2, rfl, ⟨ca, col_cell d1 hj1 r3, r4⟩, ⟨cb, col_cell d2 hj2 r5, r6⟩,
          ⟨cc, col_cell d3 hj3 r7, r8⟩, index_nonneg _ _ r4, big.1.1, index_nonneg _ _ r6, big.1.2, index_nonneg _ _ r8, big.2⟩ .nil))
        _ _ ⟨rfl, .nil⟩ l3
      clear l3
      obtain ⟨n4, n5⟩ := n4
      dsimp only at n4 n5
      subst n4
      have e := Option.some.inj h
      subst e
      exact ⟨value, root, columns, names, raw, tris, e1, e2, e3, e4, e5, e6, n3, n5⟩
    have key' : ∀ st, jq () st = some tin → _ := fun st h => by
      unfold jq at h
      beta_reduce at h
      split at h
      · exact key _ h
      · exact key _ h
    clear_value jq
    split at h2
    · exact key' _ h2
    · exact key' _ h2

end ProjModel.R4Tin
