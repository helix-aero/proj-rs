import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s01

/-! # A triangulation read from a GeoPackage -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6TinGpkg

open Gen.projections.models Gen.projections.models.tinshift Gen.engine LotC

variable {α : Type} [Num α]

/-- What is asked of a result: the one refusal `IllegalValue "file"`, or a value with the property. -/
def T6Good {γ : Type} (G : γ → Prop) (r : Except CreateError γ) : Prop :=
  match r with
  | .error e => e = .IllegalValue "file"
  | .ok v => G v

theorem t6_bind {β γ : Type} {G : γ → Prop} (x : Except CreateError β) (K : β → Except CreateError γ) (hx : T6Good (fun _ => True) x) (hK : ∀ v, x = .ok v → T6Good G (K v)) :
    T6Good G (x >>= K) := by
  cases x with
  | error e => exact hx
  | ok v => exact hK v rfl

theorem t6_mapError {ε β : Type} (x : Except ε β) : T6Good (fun _ => True) (Except.mapError (fun _ => CreateError.IllegalValue "file") x) := by
  cases x <;> first | rfl | trivial

theorem t6_okOr {β : Type} (x : Option β) : T6Good (fun _ => True) (Rs.okOr x (CreateError.IllegalValue "file")) := by
  cases x <;> first | rfl | trivial

theorem t6_loop {β σ γ : Type} {G : γ → Prop} (l : List β) (init : σ) (f : β → σ → Except CreateError (ForInStep σ)) (K : σ → Except CreateError γ) (P : σ → Prop)
    (h0 : P init) (hf : ∀ a s, P s → T6Good (fun t => ∃ s', t = ForInStep.yield s' ∧ P s') (f a s)) (hK : ∀ s, P s → T6Good G (K s)) : T6Good G (forIn l init f >>= K) := by
  induction l generalizing init with
  | nil => exact hK _ h0
  | cons a l ih =>
    rw [List.forIn_cons]
    have := hf a init h0
    cases h : f a init with
    | error e => rw [h] at this; exact this
    | ok t =>
      rw [h] at this
      obtain ⟨s', rfl, hs⟩ := this
      exact ih s' hs

theorem t6_array_loop {β σ γ : Type} {G : γ → Prop} (l : Array β) (init : σ) (f : β → σ → Except CreateError (ForInStep σ)) (K : σ → Except CreateError γ) (P : σ → Prop)
    (h0 : P init) (hf : ∀ a s, P s → T6Good (fun t => ∃ s', t = ForInStep.yield s' ∧ P s') (f a s)) (hK : ∀ s, P s → T6Good G (K s)) : T6Good G (forIn l init f >>= K) := by
  rw [← Array.forIn_toList]; exact t6_loop _ init f K P h0 hf hK

/-- What the file must hold first: a database, whose metadata of `https://proj.org` is a JSON object, of the type `triangulation_file` and of a version that starts with `1.`. -/
def T6Header (bytes : Array ℤ) : Prop :=
  ∃ (connection : Gen.outside.Connection α) (metadata : String) (root : Array (String × json.Value α)), Gen.outside.Connection.of_bytes bytes = .ok connection ∧
    connection.query_row "SELECT metadata FROM gpkg_metadata WHERE md_standard_uri = 'https://proj.org'" #[] (fun row => row.get_text 0) = .ok metadata ∧
    ((json.parse metadata).bind fun value => value.as_object) = some root ∧
    json.req_str root "file_type" = some "triangulation_file" ∧ Rs.startsWith ((json.req_str root "format_version").getD "") (Rs.pStr "1.") = true

theorem t6_mapError_ok {ε ε' β : Type} (g : ε → ε') (x : Except ε β) (v : β) (h : Except.mapError g x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

theorem t6_okOr_ok {ε β : Type} (e : ε) (x : Option β) (v : β) (h : Rs.okOr x e = .ok v) : x = some v := by
  cases x <;> cases h; rfl

/-- What a triangulation read must be: points, triangles, as many numbers for each point as the two components ask for, and triangles of three corners that are all points read. -/
def T6Tin (t : Tin α) : Prop :=
  t.vertices ≠ #[] ∧ t.triangles ≠ #[] ∧ t.columns = 2 + (if t.horizontal = true then 2 else 0) + (if t.vertical = true then 1 else 0) ∧
    ∃ n : ℕ, (t.vertices.size : ℤ) = t.columns * n ∧ ∀ c ∈ t.triangles, ∃ i j k : ℤ, c = #[i, j, k] ∧ (0 ≤ i ∧ i < n) ∧ (0 ≤ j ∧ j < n) ∧ 0 ≤ k ∧ k < n

theorem t6_if {γ : Type} {G : γ → Prop} (c : Prop) [Decidable c] (jp : Unit → Except CreateError γ) (h : ¬ c → T6Good G (jp ())) :
    T6Good G (if c then ((throw (CreateError.IllegalValue "file") : Except CreateError Unit) >>= jp) else jp ()) := by
  by_cases q : c
  · rw [ite_eq_left q]; rfl
  · rw [ite_eq_right q]; exact h q

theorem t6_ite {γ : Type} {G : γ → Prop} (c : Prop) [Decidable c] (a b : Except CreateError γ) (h : c → T6Good G a) (h' : ¬ c → T6Good G b) : T6Good G (if c then a else b) := by
  by_cases q : c
  · rw [ite_eq_left q]; exact h q
  · rw [ite_eq_right q]; exact h' q

theorem t6_have {τ γ : Type} {G : γ → Prop} (P : τ → Prop) (v : τ) (body : τ → Except CreateError γ) (hv : P v) (hb : ∀ K, P K → T6Good G (body K)) :
    T6Good G (have K := v; body K) := hb v hv

theorem t6_lookup (m : Array (ℤ × ℤ)) (a : ℤ) : T6Good (fun i => ∃ e ∈ m, e.2 = i) (lookup_fid (α := α) m a) := by
  unfold lookup_fid
  cases h : m.find? (fun ((key, _) : (ℤ × ℤ)) => decide (key = a)) with
  | none => rfl
  | some e => exact ⟨e, Array.mem_of_find?_eq_some h, rfl⟩

theorem t6_lookup_bind {γ : Type} {G : γ → Prop} (m : Array (ℤ × ℤ)) (a : ℤ) (K : ℤ → Except CreateError γ) (hK : ∀ e ∈ m, T6Good G (K e.2)) :
    T6Good G (lookup_fid (α := α) m a >>= K) := by
  have := t6_lookup (α := α) m a
  cases h : lookup_fid (α := α) m a with
  | error e => rw [h] at this; exact this
  | ok v => rw [h] at this; obtain ⟨e, he, rfl⟩ := this; exact hK e he

theorem t6_index (size stored : ℤ) (n : ℕ) (hs : 0 < stored) (h : size = stored * n) : Int.tdiv size stored = n := by
  rw [h]; exact Int.mul_tdiv_cancel_left _ hs.ne'

/-- Every refusal is the same one, `IllegalValue "file"`. A file that is read has the header asked for, at least a point and a triangle, the two coordinates of each point with two more when the file moves the plane and one more when it moves the height, and each corner of a triangle is the place of a point that was read. -/
theorem t6_load_gpkg (bytes : Array ℤ) : T6Good (fun t => T6Header (α := α) bytes ∧ T6Tin (α := α) t) (load_gpkg bytes) := by
  unfold load_gpkg
  refine t6_bind _ _ (t6_mapError _) fun connection f1 => ?_
  refine t6_bind _ _ (t6_mapError _) fun metadata f2 => ?_
  refine t6_bind _ _ (t6_okOr _) fun root f3 => ?_
  refine t6_if _ _ fun f4 => ?_
  refine t6_if _ _ fun f5 => ?_
  have head : T6Header (α := α) bytes := ⟨connection, metadata, root, t6_mapError_ok _ _ _ f1, t6_mapError_ok _ _ _ f2, t6_okOr_ok _ _ _ f3, not_not.1 f4, not_not.1 f5⟩
  clear f1 f2 f3 f4 f5
  refine t6_bind _ _ (t6_okOr _) fun components _ => ?_
  refine t6_array_loop _ _ _ _ (fun _ => True) trivial (fun a s _ => ?_) fun s _ => ?_
  · dsimp only
    split
    · exact ⟨_, rfl, trivial⟩
    · exact ⟨_, rfl, trivial⟩
    · rfl
  obtain ⟨horizontal, vertical⟩ := s
  extract_lets -underBinder +onlyGivenNames h v fb K
  have hK : ∀ u f, T6Good (fun t => T6Header (α := α) bytes ∧ T6Tin (α := α) t) (K u f) := ?_
  · refine t6_ite _ _ _ (fun _ => ?_) (fun _ => hK () _)
    extract_lets -underBinder +onlyGivenNames d K'
    split
    · exact hK () _
    · exact hK () _
    · exact hK () _
    · rfl
  intro _ fallback
  refine t6_ite _ _ _ (fun _ => ?_) (fun q => absurd trivial q)
  refine t6_bind _ _ (t6_mapError _) fun info _ => ?_
  refine t6_bind _ _ (t6_mapError _) fun rows _ => ?_
  refine t6_array_loop _ _ _ _ (fun _ => True) trivial (fun a s _ => ?_) fun names _ => ?_
  · refine t6_bind _ _ (t6_mapError _) fun name _ => ?_
    dsimp only
    split <;> exact ⟨_, rfl, trivial⟩
  refine t6_if _ _ fun _ => ?_
  refine t6_if _ _ fun _ => ?_
  refine t6_bind _ _ (t6_mapError _) fun statement _ => ?_
  refine t6_bind _ _ (t6_mapError _) fun rows _ => ?_
  refine t6_array_loop _ _ _ _ (fun (s : Array (ℤ × ℤ) × Array α) => ∃ n : ℕ, (s.2.size : ℤ) = (2 + (if horizontal = true then 2 else 0) + (if vertical = true then 1 else 0)) * n ∧ ∀ e ∈ s.1, 0 ≤ e.2 ∧ e.2 < n)
    ⟨0, by simp, by simp⟩ (fun a s hs => ?_) fun s hs => ?_
  · obtain ⟨fids, vertices⟩ := s
    obtain ⟨n, h1, h2⟩ := hs
    refine t6_bind _ _ (t6_mapError _) fun v _ => ?_
    obtain ⟨fid, geom, extras⟩ := v
    refine t6_bind _ _ (t6_okOr _) fun p _ => ?_
    obtain ⟨x, y⟩ := p
    dsimp only at h1 h2
    have idx := t6_index _ _ n (by split <;> split <;> norm_num) h1
    have mem : ∀ e ∈ fids.push (fid, Int.tdiv (Int.ofNat vertices.size) (2 + (if horizontal = true then 2 else 0) + (if vertical = true then 1 else 0))), 0 ≤ e.2 ∧ e.2 < ((n + 1 : ℕ) : ℤ) := by
      intro e he
      rcases Array.mem_push.1 he with he | rfl
      · have := h2 e he; push_cast; omega
      · show 0 ≤ Int.tdiv (vertices.size : ℤ) _ ∧ Int.tdiv (vertices.size : ℤ) _ < _
        rw [idx]; push_cast; omega
    have tail : ∀ (vs : Array α) (g : ForInStep (Array (ℤ × ℤ) × Array α)), g = .yield (fids.push (fid, Int.tdiv (Int.ofNat vertices.size) (2 + (if horizontal = true then 2 else 0) + (if vertical = true then 1 else 0))), vs) →
        (vs.size : ℤ) = vertices.size + 2 + (if horizontal = true then 2 else 0) + (if vertical = true then 1 else 0) →
        ∃ s' : Array (ℤ × ℤ) × Array α, g = .yield s' ∧ ∃ n : ℕ, (s'.2.size : ℤ) = (2 + (if horizontal = true then 2 else 0) + (if vertical = true then 1 else 0)) * n ∧ ∀ e ∈ s'.1, 0 ≤ e.2 ∧ e.2 < n := by
      rintro vs g rfl hv
      refine ⟨_, rfl, n + 1, ?_, mem⟩
      dsimp only
      rw [hv, h1]; push_cast; ring
    refine t6_ite _ _ _ (fun qh => ?_) (fun qh => ?_)
    · have qh : horizontal = true := qh
      refine t6_bind _ _ (t6_okOr _) fun v1 _ => ?_
      refine t6_bind _ _ (t6_okOr _) fun v2 _ => ?_
      refine t6_ite _ _ _ (fun qv => ?_) (fun qv => ?_)
      · have qv : vertical = true := qv
        refine t6_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
        · refine t6_bind _ _ (t6_okOr _) fun v3 _ => ?_
          exact tail _ _ rfl (by simp [qh, qv]; omega)
        · refine t6_bind _ _ (t6_okOr _) fun v3 _ => ?_
          refine t6_bind _ _ (t6_okOr _) fun v4 _ => ?_
          exact tail _ _ rfl (by simp [qh, qv]; omega)
      · have qv : vertical = false := by simpa using (show ¬ vertical = true from qv)
        exact tail _ _ rfl (by simp [qh, qv]; omega)
    · have qh : horizontal = false := by simpa using (show ¬ horizontal = true from qh)
      refine t6_ite _ _ _ (fun qv => ?_) (fun qv => ?_)
      · have qv : vertical = true := qv
        refine t6_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
        · refine t6_bind _ _ (t6_okOr _) fun v3 _ => ?_
          exact tail _ _ rfl (by simp [qh, qv]; omega)
        · refine t6_bind _ _ (t6_okOr _) fun v3 _ => ?_
          refine t6_bind _ _ (t6_okOr _) fun v4 _ => ?_
          exact tail _ _ rfl (by simp [qh, qv]; omega)
      · have qv : vertical = false := by simpa using (show ¬ vertical = true from qv)
        exact tail _ _ rfl (by simp [qh, qv]; omega)
  obtain ⟨fids, vertices⟩ := s
  obtain ⟨n, h1, h2⟩ := hs
  refine t6_bind _ _ (t6_mapError _) fun tri _ => ?_
  refine t6_bind _ _ (t6_mapError _) fun mapped _ => ?_
  refine t6_array_loop _ _ _ _ (fun (s : Array (Array ℤ)) => ∀ c ∈ s, ∃ i j k : ℤ, c = #[i, j, k] ∧ (0 ≤ i ∧ i < n) ∧ (0 ≤ j ∧ j < n) ∧ 0 ≤ k ∧ k < n)
    (by simp) (fun a s hs => ?_) fun s hs => ?_
  · refine t6_bind _ _ (t6_mapError _) fun v _ => ?_
    obtain ⟨a, b, c⟩ := v
    refine t6_lookup_bind _ _ _ fun e1 m1 => ?_
    refine t6_lookup_bind _ _ _ fun e2 m2 => ?_
    refine t6_lookup_bind _ _ _ fun e3 m3 => ?_
    refine ⟨_, rfl, fun c hc => ?_⟩
    rcases Array.mem_push.1 hc with hc | rfl
    · exact hs c hc
    · exact ⟨_, _, _, rfl, h2 _ m1, h2 _ m2, h2 _ m3⟩
  refine t6_if _ _ fun q => ?_
  refine ⟨head, ?_, ?_, rfl, n, h1, hs⟩
  · rintro rfl; exact q (.inl rfl)
  · rintro rfl; exact q (.inr rfl)

theorem t6_push_loop {ι ε β : Type} (cell : ι → Except ε β) (f : ι → Array β → Except ε (ForInStep (Array β)))
    (hf : ∀ i s, f i s = match cell i with | .ok x => .ok (.yield (s.push x)) | .error e => .error e) (l : List ι) (init : Array β) :
    forIn l init f = (l.mapM cell).map fun cs => init ++ cs.toArray := by
  induction l generalizing init with
  | nil => simp [Except.map, pure, Except.pure]
  | cons a l ih =>
    rw [List.forIn_cons, hf, List.mapM_cons]
    cases cell a with
    | error e => rfl
    | ok x =>
      dsimp only [bind, Except.bind]
      rw [ih]
      cases l.mapM cell <;> simp [Except.map, pure, Except.pure]

/-- A row of the vertices is the number of the point, its geometry, then as many numbers as asked, read in the columns from the third one on, in order; the first column that cannot be read refuses the row. -/
theorem t6_vertex_row (row : Gen.outside.Row α) (n : ℕ) :
    vertex_row row n = (do
      let fid ← row.get_int 0
      let geom ← row.get_bytes 1
      let extras ← (List.range n).mapM fun (c : ℕ) => row.get_real (2 + (c : ℤ))
      return (fid, geom, extras.toArray)) := by
  have r : (Rs.rangeI 0 n).toList = (List.range n).map fun (k : ℕ) => (k : ℤ) := by simp [Rs.rangeI]
  unfold vertex_row
  dsimp only [bind, Except.bind, pure, Except.pure]
  cases row.get_int 0 with
  | error e => rfl
  | ok fid =>
    dsimp only
    cases row.get_bytes 1 with
    | error e => rfl
    | ok geom =>
      dsimp only
      rw [← Array.forIn_toList, t6_push_loop (fun c : ℤ => row.get_real (2 + c)) _ (fun i s => by cases row.get_real (2 + i) <;> rfl), r, List.mapM_map]
      have e : List.mapM ((fun c : ℤ => row.get_real (2 + c)) ∘ fun k : ℕ => (k : ℤ)) (List.range n) = (List.range n).mapM fun (c : ℕ) => row.get_real (2 + (c : ℤ)) := rfl
      rw [e]
      cases (List.range n).mapM fun (c : ℕ) => row.get_real (2 + (c : ℤ)) with
      | error e => rfl
      | ok cs => simp [Except.map]

end ProjModel.T6TinGpkg
