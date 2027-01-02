import ProjProofs.LemmasC
import ProjModel.Gen.gie

/-! # `run_gie`: which lines of a test file count -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6GieFile

open Gen.gie LotC

variable {α : Type} [Num α]

attribute [local irreducible] dispatch decorative split_tag strip_comment

/-- A command read and not run yet, as the command to run. -/
def t6_flush : Option (String × String) → List (String × String)
  | none => []
  | some (tag, args) => [(tag, Rs.trim args)]

/-- In a strict section, a command goes on with the next line when it ends with a backslash. -/
def t6_goes_on (args : String) : Bool := Rs.endsWith (Rs.trimEnd args) (Rs.pChar '\\')

variable (α) in
/-- The commands of a file, line by line. `inside` says that the line is in a section, `strict` that the section is a strict one, `pending` is a command that following lines may still complete, and `opened` a command of a strict section that ended with a backslash. -/
def t6_commands (inside strict : Bool) (pending opened : Option (String × String)) : List String → List (String × String)
  | [] => match opened with
    | some (tag, args) => [(tag, Rs.trim (String.ofList args.toList.dropLast))]
    | none => t6_flush pending
  | raw :: rest =>
    let line := Rs.trim (strip_comment (α := α) raw)
    match opened with
    | some (tag, args) =>
      let args := (String.ofList args.toList.dropLast).push ' ' ++ line
      if t6_goes_on args = true then t6_commands inside strict none (some (tag, args)) rest
      else (tag, Rs.trim args) :: t6_commands inside strict none none rest
    | none =>
      if Rs.startsWith line (Rs.pStr "<gie-strict>") = true then t6_flush pending ++ t6_commands true true none none rest
      else if (Rs.startsWith line (Rs.pStr "</gie-strict>") = true ∨ Rs.startsWith line (Rs.pStr "</gie>") = true) ∨ Rs.startsWith line (Rs.pStr "<gie>") = true then
        t6_flush pending ++ t6_commands (Rs.startsWith line (Rs.pStr "<gie")) (Rs.startsWith line (Rs.pStr "<gie-strict>")) none none rest
      else if ¬ inside = true then t6_commands inside strict pending none rest
      else if line.isEmpty = true then t6_commands inside strict pending none rest
      else if decorative (α := α) line = true then t6_flush pending ++ t6_commands inside strict none none rest
      else if (split_tag (α := α) line).1.isEmpty = true then t6_commands inside strict (pending.map fun p => (p.1, p.2 ++ " " ++ line)) none rest
      else if strict = true then t6_flush pending ++
        (if t6_goes_on (split_tag (α := α) line).2 = true then t6_commands inside strict none (some (split_tag (α := α) line)) rest
          else ((split_tag (α := α) line).1, Rs.trim (split_tag (α := α) line).2) :: t6_commands inside strict none none rest)
      else t6_flush pending ++ t6_commands inside strict (some (split_tag (α := α) line)) none rest

/-- The commands run one after the other, each by `run`. -/
def t6_run (run : String → String → OpState α → Counts → Array String → OpState α × Counts × Array String)
    (s : OpState α × Counts × Array String) (commands : List (String × String)) : OpState α × Counts × Array String :=
  commands.foldl (fun s c => run c.1 c.2 s.1 s.2.1 s.2.2) s

theorem t6_run_app (D : String → String → OpState α → Counts → Array String → OpState α × Counts × Array String)
    (s : OpState α × Counts × Array String) (a b : List (String × String)) : t6_run D s (a ++ b) = t6_run D (t6_run D s a) b := List.foldl_append ..

/-- The state before the first line. -/
def t6_start (config : Config) : OpState α :=
  { config := config, readiness := .Unsupported, operation := none, candidates := none, definition := "", inverse := false, tolerance := (5.0e-4 : α),
    accepted := Gen.engine.Coord.xy (0.0 : α) (0.0 : α), skip_rest := false, crs_src := "", crs_dst := "", crs_pair := false, swap_xy := false }

theorem t6_id_bind {σ γ : Type} (x : Id σ) (K : σ → Id γ) (P : σ → Prop) (Q : γ → Prop) (hx : P (Id.run x)) (hK : ∀ s, P s → Q (Id.run (K s))) :
    Q (Id.run (x >>= K)) := hK _ hx

theorem t6_drop (L : Array String) (n : ℕ) (h : n < L.size) : L.toList.drop n = Rs.idx L n :: L.toList.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [Rs.idx, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]

theorem t6_inner (D : String → String → OpState α → Counts → Array String → OpState α × Counts × Array String) (L : Array String) (hL : L.size < 1000000) (inside strict : Bool) (S T : OpState α × Counts × Array String) (tag : String) (a : ℤ) (n : ℕ) (ha : a = n) (hn : n ≤ L.size) (args : String)
    (h : t6_run D S (if t6_goes_on args = true then t6_commands α inside strict none (some (tag, args)) (L.toList.drop n)
      else (tag, Rs.trim args) :: t6_commands α inside strict none none (L.toList.drop n)) = T) :
    let r := Id.run (forIn (m := Id) [0:Rs.loopFuel] (a, args) (fun (_ : ℕ) (s : ℤ × String) =>
      if ¬ Rs.endsWith (Rs.trimEnd s.2) (Rs.pChar '\\') = true then pure (ForInStep.done (s.1, s.2))
      else if s.1 ≥ Int.ofNat L.size then pure (ForInStep.done (s.1, String.ofList s.2.toList.dropLast))
      else pure (ForInStep.yield (s.1 + 1, (String.ofList s.2.toList.dropLast).push ' ' ++ Rs.trim (strip_comment (α := α) (Rs.idx L s.1))))))
    ∃ k : ℕ, r.1 = k ∧ n ≤ k ∧ k ≤ L.size ∧ t6_run D (D tag (Rs.trim r.2) S.1 S.2.1 S.2.2) (t6_commands α inside strict none none (L.toList.drop k)) = T := by
  dsimp only
  refine while_inv Rs.loopFuel _ _ (fun (s : ℤ × String) => ∃ k : ℕ, s.1 = k ∧ n ≤ k ∧ k ≤ L.size ∧
      t6_run D S (if t6_goes_on s.2 = true then t6_commands α inside strict none (some (tag, s.2)) (L.toList.drop k)
        else (tag, Rs.trim s.2) :: t6_commands α inside strict none none (L.toList.drop k)) = T)
    (fun (r : ℤ × String) => ∃ k : ℕ, r.1 = k ∧ n ≤ k ∧ k ≤ L.size ∧ t6_run D (D tag (Rs.trim r.2) S.1 S.2.1 S.2.2) (t6_commands α inside strict none none (L.toList.drop k)) = T)
    (fun s => L.size - s.1.toNat) ⟨n, ha, le_refl _, hn, h⟩ (by unfold Rs.loopFuel; omega) ?_
  rintro - ⟨a, w⟩ ⟨k, h1, h2, h3, h4⟩
  dsimp only at h1 h4 ⊢
  subst h1
  by_cases c : t6_goes_on w = true
  · rw [ite_eq_left c] at h4
    rw [ite_eq_right (show ¬ ¬ Rs.endsWith (Rs.trimEnd w) (Rs.pChar '\\') = true from not_not.2 c)]
    by_cases d : k < L.size
    · right
      rw [ite_eq_right (by simp; omega)]
      refine ⟨_, rfl, ⟨k + 1, by push_cast; rfl, by omega, by omega, ?_⟩, by simp; omega⟩
      rw [t6_drop L k d, t6_commands] at h4
      exact h4
    · left
      rw [ite_eq_left (by simp; omega)]
      refine ⟨_, rfl, k, rfl, h2, h3, ?_⟩
      have e : L.toList.drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [e] at h4 ⊢
      exact h4
  · rw [ite_eq_right c] at h4
    left
    rw [ite_eq_left (show ¬ Rs.endsWith (Rs.trimEnd w) (Rs.pChar '\\') = true from c)]
    exact ⟨_, rfl, k, rfl, h2, h3, h4⟩

/-- A test file under a million lines gives the counts and the notes of its commands run one after the other from the first state. `t6_commands` says which they are: nothing before a section or after its end, no line that is only a comment or blanks, a line of decoration only ends the command before it, a line that starts with no known tag goes on with the command before it, or is dropped when there is none, and in a strict section only a backslash at the end of a command makes it go on. -/
theorem t6_run_gie (text : String) (config : Config) (h : (Rs.lines text).size < 1000000) :
    run_gie (α := α) text config =
      (t6_run (dispatch (α := α)) (t6_start config, default, #[]) (t6_commands α false false none none (Rs.lines text).toList)).2 := by
  unfold run_gie
  dsimp only
  generalize Rs.lines text = L at h ⊢
  generalize (@dispatch α _) = D
  obtain ⟨T, hT⟩ : ∃ T, T = t6_run D (t6_start config, default, #[]) (t6_commands α false false none none L.toList) := ⟨_, rfl⟩
  rw [← hT]
  refine t6_id_bind _ _ (fun (s : Counts × Array String × OpState α × ℤ × Bool × Bool × Option (String × String)) => t6_run D (s.2.2.1, s.1, s.2.1) (t6_flush s.2.2.2.2.2.2) = T)
    (fun r => r = T.2) ?_ ?_
  · refine while_inv Rs.loopFuel _ _
      (fun (s : Counts × Array String × OpState α × ℤ × Bool × Bool × Option (String × String)) => ∃ n : ℕ, s.2.2.2.1 = n ∧ n ≤ L.size ∧
        t6_run D (s.2.2.1, s.1, s.2.1) (t6_commands α s.2.2.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.2 none (L.toList.drop n)) = T)
      (fun (s : Counts × Array String × OpState α × ℤ × Bool × Bool × Option (String × String)) => t6_run D (s.2.2.1, s.1, s.2.1) (t6_flush s.2.2.2.2.2.2) = T)
      (fun s => L.size - s.2.2.2.1.toNat) ⟨0, rfl, by omega, hT.symm⟩ (by unfold Rs.loopFuel; simp; omega) ?_
    rintro - ⟨cs, ns, st, at', strict, inside, pending⟩ ⟨n, h1, h2, h3⟩
    dsimp only at h1 h3 ⊢
    subst h1
    by_cases hn : n < L.size
    swap
    · left
      rw [ite_eq_left (by simp; omega)]
      have e : L.toList.drop n = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [e, t6_commands] at h3
      exact ⟨_, rfl, h3⟩
    rw [ite_eq_right (by simp; omega)]
    rw [t6_drop L n hn, t6_commands] at h3
    have ms : ∀ k : ℕ, n < k → L.size - ((k : ℤ)).toNat < L.size - ((n : ℤ)).toNat := by intro k hk; simp; omega
    generalize Rs.trim (strip_comment (α := α) (Rs.idx L n)) = line at h3 ⊢
    right
    by_cases c1 : Rs.startsWith line (Rs.pStr "<gie-strict>") = true
    · rw [ite_eq_left c1] at h3 ⊢
      cases pending with
      | none => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
      | some p => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
    rw [ite_eq_right c1] at h3 ⊢
    by_cases c2 : (Rs.startsWith line (Rs.pStr "</gie-strict>") = true ∨ Rs.startsWith line (Rs.pStr "</gie>") = true) ∨ Rs.startsWith line (Rs.pStr "<gie>") = true
    · rw [ite_eq_left c2] at h3 ⊢
      cases pending with
      | none => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
      | some p => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
    rw [ite_eq_right c2] at h3 ⊢
    by_cases c3 : ¬ inside = true
    · rw [ite_eq_left c3] at h3 ⊢
      exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
    rw [ite_eq_right c3] at h3 ⊢
    by_cases c4 : line.isEmpty = true
    · rw [ite_eq_left c4] at h3 ⊢
      exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
    rw [ite_eq_right c4] at h3 ⊢
    by_cases c5 : decorative (α := α) line = true
    · rw [ite_eq_left c5] at h3 ⊢
      cases pending with
      | none => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
      | some p => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
    rw [ite_eq_right c5] at h3 ⊢
    generalize split_tag (α := α) line = q at h3 ⊢
    obtain ⟨tag, args⟩ := q
    dsimp only at h3 ⊢
    by_cases c6 : tag.isEmpty = true
    · rw [ite_eq_left c6] at h3 ⊢
      cases pending with
      | none => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
      | some p => exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
    rw [ite_eq_right c6] at h3 ⊢
    by_cases c7 : strict = true
    · rw [ite_eq_left c7] at h3
      rw [t6_run_app] at h3
      cases pending with
      | none =>
        obtain ⟨k, k1, k2, k3, k4⟩ := t6_inner D L h inside strict _ T tag ((n : ℤ) + 1) (n + 1) (by push_cast; rfl) (by omega) args h3
        dsimp only
        rw [ite_eq_left c7]
        exact ⟨_, rfl, ⟨k, k1, k3, k4⟩, by have := ms k (by omega); rw [← k1] at this; exact this⟩
      | some p =>
        obtain ⟨k, k1, k2, k3, k4⟩ := t6_inner D L h inside strict _ T tag ((n : ℤ) + 1) (n + 1) (by push_cast; rfl) (by omega) args h3
        dsimp only
        rw [ite_eq_left c7]
        exact ⟨_, rfl, ⟨k, k1, k3, k4⟩, by have := ms k (by omega); rw [← k1] at this; exact this⟩
    · rw [ite_eq_right c7] at h3
      cases pending with
      | none => dsimp only; rw [ite_eq_right c7]; exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
      | some p => dsimp only; rw [ite_eq_right c7]; exact ⟨_, rfl, ⟨n + 1, by push_cast; rfl, by omega, h3⟩, ms (n + 1) (by omega)⟩
  · rintro ⟨a, b, c, d, e, f, g⟩ hx
    cases g <;> (rw [← hx]; rfl)

/-- The tests counted, whatever their result. -/
def t6_total (c : Counts) : ℤ := c.passed + c.failed + c.skipped

theorem t6_expect_total (args : String) (s : OpState α) (c : Counts) (n : Array String) : t6_total (score_expect args s c n).1 = t6_total c + 1 := by
  unfold score_expect
  simp only [id_run, id_pure]
  repeat' split
  all_goals (simp only [t6_total]; ring)

theorem t6_roundtrip_total (args : String) (s : OpState α) (c : Counts) (n : Array String) : t6_total (score_roundtrip args s c n).1 = t6_total c + 1 := by
  unfold score_roundtrip
  simp only [id_run, id_pure, id_bind]
  split
  case h_2 => rw [ite_eq_left (.inr (by decide))]; simp only [t6_total]; ring
  split
  · simp only [t6_total]; ring
  split
  case h_2 => simp only [t6_total]; ring
  split
  case h_2 => simp only [t6_total]; ring
  generalize hr : (forIn (Rs.rangeI 0 _) ((none, c, _) : Option (Counts × Array String) × Counts × Gen.engine.Coord α) _ : Id (Option (Counts × Array String) × Counts × Gen.engine.Coord α)) = r
  have key : (r.1 = none ∧ r.2.1 = c) ∨ r.1 = some ({ passed := c.passed, failed := c.failed + 1, skipped := c.skipped }, n) := by
    rw [← hr]
    refine array_inv _ _ _ (fun _ (s : Option (Counts × Array String) × Counts × Gen.engine.Coord α) => s.1 = none ∧ s.2.1 = c)
      (fun (s : Option (Counts × Array String) × Counts × Gen.engine.Coord α) => (s.1 = none ∧ s.2.1 = c) ∨ s.1 = some ({ passed := c.passed, failed := c.failed + 1, skipped := c.skipped }, n))
      ⟨rfl, rfl⟩ (fun _ h => .inl h) ?_
    rintro i hi s ⟨h1, h2⟩
    split
    · split
      · right; exact ⟨_, rfl, rfl, h2⟩
      · left; exact ⟨_, rfl, .inr (by rw [h2])⟩
    · left; exact ⟨_, rfl, .inr (by rw [h2])⟩
  clear hr
  rcases key with ⟨h1, h2⟩ | h1
  · rw [h1, h2]
    dsimp only
    repeat' split
    all_goals (simp only [t6_total]; ring)
  · rw [h1]; simp only [t6_total]; ring

/-- The command is one that is counted. -/
def t6_counted (command : String × String) : Bool := decide (command.1 = "expect" ∨ command.1 = "roundtrip")

section
attribute [local irreducible] open_crs grid_present score_expect score_roundtrip scaled_tolerance Gen.engine.Operation.create Gen.engine.parse_gie_coord

theorem t6_dispatch_total (tag args : String) (s : OpState α) (c : Counts) (n : Array String) :
    t6_total (dispatch tag args s c n).2.1 = t6_total c + if t6_counted (tag, args) = true then 1 else 0 := by
  by_cases h1 : tag = "expect"
  · subst h1
    rw [ite_eq_left (by simp [t6_counted])]
    unfold dispatch
    exact t6_expect_total args s c n
  by_cases h2 : tag = "roundtrip"
  · subst h2
    rw [ite_eq_left (by simp [t6_counted])]
    unfold dispatch
    exact t6_roundtrip_total args s c n
  rw [ite_eq_right (by simp [t6_counted, h1, h2])]
  have : (dispatch tag args s c n).2.1 = c := by
    unfold dispatch
    simp only [id_run, id_pure]
    split
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | rfl
      | (split <;> rfl)
  rw [this, add_zero]
end

/-- Under a million lines, the tests passed, failed and skipped are together as many as the `expect` and the `roundtrip` commands of the file: each one is counted once, and nothing else is. -/
theorem t6_run_gie_counts (text : String) (config : Config) (h : (Rs.lines text).size < 1000000) :
    t6_total (run_gie (α := α) text config).1 = (((t6_commands α false false none none (Rs.lines text).toList).filter t6_counted).length : ℤ) := by
  rw [t6_run_gie text config h]
  have key : ∀ (l : List (String × String)) (s : OpState α × Counts × Array String), t6_total (t6_run (dispatch (α := α)) s l).2.1 = t6_total s.2.1 + ((l.filter t6_counted).length : ℤ) := by
    intro l
    induction l with
    | nil => intro s; simp [t6_run]
    | cons a l ih =>
      intro s
      show t6_total (t6_run (dispatch (α := α)) (dispatch a.1 a.2 s.1 s.2.1 s.2.2) l).2.1 = _
      rw [ih, t6_dispatch_total, List.filter_cons]
      by_cases q : t6_counted a = true
      · rw [ite_eq_left q, ite_eq_left q, List.length_cons]; push_cast; ring
      · rw [ite_eq_right q, ite_eq_right q, add_zero]
  show t6_total (t6_run (dispatch (α := α)) _ _).2.1 = _
  rw [key]
  show (0 : ℤ) + 0 + 0 + _ = _
  simp

end ProjModel.T6GieFile
