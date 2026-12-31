import ProjProofs.Core.W2GpuBench
import ProjModel.Gen.bin.bench_main.s22

/-! # The benches on a graphics card -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W3Gpu

open LotC W2Clock

variable {α : Type} [Num α]

section bench
open Gen.bin.bench_main

/-- The points of a pair of systems. -/
def w3_points (α : Type) [Num α] (pair : String × String × String) : Array (α × α) :=
  if pair.2.1 = "EPSG:2154" then (facade_inputs (α := α)).2 else (facade_inputs (α := α)).1

/-- The card converts all the points of the pair: none goes back to the processor, and no error. -/
def w3_covered (α : Type) [Num α] (gpu : Gen.gpu.device.GpuContext) (pair : String × String × String) : Bool :=
  match Gen.proj.Proj.convert_array_gpu (α := α) ((Gen.proj.Proj.new_known_crs (α := α) pair.2.1 pair.2.2 none).toOption.getD default) (w3_points α pair) gpu with
  | .ok ((_, report), _) => decide (report.cpu_points = 0)
  | .error _ => false

/-- A walk that adds one row for each `x` that `g` keeps, under the name of `x`. -/
theorem w3_added {P : Type} (g : P → Bool) (name : P → String) (a : Array P) (s : Gen.outside.Clock × Array (String × α))
    (f : P → Gen.outside.Clock × Array (String × α) → Id (ForInStep (Gen.outside.Clock × Array (String × α))))
    (h1 : ∀ x s, g x = false → f x s = .yield s) (h2 : ∀ x s, g x = true → ∃ t c, f x s = .yield (c, s.2.push (name x, t))) :
    (Id.run (forIn a s f)).2.toList.map Prod.fst = s.2.toList.map Prod.fst ++ (a.toList.filter g).map name := by
  rw [← Array.forIn_toList]
  induction a.toList generalizing s with
  | nil => simp
  | cons x l ih =>
    rw [List.forIn_cons]
    cases q : g x with
    | false =>
      rw [h1 x s q]
      refine (ih _).trans ?_
      rw [List.filter_cons_of_neg (by simp [q])]
    | true =>
      obtain ⟨t, c, e⟩ := h2 x s q
      rw [e]
      refine (ih _).trans ?_
      rw [List.filter_cons_of_pos q]
      simp

/-- What the context of the bench is asked: every array goes to the card, however short. -/
def w3_options (α : Type) [Num α] : Gen.gpu.device.GpuOptions :=
  Gen.gpu.device.GpuOptions.with_min_points (α := α) (Gen.gpu.device.GpuOptions.default' (α := α)) 0

/-- Without a card there is no row, one line says why, and the clock is not read. With one, the rows are those of the pairs that the card converts whole, in
the order of the list; a pair of which one point goes to the processor has none, so that no time of the processor stands for one of the card. -/
theorem w3_gpu_cases (clock : Gen.outside.Clock) (err : Gen.outside.Sink) :
    (∀ e, Gen.gpu.device.GpuContext.with_options (α := α) (w3_options α) = .error e →
      ∃ why, gpu_cases (α := α) clock err = (#[], clock, err.print (α := α) ("gpu cases skipped: " ++ why ++ "\n"))) ∧
    (∀ gpu, Gen.gpu.device.GpuContext.with_options (α := α) (w3_options α) = .ok gpu →
      ∃ rows after card, gpu_cases (α := α) clock err = (rows, after, err.print (α := α) ("gpu cases on " ++ card ++ "\n")) ∧
        rows.toList.map Prod.fst = ((FACADE_PAIRS (α := α)).toList.filter (w3_covered α gpu)).map fun p =>
          Rs.replace p.1 (Rs.pStr "facade_convert") "gpu_convert_array") := by
  constructor
  · intro e he
    unfold w3_options at he
    unfold gpu_cases
    simp only [he]
    exact ⟨_, rfl⟩
  · intro gpu hg
    unfold w3_options at hg
    unfold gpu_cases
    simp only [hg, id_run, id_pure]
    refine ⟨_, _, _, rfl, ?_⟩
    refine (w3_added (w3_covered α gpu) (fun p => Rs.replace p.1 (Rs.pStr "facade_convert") "gpu_convert_array") _ (clock, #[]) _ ?_ ?_).trans (by simp)
    · intro x s q
      unfold w3_covered w3_points at q
      cases e : Gen.proj.Proj.convert_array_gpu (α := α) ((Gen.proj.Proj.new_known_crs (α := α) x.2.1 x.2.2 none).toOption.getD default)
        (if x.2.1 = "EPSG:2154" then (facade_inputs (α := α)).2 else (facade_inputs (α := α)).1) gpu with
      | error _ => rfl
      | ok r =>
        obtain ⟨⟨u, report⟩, image⟩ := r
        rw [e] at q
        dsimp only at q ⊢
        simp only [Except.map, Except.toOption, Option.map_some, Option.getD_some, q, Bool.false_eq_true, not_false_eq_true, ite_true]
    · intro x s q
      unfold w3_covered w3_points at q
      cases e : Gen.proj.Proj.convert_array_gpu (α := α) ((Gen.proj.Proj.new_known_crs (α := α) x.2.1 x.2.2 none).toOption.getD default)
        (if x.2.1 = "EPSG:2154" then (facade_inputs (α := α)).2 else (facade_inputs (α := α)).1) gpu with
      | error _ => rw [e] at q; cases q
      | ok r =>
        obtain ⟨⟨u, report⟩, image⟩ := r
        rw [e] at q
        dsimp only at q ⊢
        simp only [Except.map, Except.toOption, Option.map_some, Option.getD_some, q, not_true, ite_false]
        exact ⟨_, _, rfl⟩
end bench

section report
open Gen.bin.gpu_bench_main

/-- The contexts the report compares: the one of pairs of 32-bit floats first, then the one of 64-bit floats, each when the card can make it. -/
def w3_contexts (α : Type) [Num α] : List Gen.gpu.device.GpuContext :=
  [Gen.gpu.device.Precision.DoubleFloat, .Float64].filterMap fun precision =>
    (Gen.gpu.device.GpuContext.with_options (α := α) (Gen.gpu.device.GpuOptions.with_min_points (α := α)
      (Gen.gpu.device.GpuOptions.with_precision (α := α) (Gen.gpu.device.GpuOptions.default' (α := α)) precision) 0)).toOption

/-- A walk of which each step takes the part `g` of the state from one value to the next. -/
theorem w3_part {P S T : Type} (g : S → T) (step : T → P → T) (a : Array P) (s : S) (f : P → S → Id (ForInStep S))
    (h : ∀ x s, ∃ s', f x s = .yield s' ∧ g s' = step (g s) x) : g (Id.run (forIn a s f)) = a.toList.foldl step (g s) := by
  rw [← Array.forIn_toList]
  induction a.toList generalizing s with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨s', e, k⟩ := h x s
    rw [List.forIn_cons, e, List.foldl_cons, ← k]
    exact ih s'

/-- The names of a card in the report. -/
theorem w3_describe (gpu : Gen.gpu.device.GpuContext) :
    describe (α := α) gpu = gpu.adapter_name (α := α) ++ " (" ++ gpu.backend' (α := α) ++ "), " ++
      (match gpu.precision (α := α) with | .Float64 => "Float64" | .DoubleFloat => "DoubleFloat") ++ ", " ++
      (match gpu.transfer (α := α) with | .Mapped => "Mapped" | .Staged => "Staged") ++ ", " ++
      toString (gpu.chunk_points' (α := α)) ++ " points per dispatch, " ++ toString (gpu.threads (α := α)) ++ " threads" := rfl

theorem w3_lines {P : Type} (line : P → String) (a : Array P) (s : String) :
    Id.run (forIn a s fun x s => (ForInStep.yield (s ++ line x) : Id _)) = s ++ String.join (a.toList.map line) := by
  rw [← Array.forIn_toList]
  induction a.toList generalizing s with
  | nil => simp
  | cons x l ih => rw [List.forIn_cons]; refine (ih _).trans ?_; simp [String.append_assoc]

theorem w3_either {β : Type} (P : β → Prop) {c : Prop} [Decidable c] {a b : β} (h1 : P a) (h2 : P b) : P (if c then a else b) := by
  split
  · exact h1
  · exact h2

private theorem w3_bind {A B : Type} (x : Id A) (f : A → Id B) : x >>= f = f x := rfl

private theorem w3_tail {s t : String} (h : s = t) (a b c d e f g i j k : String) :
    s ++ "\n" ++ a ++ b ++ c ++ d ++ e ++ f ++ g ++ i ++ j ++ k = t ++ "\n" ++ (a ++ b ++ c ++ d ++ e ++ f ++ g ++ i ++ j ++ k) := by
  subst h; simp only [String.append_assoc]

private theorem w3_two {A B : Type} {v : A × B} {p : String → String → A} {b : B} (w : String) (h1 : ∃ t, v.1 = p w t) (h2 : v.2 = b) :
    ∃ w t, v = (p w t, b) := by
  obtain ⟨t, h1⟩ := h1
  exact ⟨w, t, Prod.ext h1 h2⟩

/-- The report goes out in one piece. Without a card it says that there is nothing to measure, and nothing else is written. With one it names each context
that could be made, in the order of `w3_contexts`, before its tables, and the label of each case goes to the error stream, in the order of the list. -/
theorem w3_main (out err : Gen.outside.Sink) : ∃ lost : String,
    (w3_contexts α = [] → main (α := α) out err =
      (out.print (α := α) ("# proj-rs GPU benchmark\n\n" ++ lost ++ "\nNo GPU context could be made: nothing to measure.\n"), err)) ∧
    (w3_contexts α ≠ [] → ∃ warning tables : String, main (α := α) out err =
      (out.print (α := α) ("# proj-rs GPU benchmark\n\n" ++ lost ++ warning ++
          String.join ((w3_contexts α).map fun gpu => "- " ++ describe (α := α) gpu ++ "\n") ++ "\n" ++ tables),
        (CASES (α := α)).toList.foldl (fun sink case => sink.print (α := α) (case.label ++ "\n")) err)) := by
  unfold main
  simp only [id_run, id_pure]
  generalize hx : (forIn #[Gen.gpu.device.Precision.DoubleFloat, Gen.gpu.device.Precision.Float64] ("" ++ "# proj-rs GPU benchmark\n\n", (#[] : Array Gen.gpu.device.GpuContext)) _ : Id _) = x
  obtain ⟨lost, hl⟩ : ∃ lost, x = ("# proj-rs GPU benchmark\n\n" ++ lost, (w3_contexts α).toArray) := by
    rw [← hx]
    unfold w3_contexts
    simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, List.filterMap_cons, List.filterMap_nil]
    cases Gen.gpu.device.GpuContext.with_options (α := α) (Gen.gpu.device.GpuOptions.with_min_points (α := α)
      (Gen.gpu.device.GpuOptions.with_precision (α := α) (Gen.gpu.device.GpuOptions.default' (α := α)) .DoubleFloat) 0) <;>
    cases Gen.gpu.device.GpuContext.with_options (α := α) (Gen.gpu.device.GpuOptions.with_min_points (α := α)
      (Gen.gpu.device.GpuOptions.with_precision (α := α) (Gen.gpu.device.GpuOptions.default' (α := α)) .Float64) 0)
    · exact ⟨_, Prod.ext (String.append_assoc ..) rfl⟩
    · exact ⟨_, Prod.ext rfl rfl⟩
    · exact ⟨_, Prod.ext rfl rfl⟩
    · exact ⟨"", Prod.ext (by simp; rfl) rfl⟩
  subst hl
  clear hx
  refine ⟨lost, ?_, ?_⟩
  · intro h
    rw [h]
    rfl
  · intro h
    obtain ⟨first, rest, e⟩ := List.exists_cons_of_ne_nil h
    rw [e]
    refine w3_either (fun v => ∃ warning tables : String, v = (out.print (α := α) ("# proj-rs GPU benchmark\n\n" ++ lost ++ warning ++
          String.join ((first :: rest).map fun gpu => "- " ++ describe (α := α) gpu ++ "\n") ++ "\n" ++ tables),
        (CASES (α := α)).toList.foldl (fun sink case => sink.print (α := α) (case.label ++ "\n")) err)) ?_ ?_
    · refine w3_two (p := fun warning tables => out.print (α := α) ("# proj-rs GPU benchmark\n\n" ++ lost ++ warning ++
          String.join ((first :: rest).map fun gpu => "- " ++ describe (α := α) gpu ++ "\n") ++ "\n" ++ tables))
        "\n> **Software adapter**: accuracy is valid, the times say nothing about a GPU.\n\n" ⟨_, congrArg (out.print (α := α))
          (w3_tail (w3_lines (fun gpu => "- " ++ describe (α := α) gpu ++ "\n") (first :: rest).toArray _) _ _ _ _ _ _ _ _ _ _)⟩ ?_
      simp only [w3_bind]
      refine w3_part (S := Gen.outside.Sink × Gen.outside.Clock × String × String × String) Prod.fst
        (fun (sink : Gen.outside.Sink) (case : Case α) => sink.print (α := α) (case.label ++ "\n")) (CASES (α := α)) _ _ ?_
      intro x s
      exact ⟨_, rfl, rfl⟩
    · refine w3_two (p := fun warning tables => out.print (α := α) ("# proj-rs GPU benchmark\n\n" ++ lost ++ warning ++
          String.join ((first :: rest).map fun gpu => "- " ++ describe (α := α) gpu ++ "\n") ++ "\n" ++ tables))
        "" ⟨_, congrArg (out.print (α := α))
          (w3_tail ((w3_lines (fun gpu => "- " ++ describe (α := α) gpu ++ "\n") (first :: rest).toArray ("# proj-rs GPU benchmark\n\n" ++ lost)).trans
            (by rw [String.append_empty])) _ _ _ _ _ _ _ _ _ _)⟩ ?_
      simp only [w3_bind]
      refine w3_part (S := Gen.outside.Sink × Gen.outside.Clock × String × String × String) Prod.fst
        (fun (sink : Gen.outside.Sink) (case : Case α) => sink.print (α := α) (case.label ++ "\n")) (CASES (α := α)) _ _ ?_
      intro x s
      exact ⟨_, rfl, rfl⟩
end report

end ProjModel.W3Gpu
