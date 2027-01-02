import ProjProofs.Core.W2Bench
import ProjProofs.Core.W2Billion
import ProjProofs.Core.W2Compare
import ProjModel.Gen.bin.bench_main.s22

/-! # The bench as a whole: the one line it writes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Main

open LotC W2Clock Gen.bin.bench_main

variable {α : Type} [Num α]

/-- One row for each time. -/
def w2_row (c : String × α) : String := "{\"name\":\"" ++ c.1 ++ "\",\"ns_per_point\":" ++ Num.fixed 6 c.2 ++ "}"

/-- One row for each time of the C library, with how many times ours it is; ours is the case of the same name. Rust panics when there is none. -/
def w2_ratio (cases : Array (String × α)) (r : String × α) : String :=
  "{\"name\":\"" ++ r.1 ++ "\",\"libproj_ratio\":" ++
    Num.fixed 6 ((((cases.find? fun c => decide (c.1 = r.1)).map fun c => c.2).getD default) / r.2) ++ ",\"libproj_ns\":" ++ Num.fixed 6 r.2 ++ "}"

theorem w2_commas {β : Type} (g : β → String) (full : ∀ x, (g x).isEmpty = false) (a : Array β) (f : β → String → Id (ForInStep String))
    (hf : ∀ x s, f x s = .yield (s ++ ((if s.isEmpty = true then "" else ",") ++ g x))) :
    Id.run (forIn a "" f) = ",".intercalate (a.toList.map g) := by
  have more : ∀ (l : List β) (s : String), s.isEmpty = false → Id.run (forIn l s f) = l.foldl (fun s x => s ++ "," ++ g x) s := by
    intro l
    induction l with
    | nil => intro s h; rfl
    | cons x l ih =>
      intro s h
      rw [List.forIn_cons, hf, List.foldl_cons]
      show Id.run (forIn l _ f) = _
      rw [h, ite_eq_right Bool.false_ne_true, ← String.append_assoc]
      refine ih _ ?_
      rw [← Bool.not_eq_true, String.isEmpty_iff] at h ⊢
      intro e
      exact h (by have := congrArg String.toList e; simp at this)
  rw [← Array.forIn_toList]
  cases a.toList with
  | nil => rfl
  | cons x l =>
    rw [List.forIn_cons, hf]
    show Id.run (forIn l ("" ++ ((if ("" : String).isEmpty = true then "" else ",") ++ g x)) f) = _
    rw [show ("" : String).isEmpty = true from rfl, ite_eq_left rfl, String.empty_append, String.empty_append, more l _ (full x)]
    have go : ∀ (l : List β) (acc : String), l.foldl (fun s x => s ++ "," ++ g x) acc = ",".intercalate (acc :: l.map g) := by
      intro l
      induction l with
      | nil => intro acc; exact String.intercalate_singleton.symm
      | cons y l ih =>
        intro acc
        refine (ih _).trans ?_
        rw [String.intercalate_cons_append, List.map_cons, String.intercalate_cons_cons]
    exact go l _

theorem w2_names {β : Type} (h : β → List String) (l : List β) (f : Nat → β → List (String × α)) (hf : ∀ i b, (f i b).map Prod.fst = h b) :
    (l.mapIdx f).flatten.map Prod.fst = l.flatMap h := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih => rw [List.mapIdx_cons, List.flatten_cons, List.map_append, hf, ih _ fun i b => hf (i + 1) b, List.flatMap_cons]

theorem w2_names_one {β : Type} (h : β → String) (l : List β) (f : Nat → β → String × α) (hf : ∀ i b, (f i b).1 = h b) :
    (l.mapIdx f).map Prod.fst = l.map h := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih => rw [List.mapIdx_cons, List.map_cons, hf, ih _ fun i b => hf (i + 1) b, List.map_cons]

/-- The number that the list of the passing tests of `gie` gives on its line `network `; 0 when it has no such line, or no number there. -/
def w2_passes (α : Type) [Num α] : String :=
  ((Option.map (fun count => Rs.trim count) ((Rs.lines (GIE_PASSES (α := α))).findSome? fun line => Rs.stripPrefix line (Rs.pStr "network "))).filter
    fun count => (!count.isEmpty) && (Rs.bytes count).all fun byte => Rs.isDigit byte).getD "0"

/-- The line of the bench. -/
def w2_line (cases ratios : Array (String × α)) : String :=
  "{\"impl\":\"proj-rs\",\"version\":\"" ++ Gen.root.VERSION (α := α) ++ "\",\"simd_build\":" ++ toString (decide (Gen.root.batch_path (α := α) ≠ "portable")) ++
    ",\"batch_path\":\"" ++ Gen.root.batch_path (α := α) ++
    "\",\"passes\":" ++ w2_passes α ++ ",\"n\":" ++ toString (N (α := α)) ++ ",\"libproj\":[" ++ ",".intercalate (ratios.toList.map (w2_ratio cases)) ++
    "],\"cases\":[" ++ ",".intercalate (cases.toList.map w2_row) ++ "]}\n"

theorem w2_loop {A C : Type} (Q : C → Prop) (x : Id A) (k : A → Id C) (R : A → Prop) (hr : R (Id.run x)) (h : ∀ a, R a → Q (Id.run (k a))) :
    Q (Id.run (x >>= k)) := h _ hr

/-- A walk that adds one time for each row, under the name of the row. -/
theorem w2_added {P O : Type} (a : Array (String × P)) (s : Gen.outside.Clock × Array (String × α) × O)
    (f : String × P → Gen.outside.Clock × Array (String × α) × O → Id (ForInStep (Gen.outside.Clock × Array (String × α) × O)))
    (hf : ∀ x s, ∃ c t o, f x s = .yield (c, s.2.1.push (x.1, t), o)) :
    (Id.run (forIn a s f)).2.1.toList.map Prod.fst = s.2.1.toList.map Prod.fst ++ a.toList.map Prod.fst := by
  rw [← Array.forIn_toList]
  induction a.toList generalizing s with
  | nil => simp
  | cons x l ih =>
    obtain ⟨c, t, o, e⟩ := hf x s
    rw [List.forIn_cons, e]
    refine (ih _).trans ?_
    simp

theorem w2_row_full (c : String × α) : (w2_row c).isEmpty = false := by
  rw [← Bool.not_eq_true, String.isEmpty_iff]
  intro e
  have := congrArg String.toList e
  simp [w2_row] at this

theorem w2_ratio_full (cases : Array (String × α)) (c : String × α) : (w2_ratio cases c).isEmpty = false := by
  rw [← Bool.not_eq_true, String.isEmpty_iff]
  intro e
  have := congrArg String.toList e
  simp [w2_ratio] at this

theorem w2_catalogue_names (clock after : Gen.outside.Clock) (rows : Array (String × α)) (e : catalogue_cases (α := α) clock = (rows, after)) :
    rows.toList.map Prod.fst = (Gen.ported.PORTED (α := α)).toList.map (fun name => "op_" ++ name) := by
  rw [W2Bench.w2_catalogue] at e
  generalize Gen.ported.PORTED (α := α) = names at e ⊢
  rw [← (Prod.mk.inj e).1, List.toList_toArray]
  exact w2_names_one (fun name => "op_" ++ name) _ _ fun i b => rfl

theorem w2_facade_names (clock after : Gen.outside.Clock) (rows : Array (String × α)) (e : facade_cases (α := α) clock = (rows, after)) :
    rows.toList.map Prod.fst = (FACADE_PAIRS (α := α)).toList.flatMap fun p => [p.1, Rs.replace p.1 (Rs.pStr "convert") "convert_array"] := by
  rw [W2Bench.w2_facade] at e
  generalize FACADE_PAIRS (α := α) = pairs at e ⊢
  rw [← (Prod.mk.inj e).1, List.toList_toArray]
  exact w2_names (fun p : String × String × String => [p.1, Rs.replace p.1 (Rs.pStr "convert") "convert_array"]) _ _ fun i b => rfl

/-- What the program leaves when it is not asked for the billion. -/
def w2_left (α : Type) [Num α] (out : Gen.outside.Sink) (r : Gen.outside.Sink × Gen.outside.Sink) : Prop :=
    ∃ cases ratios gpu : Array (String × α), ∃ after,
      r = (out.print (α := α) (w2_line cases ratios), after) ∧ (Rs.World.linkedLibproj = false → ratios = #[]) ∧
      cases.toList.map Prod.fst = ["utm31_forward", "utm31_inverse", "lambert93_forward", "lambert93_inverse", "webmerc_forward", "webmerc_inverse",
        "utm31_batch_center", "utm31_batch_edge", "lambert93_batch", "utm31_inverse_batch", "lambert93_inverse_batch", "webmerc_batch", "webmerc_inverse_batch",
        "helmert7_apply"] ++ (Gen.ported.PORTED (α := α)).toList.map (fun name => "op_" ++ name) ++
        (FACADE_PAIRS (α := α)).toList.flatMap (fun p => [p.1, Rs.replace p.1 (Rs.pStr "convert") "convert_array"]) ++ gpu.toList.map Prod.fst

/-- The program writes one line on its output and nothing before it: the version, the vector unit, the tests that pass, the rows of the C library beside
ours, and one row for each case, in this order. Without the C library it has no row. -/
theorem w2_main (out err : Gen.outside.Sink) (h : Rs.getO (Gen.outside.arguments (α := α)) 1 ≠ some "--billion") :
    w2_left α out (main (α := α) out err) := by
  rw [main.eq_1]
  generalize e : w2_left α out = Q
  extract_lets out1 err1 clock
  rw [ite_eq_right (by intro q; apply h; cases e : Rs.getO (Gen.outside.arguments (α := α)) 1 with
    | none => rw [e] at q; cases q
    | some v => rw [e] at q; exact q)]
  split
  rename_i c1 r1 e1
  extract_lets clock1 cases1
  split
  rename_i c2 r2 e2
  extract_lets clock2 cases2
  split
  rename_i c3 r3 e3
  extract_lets clock3 cases3
  have n3 : cases3.toList.map Prod.fst = ["utm31_forward", "utm31_inverse", "lambert93_forward", "lambert93_inverse", "webmerc_forward", "webmerc_inverse"] := by
    rw [w2_scalar_pair] at e1 e2 e3
    have h1 := (Prod.mk.inj e1).2
    have h2 := (Prod.mk.inj e2).2
    have h3 := (Prod.mk.inj e3).2
    show r3.toList.map Prod.fst = _
    rw [← h3, Array.toList_append, List.map_append, show cases2 = r2 from rfl, ← h2, Array.toList_append, List.map_append, show cases1 = r1 from rfl, ← h1,
      Array.toList_append, List.map_append]
    rfl
  clear_value cases3 clock3
  refine w2_loop Q _ _ (fun s => s.2.1.toList.map Prod.fst = ["utm31_forward", "utm31_inverse", "lambert93_forward", "lambert93_inverse", "webmerc_forward", "webmerc_inverse",
      "utm31_batch_center", "utm31_batch_edge", "lambert93_batch"]) ?_ ?_
  · refine (w2_added _ _ _ ?_).trans ?_
    · rintro ⟨n, b, p⟩ ⟨c, cs, o⟩
      rcases h : time_batch (α := α) c b p o with ⟨⟨t, after⟩, c'⟩
      exact ⟨c', t, after, by dsimp only; rw [h]; rfl⟩
    · dsimp only
      rw [n3]; rfl
  intro s4 n4
  extract_lets clock4 rest4 cases4 out4
  replace n4 : cases4.toList.map Prod.fst = _ := n4
  clear_value cases4 clock4 out4
  refine w2_loop Q _ _ (fun s => s.2.1.toList.map Prod.fst = ["utm31_forward", "utm31_inverse", "lambert93_forward", "lambert93_inverse", "webmerc_forward", "webmerc_inverse",
      "utm31_batch_center", "utm31_batch_edge", "lambert93_batch", "utm31_inverse_batch", "lambert93_inverse_batch", "webmerc_batch", "webmerc_inverse_batch"]) ?_ ?_
  · refine (w2_added _ _ _ ?_).trans ?_
    · rintro ⟨n, b, p⟩ ⟨c, cs, o⟩
      rcases h : time_batch (α := α) c b p o with ⟨⟨t, after⟩, c'⟩
      exact ⟨c', t, after, by dsimp only; rw [h]; rfl⟩
    · dsimp only
      rw [n4]; rfl
  intro s5 n5
  extract_lets clock5 rest5 cases5 out5
  replace n5 : cases5.toList.map Prod.fst = _ := n5
  clear_value cases5 clock5 out5
  split
  rename_i t6 c6 e6
  extract_lets clock6 ns6 cases6
  have n6 : cases6.toList.map Prod.fst = ["utm31_forward", "utm31_inverse", "lambert93_forward", "lambert93_inverse", "webmerc_forward", "webmerc_inverse",
      "utm31_batch_center", "utm31_batch_edge", "lambert93_batch", "utm31_inverse_batch", "lambert93_inverse_batch", "webmerc_batch", "webmerc_inverse_batch"] ++ ["helmert7_apply"] := by
    show (cases5.push ("helmert7_apply", ns6)).toList.map Prod.fst = _
    rw [Array.toList_push, List.map_append, n5]
    rfl
  clear_value cases6 clock6
  split
  rename_i r7 c7 e7
  extract_lets clock7 cases7
  split
  rename_i r8 c8 e8
  extract_lets clock8 cases8
  split
  rename_i r9 c9 err9 e9
  extract_lets clock9 err2 cases9
  have n9 : cases9.toList.map Prod.fst = cases6.toList.map Prod.fst ++ r7.toList.map Prod.fst ++ r8.toList.map Prod.fst ++ r9.toList.map Prod.fst := by
    show (cases6 ++ r7 ++ r8 ++ r9).toList.map Prod.fst = _
    simp only [Array.toList_append, List.map_append]
  rw [n6, w2_catalogue_names _ _ _ e7, w2_facade_names _ _ _ e8] at n9
  clear_value cases9
  split
  rename_i r10 err10 e10
  extract_lets err3 ratios
  refine w2_loop Q _ _ (fun s => s = ",".intercalate (cases9.toList.map w2_row)) ?_ ?_
  · refine w2_commas w2_row w2_row_full cases9 _ ?_
    intro x s
    dsimp only
    simp only [w2_row, String.append_assoc]
    rfl
  intro s11 n11
  extract_lets rows
  refine w2_loop Q _ _ (fun s => s = ",".intercalate (ratios.toList.map (w2_ratio cases9))) ?_ ?_
  · refine w2_commas (w2_ratio cases9) (w2_ratio_full cases9) ratios _ ?_
    intro x s
    dsimp only
    simp only [w2_ratio, String.append_assoc]
    rfl
  intro s12 n12
  extract_lets ratio_rows line out2
  rw [← e]
  refine ⟨cases9, ratios, r9, err3, ?_, ?_, n9⟩
  · show (out2, err3) = _
    refine Prod.ext ?_ rfl
    show out.print (α := α) _ = _
    refine congrArg (Gen.outside.Sink.print (α := α) out) ?_
    rw [show ratio_rows = _ from n12, show rows = _ from n11]
    unfold w2_line w2_passes
    rfl
  · intro none
    show libproj_ratios (α := α) _ ++ r10 = #[]
    rw [W2Compare.w2_facade, none, ite_eq_right Bool.false_ne_true] at e10
    rw [(W2Compare.w2_ratios _).2.1, none, ite_eq_right Bool.false_ne_true, ← (Prod.mk.inj e10).1]
    rfl

/-- The line of the billion: the points, the size of a pass, the two times of this library, and the two of the C library when it gives them. -/
def w2_billion_line (total chunk : Int) (ours : α × α) (theirs : Option (α × α)) : String :=
  "{\"points\":" ++ toString total ++ ",\"chunk\":" ++ toString chunk ++ ",\"pair\":\"EPSG:4326 to EPSG:2154\",\"convert_s\":" ++ Num.fixed 3 ours.1 ++
    ",\"convert_array_s\":" ++ Num.fixed 3 ours.2 ++
    (match theirs with | none => "" | some (point, array) => ",\"libproj_convert_s\":" ++ Num.fixed 3 point ++ ",\"libproj_convert_array_s\":" ++ Num.fixed 3 array) ++ "}\n"

/-- Asked for the billion, the program writes one line, on its output, and only that: the times of the C library are there when the program was built
beside it. -/
theorem w2_main_billion (out err : Gen.outside.Sink) (h : Rs.getO (Gen.outside.arguments (α := α)) 1 = some "--billion") :
    main (α := α) out err =
      (out.print (α := α) (w2_billion_line (billion.TOTAL (α := α)) (billion.CHUNK (α := α)) (billion.proj_rs (α := α) (Gen.outside.Clock.started (α := α))).1
        (if Gen.outside.linked_libproj (α := α) = true then (billion.libproj (α := α) err).1 else billion.libproj_without_libproj (α := α))),
        if Gen.outside.linked_libproj (α := α) = true then (billion.libproj (α := α) err).2 else err) := by
  rw [main.eq_1]
  generalize Gen.outside.arguments (α := α) = args at h ⊢
  generalize Gen.outside.linked_libproj (α := α) = linked
  generalize @billion.proj_rs α _ = ours
  generalize @billion.libproj α _ = theirs
  generalize billion.libproj_without_libproj (α := α) = none'
  generalize billion.TOTAL (α := α) = total
  generalize billion.CHUNK (α := α) = chunk
  generalize Gen.outside.Clock.started (α := α) = clock
  extract_lets out1 err1 clock1
  rw [ite_eq_left (by rw [h]; rfl)]
  clear h
  split
  rename_i t c e1
  rw [show ours clock = (t, c) from e1]
  extract_lets clock2
  split
  rename_i a b
  extract_lets jp
  cases linked with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    rcases none' with _ | ⟨x, y⟩ <;> rfl
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    split
    rename_i t5 e5 q5
    rw [show theirs err = (t5, e5) from q5]
    rcases t5 with _ | ⟨x, y⟩ <;> rfl

end ProjModel.W2Main
