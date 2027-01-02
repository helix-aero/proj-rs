import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s02

/-! # The parts of a deformation model, through their accessors: components, boxes, dates, tables of factors -/

namespace ProjModel.Gen.projections.models.defmodel.Q5Parts

open ProjModel ProjModel.Gen.projections.models ProjModel.Gen.projections.models.defmodel

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem q5_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

/-- **Each accessor of a component gives the field of the file under its own name**: the horizontal and the vertical uncertainty are not
swapped, the file of the grid is `filename`, its kind `type`, its checksum `md5_checksum`; its
displacement is said with the word of the file. -/
theorem q5_component_fields (value : json.Value α) (c : Component α) (h : Component.parse value = .ok c) :
    ∃ object model box time, json.Value.as_object (α := α) value = some object ∧
      opt_string object "description" = .ok (Component.description' c) ∧
      req_string object "displacement_type" = .ok (Component.displacement_type c) ∧
      Displacement.parse (α := α) (Component.displacement_type c) = .ok (Component.displacement' c) ∧
      req_string object "uncertainty_type" = .ok (Component.uncertainty_type' c) ∧
      opt_number object "horizontal_uncertainty" = .ok (Component.horizontal_uncertainty' c) ∧
      opt_number object "vertical_uncertainty" = .ok (Component.vertical_uncertainty' c) ∧
      req_object object "extent" = .ok box ∧ SpatialExtent.parse box = .ok (Component.extent' c) ∧
      req_object object "time_function" = .ok time ∧ TimeFunction.parse time = .ok (Component.time_function' c) ∧
      req_object object "spatial_model" = .ok model ∧
      req_string model "type" = .ok (SpatialModel.model_type' (α := α) (Component.spatial_model' c)) ∧
      req_string model "filename" = .ok (SpatialModel.filename' (α := α) (Component.spatial_model' c)) ∧
      opt_string model "md5_checksum" = .ok (SpatialModel.md5_checksum' (α := α) (Component.spatial_model' c)) := by
  unfold Component.parse at h
  obtain ⟨object, h1, h⟩ := q5_bind h
  obtain ⟨a, h2, h⟩ := q5_bind h
  obtain ⟨box, h3, h⟩ := q5_bind h
  obtain ⟨b, h4, h⟩ := q5_bind h
  obtain ⟨word, h5, h⟩ := q5_bind h
  obtain ⟨d, h6, h⟩ := q5_bind h
  obtain ⟨e, h7, h⟩ := q5_bind h
  obtain ⟨f, h8, h⟩ := q5_bind h
  obtain ⟨g, h9, h⟩ := q5_bind h
  obtain ⟨model, h10, h⟩ := q5_bind h
  obtain ⟨s, h11, h⟩ := q5_bind h
  obtain ⟨time, h12, h⟩ := q5_bind h
  obtain ⟨t, h13, h⟩ := q5_bind h
  cases h
  unfold SpatialModel.parse at h11
  obtain ⟨i, k1, h11⟩ := q5_bind h11
  obtain ⟨j, k2, h11⟩ := q5_bind h11
  dsimp only at h11
  split at h11
  · cases h11
  obtain ⟨k, k3, h11⟩ := q5_bind h11
  obtain ⟨l, k4, h11⟩ := q5_bind h11
  cases h11
  have back : ∀ d' : Displacement, Displacement.parse (α := α) word = .ok d' →
      word = (match d' with | .None => "none" | .Horizontal => "horizontal" | .Vertical => "vertical" | .ThreeD => "3d") := by
    intro d' e
    unfold Displacement.parse at e
    split at e <;> cases e <;> rfl
  have w := back d h6
  refine ⟨object, model, box, time, q5_okOr h1, h2, ?_, ?_, h7, h8, h9, h3, h4, h12, h13, h10, k1, k3, k4⟩
  · rw [h5, w]; unfold Component.displacement_type; cases d <;> rfl
  · cases d <;> rfl

/-- **The box of a model is read in the order of the file: west, south, east, north**, four numbers, no more, no less. -/
theorem q5_extent (object : Array (String × json.Value α)) (e : SpatialExtent α) (h : SpatialExtent.parse object = .ok e) :
    ∃ parameters a b c d, req_object object "parameters" = .ok parameters ∧ req_array parameters "bbox" = .ok #[a, b, c, d] ∧
      json.Value.as_f64 (α := α) a = some (SpatialExtent.minx' e) ∧ json.Value.as_f64 (α := α) b = some (SpatialExtent.miny' e) ∧
      json.Value.as_f64 (α := α) c = some (SpatialExtent.maxx' e) ∧ json.Value.as_f64 (α := α) d = some (SpatialExtent.maxy' e) := by
  unfold SpatialExtent.parse at h
  obtain ⟨t, h1, h⟩ := q5_bind h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨parameters, h2, h⟩ := q5_bind h
  obtain ⟨bbox, h3, h⟩ := q5_bind h
  split at h
  · cases h
  rename_i size
  obtain ⟨l⟩ := bbox
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, l⟩⟩⟩⟩⟩ <;> simp at size
  · have r : Rs.rangeI 0 (Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0.0 : α)).size) (Int.ofNat (⟨[a, b, c, d]⟩ : Array (json.Value α)).size))
        = #[0, 1, 2, 3] := by
      rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0.0 : α)).size) (Int.ofNat (⟨[a, b, c, d]⟩ : Array (json.Value α)).size) = 4 by simp [Rs.imin]]
      exact LotC.range4
    rw [r] at h
    obtain ⟨s, hs, h⟩ := q5_bind h
    cases h
    have at0 : Rs.idx (⟨[a, b, c, d]⟩ : Array (json.Value α)) 0 = a := rfl
    have at1 : Rs.idx (⟨[a, b, c, d]⟩ : Array (json.Value α)) 1 = b := rfl
    have at2 : Rs.idx (⟨[a, b, c, d]⟩ : Array (json.Value α)) 2 = c := rfl
    have at3 : Rs.idx (⟨[a, b, c, d]⟩ : Array (json.Value α)) 3 = d := rfl
    rw [← Array.forIn_toList] at hs
    simp only [List.forIn_cons, List.forIn_nil, at0, at1, at2, at3] at hs
    refine ⟨parameters, a, b, c, d, h2, h3, ?_⟩
    cases ha : json.Value.as_f64 (α := α) a with
    | none => simp [ha, Rs.okOr, bind, Except.bind] at hs
    | some a' =>
    cases hb : json.Value.as_f64 (α := α) b with
    | none => simp [ha, hb, Rs.okOr, bind, Except.bind, pure, Except.pure] at hs
    | some b' =>
    cases hc : json.Value.as_f64 (α := α) c with
    | none => simp [ha, hb, hc, Rs.okOr, bind, Except.bind, pure, Except.pure] at hs
    | some c' =>
    cases hd : json.Value.as_f64 (α := α) d with
    | none => simp [ha, hb, hc, hd, Rs.okOr, bind, Except.bind, pure, Except.pure] at hs
    | some d' =>
    simp only [ha, hb, hc, hd, Rs.okOr, bind, Except.bind, pure, Except.pure] at hs
    cases hs
    exact ⟨rfl, rfl, rfl, rfl⟩
  · omega

/-- What holds of the answer, when there is one. -/
def q5_ok {ε β : Type} (Q : β → Prop) (x : Except ε β) : Prop := ∀ r, x = .ok r → Q r

theorem q5_ok_bind {ε β γ : Type} {Q : γ → Prop} {x : Except ε β} {k : β → Except ε γ}
    (h : ∀ b, x = .ok b → q5_ok Q (k b)) : q5_ok Q (x >>= k) := fun r e => by
  cases x with
  | error e' => cases e
  | ok b => exact h b rfl r e

theorem q5_ok_pure {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : q5_ok Q (pure b : Except ε β) := fun _ e => by
  cases e; exact h

theorem q5_ok_ite {ε β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (hx : c → q5_ok Q x)
    (hy : ¬ c → q5_ok Q y) : q5_ok Q (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- The state after a round, whether the loop goes on or stops. -/
def q5_state {σ : Type} : ForInStep σ → σ
  | .done s => s
  | .yield s => s

theorem q5_ok_loop {ε ι σ : Type} {I : σ → Prop} (r : Array ι) (f : ι → σ → Except ε (ForInStep σ))
    (step : ∀ a s, I s → q5_ok (fun r => I (q5_state r)) (f a s)) (init : σ) (h : I init) : q5_ok I (forIn r init f) := by
  rw [← Array.forIn_toList]
  generalize r.toList = l
  induction l generalizing init with
  | nil => exact q5_ok_pure h
  | cons a l ih =>
    rw [List.forIn_cons]
    refine q5_ok_bind fun b hb => ?_
    have := step a init h b hb
    cases b with
    | done s => exact q5_ok_pure this
    | yield s => exact ih s this

/-- **The evaluator of a model gives back the very model it was made from.** -/
theorem q5_evaluator (model : MasterFile α) (provider : GridProvider α) (a b : α) (e : Evaluator α)
    (h : Evaluator.new model provider a b = .ok e) : Evaluator.master_file e = model := by
  revert e
  change q5_ok (fun e : Evaluator α => Evaluator.master_file e = model) (Evaluator.new model provider a b)
  unfold Evaluator.new
  dsimp only
  refine q5_ok_ite (fun _ => fun _ h => by cases h) fun _ => q5_ok_ite (fun _ => fun _ h => by cases h) fun _ => ?_
  refine q5_ok_bind fun s hs => ?_
  have k := q5_ok_loop (I := fun s : Option (Evaluator α) × Array (Slot α) => s.1 = none) model.components _ ?_ _ rfl s hs
  · rw [k]; exact q5_ok_pure rfl
  · intro c s hs
    refine q5_ok_ite (fun _ => fun _ h => by cases h) fun _ => q5_ok_ite (fun _ => q5_ok_pure rfl) fun _ => ?_
    exact q5_ok_bind fun _ _ => q5_ok_pure rfl

/-- **A table of factors by dates keeps the rows of the file, in order**: for row `i`, the accessors give the text of its `epoch` and the
number of its `scale_factor`. -/
theorem q5_piecewise (object : Array (String × json.Value α)) (before after : Bound) (table : Array (EpochScaleFactor α))
    (h : TimeFunction.parse object = .ok (.Piecewise before after table)) :
    ∃ parameters rows, req_object object "parameters" = .ok parameters ∧ req_array parameters "model" = .ok rows ∧
      table.size = rows.size ∧ ∀ (i : ℕ) (hi : i < table.size) (hj : i < rows.size), ∃ row, json.Value.as_object (α := α) rows[i] = some row ∧
        req_string row "epoch" = .ok (Epoch.as_str (EpochScaleFactor.epoch' table[i])) ∧
        req_number row "scale_factor" = .ok (EpochScaleFactor.scale_factor' table[i]) := by
  unfold TimeFunction.parse at h
  obtain ⟨kind, h1, h⟩ := q5_bind h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨parameters, h2, h⟩ := q5_bind h
  split at h
  · obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · obtain ⟨_, _, h⟩ := q5_bind h
    obtain ⟨_, _, h⟩ := q5_bind h
    obtain ⟨_, _, h⟩ := q5_bind h
    obtain ⟨_, _, h⟩ := q5_bind h
    obtain ⟨rows, h3, h⟩ := q5_bind h
    obtain ⟨t, ht, h⟩ := q5_bind h
    cases h
    refine ⟨parameters, rows, h2, h3, ?_⟩
    refine LotC.array_inv_e rows _ table _ (fun k t => t.size = k ∧ ∀ (i : ℕ) (hi : i < t.size) (hj : i < rows.size), ∃ row,
        json.Value.as_object (α := α) rows[i] = some row ∧ req_string row "epoch" = .ok (Epoch.as_str (EpochScaleFactor.epoch' t[i])) ∧
        req_number row "scale_factor" = .ok (EpochScaleFactor.scale_factor' t[i])) _ ⟨rfl, by exact fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun s hs => hs) ?_ ht
    intro k hk s r ⟨size, all⟩ e
    obtain ⟨row, e1, e⟩ := q5_bind e
    obtain ⟨text, e2, e⟩ := q5_bind e
    obtain ⟨epoch, e3, e⟩ := q5_bind e
    obtain ⟨factor, e4, e⟩ := q5_bind e
    cases e
    refine ⟨by simp [size], fun i hi hj => ?_⟩
    by_cases c : i < s.size
    · rw [Array.getElem_push_lt c]; exact all i c hj
    · have : i = s.size := by simp at hi; omega
      subst this
      have same : epoch.text = text := by
        unfold Epoch.parse at e3
        split at e3
        · cases e3; rfl
        · obtain ⟨_, _, e3⟩ := q5_bind e3; cases e3; rfl
      refine ⟨row, ?_, ?_, ?_⟩
      · simpa only [size] using q5_okOr e1
      · rw [Array.getElem_push_eq]; unfold Epoch.as_str EpochScaleFactor.epoch'; rw [same]; exact e2
      · rw [Array.getElem_push_eq]; exact e4
  · obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h
    split at h
    · obtain ⟨_, _, h⟩ := q5_bind h
      split at h
      · cases h
      obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; cases h
    · obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h
      split at h
      · cases h
      obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · cases h

end ProjModel.Gen.projections.models.defmodel.Q5Parts
