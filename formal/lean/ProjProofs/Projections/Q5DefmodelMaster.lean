import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s02

/-! # The master file of a deformation model: who made it, its links, its box and its dates -/

namespace ProjModel.Gen.projections.models.defmodel.Q5Master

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

/-- What holds of the answer, when there is one. -/
def q5_ok {ε β : Type} (Q : β → Prop) (x : Except ε β) : Prop := ∀ r, x = .ok r → Q r

theorem q5_ok_bind {ε β γ : Type} {Q : γ → Prop} {x : Except ε β} {k : β → Except ε γ}
    (h : ∀ b, x = .ok b → q5_ok Q (k b)) : q5_ok Q (x >>= k) := fun r e => by
  cases x with
  | error e' => cases e
  | ok b => exact h b rfl r e

theorem q5_ok_pure {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : q5_ok Q (pure b : Except ε β) := fun _ e => by
  cases e; exact h

theorem q5_ok_parsing {β γ : Type} [Inhabited β] {Q : γ → Prop} (t : String) {k : β → Except DefmodelError γ} :
    q5_ok Q ((parsing (α := α) t : Except DefmodelError β) >>= k) := fun _ h => by cases h

theorem q5_ok_parsing' {β : Type} [Inhabited β] {Q : β → Prop} (t : String) :
    q5_ok Q (parsing (α := α) t : Except DefmodelError β) := fun _ h => by cases h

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

theorem q5_ok_bind_loop {ε ι σ γ : Type} {Q : γ → Prop} (I : σ → Prop) {r : Array ι} {f : ι → σ → Except ε (ForInStep σ)} {init : σ}
    {k : σ → Except ε γ} (h : I init) (step : ∀ a s, I s → q5_ok (q5_step I) (f a s)) (hk : ∀ s, I s → q5_ok Q (k s)) :
    q5_ok Q (forIn r init f >>= k) := q5_ok_bind fun b hb => hk b (q5_ok_loop r f step init h b hb)

/-- Who made the model: the four texts of `authority`, or nothing. -/
def q5_authority (object : Array (String × json.Value α)) (a : Authority) : Prop :=
  match Rs.mapGet object "authority" with
  | none => a = default
  | some v => ∃ o, json.Value.as_object (α := α) v = some o ∧ opt_string o "name" = .ok a.name ∧ opt_string o "url" = .ok a.url ∧
      opt_string o "address" = .ok a.address ∧ opt_string o "email" = .ok a.email

/-- A link and its row in the file. -/
def q5_link (v : json.Value α) (l : Link) : Prop :=
  ∃ o, json.Value.as_object (α := α) v = some o ∧ opt_string o "href" = .ok l.href ∧ opt_string o "rel" = .ok l.rel ∧
    opt_string o "type" = .ok l.type_ ∧ opt_string o "title" = .ok l.title

/-- The links are the rows of `links`, in order, or there are none. -/
def q5_links (object : Array (String × json.Value α)) (links : Array Link) : Prop :=
  match Rs.mapGet object "links" with
  | none => links = #[]
  | some v => ∃ items, json.Value.as_array (α := α) v = some items ∧ List.Forall₂ q5_link items.toList links.toList

/-- A date and its text. -/
def q5_date (t : String) (e : Epoch α) : Prop :=
  t = Epoch.as_str e ∧ (t = "" → Epoch.decimal_year' e = (0.0 : α)) ∧ (t ≠ "" → decimal_year_from_iso8601 t = .ok (Epoch.decimal_year' e))

theorem q5_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

theorem q5_epoch {t : String} {e : Epoch α} (h : Epoch.parse t = .ok e) : q5_date t e := by
  unfold Epoch.parse at h
  dsimp only at h
  split at h
  · rename_i c
    have : t = "" := by simpa using c
    cases h
    exact ⟨rfl, fun _ => rfl, fun n => absurd this n⟩
  · rename_i c
    have : t ≠ "" := by simpa using c
    obtain ⟨y, hy, h⟩ := q5_bind h
    cases h
    exact ⟨rfl, fun n => absurd n this, fun _ => hy⟩

theorem q5_links_loop (f : json.Value α → Array Link → Except DefmodelError (ForInStep (Array Link)))
    (hf : ∀ v s, q5_ok (fun r => ∃ l, r = .yield (s.push l) ∧ q5_link v l) (f v s)) (items : List (json.Value α)) :
    ∀ init, q5_ok (fun r => ∃ t, r = init ++ t ∧ List.Forall₂ q5_link items t.toList) (forIn items init f) := by
  induction items with
  | nil => intro init; exact q5_ok_pure ⟨#[], by simp, .nil⟩
  | cons v items ih =>
    intro init
    rw [List.forIn_cons]
    refine q5_ok_bind fun b hb => ?_
    obtain ⟨l, rfl, hl⟩ := hf v init b hb
    intro r hr
    obtain ⟨t, rfl, ht⟩ := ih _ r hr
    exact ⟨#[l] ++ t, by simp, by simpa using List.Forall₂.cons hl ht⟩

theorem q5_authority_none {object : Array (String × json.Value α)} (h : Rs.mapGet object "authority" = none) :
    q5_authority object default := by
  unfold q5_authority; rw [h]

theorem q5_authority_some {object o : Array (String × json.Value α)} {v : json.Value α} {a b c d : String} {e : DefmodelError}
    (h : Rs.mapGet object "authority" = some v) (h0 : Rs.okOr (json.Value.as_object v) e = .ok o) (h1 : opt_string o "name" = .ok a)
    (h2 : opt_string o "url" = .ok b) (h3 : opt_string o "address" = .ok c) (h4 : opt_string o "email" = .ok d) :
    q5_authority object ⟨a, b, c, d⟩ := by
  unfold q5_authority; rw [h]; exact ⟨o, q5_okOr h0, h1, h2, h3, h4⟩

theorem q5_links_none {object : Array (String × json.Value α)} (h : ∀ v, Rs.mapGet object "links" = some v → False) :
    q5_links object #[] := by
  unfold q5_links
  cases e : Rs.mapGet object "links" with
  | none => rfl
  | some v => exact absurd e (h v)

theorem q5_links_some {object : Array (String × json.Value α)} {v : json.Value α} {items : Array (json.Value α)} {links : Array Link}
    {e : DefmodelError} (h : Rs.mapGet object "links" = some v) (h0 : Rs.okOr (json.Value.as_array v) e = .ok items)
    (h1 : (forIn items #[] fun (item : json.Value α) (__s : Array Link) => (do
      let t'17 ← Rs.okOr item.as_object (DefmodelError.Parsing "links[] item is not an object")
      let t'18 ← opt_string t'17 "href"
      let t'19 ← opt_string t'17 "rel"
      let t'20 ← opt_string t'17 "type"
      let t'21 ← opt_string t'17 "title"
      pure (ForInStep.yield (__s.push { href := t'18, rel := t'19, type_ := t'20, title := t'21 })) : Except DefmodelError (ForInStep (Array Link)))) = .ok links) :
    q5_links object links := by
  unfold q5_links; rw [h]
  rw [← Array.forIn_toList] at h1
  obtain ⟨t, rfl, ht⟩ := q5_links_loop _ (fun v s => q5_ok_bind fun o ho => q5_ok_bind fun a ha => q5_ok_bind fun b hb => q5_ok_bind fun c hc =>
    q5_ok_bind fun d hd => q5_ok_pure ⟨⟨a, b, c, d⟩, rfl, o, q5_okOr ho, ha, hb, hc, hd⟩) items.toList #[] links h1
  exact ⟨items, q5_okOr h0, by simpa using ht⟩

theorem q5_rest_text (text : String) : q5_ok (fun m : MasterFile α =>
    ∃ root object box time a b, json.parse text = some root ∧ json.Value.as_object (α := α) root = some object ∧
      q5_authority object (MasterFile.authority' m) ∧ q5_links object (MasterFile.links' m) ∧
      req_object object "extent" = .ok box ∧ SpatialExtent.parse box = .ok (MasterFile.extent' m) ∧
      req_object object "time_extent" = .ok time ∧
      req_string time "first" = .ok a ∧ q5_date a (TimeExtent.first' (MasterFile.time_extent' m)) ∧
      req_string time "last" = .ok b ∧ q5_date b (TimeExtent.last' (MasterFile.time_extent' m))) (MasterFile.parse text) := by
  unfold MasterFile.parse
  refine q5_ok_bind fun root hroot => q5_ok_bind fun object hobject => ?_
  replace hroot := q5_okOr hroot
  replace hobject := q5_okOr hobject
  dsimp only
  let I : Option (MasterFile α) × Array (Component α) → Prop := fun s => s.1 = none ∧ True
  refine q5_ok_bind fun f1 k1 => q5_ok_bind fun f2 k2 => q5_ok_bind fun f3 k3 => q5_ok_bind fun f4 k4 => q5_ok_bind fun f5 k5 =>
    q5_ok_bind fun f6 k6 => q5_ok_bind fun f7 k7 => ?_
  clear k1 k2 k3 k4 k5 k6 k7
  repeat' (
    fail_if_success refine q5_ok_bind_loop I ⟨rfl, trivial⟩ (fun item s hs => ?_) (fun s hs => ?_)
    first
      | exact q5_ok_parsing _
      | exact q5_ok_parsing' _
      | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
      | refine q5_ok_bind fun _ _ => ?_
      | split)
  all_goals
    rename_i box hb ext he time ht a ha ea hea b hb' eb heb _ _
    refine q5_ok_bind_loop I ⟨rfl, trivial⟩ (fun item s hs => ?_) (fun s hs => ?_)
    · refine q5_ok_bind fun c _ => ?_
      repeat' first
        | exact q5_ok_parsing _
        | exact q5_ok_pure ⟨_, rfl, rfl, trivial⟩
        | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
    · rw [hs.1]
      dsimp only
      refine q5_ok_ite (fun _ => q5_ok_parsing' _) (fun _ => q5_ok_pure ⟨root, object, box, time, a, b, hroot, hobject, ?_, ?_, hb, he, ht,
        ha, q5_epoch hea, hb', q5_epoch heb⟩)
      · first
          | exact q5_authority_none (by assumption)
          | exact q5_authority_some (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      · first
          | exact q5_links_none (by assumption)
          | exact q5_links_some (by assumption) (by assumption) (by assumption)

/-- **Who made a model, its links, its box and its dates are those of the file**: the four texts of `authority`, the rows of `links` in their
order, the box of `extent`, and the two dates of `time_extent`, `first` and `last` not swapped, each with its text and its decimal year.
Without `authority` or `links`, there is nothing in their place. -/
theorem q5_master_rest (text : String) (m : MasterFile α) (h : MasterFile.parse text = .ok m) :
    ∃ root object box time a b, json.parse text = some root ∧ json.Value.as_object (α := α) root = some object ∧
      q5_authority object (MasterFile.authority' m) ∧ q5_links object (MasterFile.links' m) ∧
      req_object object "extent" = .ok box ∧ SpatialExtent.parse box = .ok (MasterFile.extent' m) ∧
      req_object object "time_extent" = .ok time ∧
      req_string time "first" = .ok a ∧ q5_date a (TimeExtent.first' (MasterFile.time_extent' m)) ∧
      req_string time "last" = .ok b ∧ q5_date b (TimeExtent.last' (MasterFile.time_extent' m)) := q5_rest_text text m h

end ProjModel.Gen.projections.models.defmodel.Q5Master
