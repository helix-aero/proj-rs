import ProjModel.Gen.iso19111.insert
import Mathlib.Tactic
import Lean.Elab.Tactic

/-! # `iso19111::insert`: the row of a conversion -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Insert

open ProjModel Gen.iso19111 Gen.iso19111.insert

variable {α : Type} [Num α]

private def R2Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

private theorem r2i_bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : R2Ens x P)
    (hk : ∀ a, P a → R2Ens (k a) Q) : R2Ens (x >>= k) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => exact hk a (h a rfl) r e

private theorem r2i_any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, R2Ens (k a) Q) :
    R2Ens (x >>= k) Q := r2i_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

private theorem r2i_pure {a : β} {Q : β → Prop} (h : Q a) : R2Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

private theorem r2i_throw {e : ε} {Q : β → Prop} : R2Ens (throw e : Except ε β) Q := by
  intro r e; cases e

private theorem r2i_let {A : Type} {B : A} {F : A → Except ε β} {Q : β → Prop} (P : A → Prop) (hB : P B) (h : ∀ j, P j → R2Ens (F j) Q) :
    R2Ens (let j := B; F j) Q := h B hB

private theorem r2i_throw_bind {e : ε} {k : β → Except ε γ} {Q : γ → Prop} : R2Ens ((throw e : Except ε β) >>= k) Q := by
  intro r e; cases e

private theorem r2i_self {x : Except ε β} : R2Ens x fun r => x = .ok r := fun _ h => h

private theorem r2i_list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : List ι → σ → Prop) (d : List ι) (s : σ)
    (h0 : I d s) (step : ∀ i ∈ l, ∀ d s, I d s → R2Ens (f i s) fun r => ∃ t, r = .yield t ∧ I (d ++ [i]) t) :
    R2Ens (forIn l s f) (I (d ++ l)) := by
  induction l generalizing s d with
  | nil => simpa using r2i_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine r2i_bind (step i List.mem_cons_self d s h0) ?_
    rintro _ ⟨t, rfl, ht⟩
    have := ih (d ++ [i]) t ht fun j hj => step j (List.mem_cons_of_mem _ hj)
    simpa using this

private theorem r2i_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : List ι → σ → Prop) (s : σ)
    (h0 : I [] s) (step : ∀ i ∈ l, ∀ d s, I d s → R2Ens (f i s) fun r => ∃ t, r = .yield t ∧ I (d ++ [i]) t) :
    R2Ens (forIn l s f) (I l.toList) := by
  rw [← Array.forIn_toList]
  exact r2i_list l.toList f I [] s h0 fun i hi => step i (Array.mem_toList_iff.1 hi)

end ens

private def r2_sub (c : Char) (r : List Char) (l : List Char) : List Char := l.flatMap fun x => if x = c then r else [x]

private theorem r2_sub_append (c : Char) (r a b : List Char) : r2_sub c r (a ++ b) = r2_sub c r a ++ r2_sub c r b := by
  simp [r2_sub]

private theorem r2_sub_none (c : Char) (r a : List Char) (h : c ∉ a) : r2_sub c r a = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hx : x ≠ c := fun e => h (by simp [e])
    have := ih (fun e => h (by simp [e]))
    simp only [r2_sub, List.flatMap_cons, hx, ite_false, List.singleton_append] at this ⊢
    rw [this]

private theorem r2_locate_char (c : Char) (a b : List Char) (ha : c ∉ a) (k : ℕ) :
    Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons x a ih =>
    have hc : x ≠ c := fun e => ha (by simp [e])
    rw [List.cons_append, Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rw [Rs.pChar] at this
    rw [this]; simp; omega

private theorem r2_locate_no_char (c : Char) (a : List Char) (ha : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) a k = none := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons x a ih =>
    have hc : x ≠ c := fun e => ha (by simp [e])
    rw [Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rwa [Rs.pChar] at this

private theorem r2_split_first (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hc : x = c
    · exact ⟨[], l, by simp [hc], by simp⟩
    · obtain ⟨a, b, e, ha⟩ := ih (by simpa [Ne.symm hc] using h)
      exact ⟨x :: a, b, by simp [e], by simp [ha, Ne.symm hc]⟩

private theorem r2_splitGo_char (c : Char) (r : List Char) (n : ℕ) (l : List Char) (hl : l.length ≤ n) :
    r.intercalate ((Rs.splitGo (Rs.pChar c) n l).map String.toList) = r2_sub c r l
      ∧ Rs.splitGo (Rs.pChar c) n l ≠ [] := by
  induction n generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    subst this; simp [Rs.splitGo, r2_sub, List.intercalate]
  | succ n ih =>
    by_cases h : c ∈ l
    · obtain ⟨a, b, rfl, ha⟩ := r2_split_first c l h
      have hb : b.length ≤ n := by simp at hl; omega
      obtain ⟨h1, h2⟩ := ih b hb
      have e : Rs.splitGo (Rs.pChar c) (n + 1) (a ++ c :: b) = String.ofList a :: Rs.splitGo (Rs.pChar c) n b := by
        rw [Rs.splitGo, r2_locate_char c a b ha]
        have d : (a ++ c :: b).drop (0 + a.length + 1) = b := by
          rw [show a ++ c :: b = (a ++ [c]) ++ b by simp]
          exact List.drop_left' (by simp)
        have t : (a ++ c :: b).take (0 + a.length) = a := by simp
        simp only [d, t]
      refine ⟨?_, by rw [e]; simp⟩
      rw [e, r2_sub_append, r2_sub_none c r a ha]
      obtain ⟨p, q, hpq⟩ := List.exists_cons_of_ne_nil h2
      have s1 : r2_sub c r (c :: b) = r ++ r2_sub c r b := by simp [r2_sub]
      rw [hpq] at h1 ⊢
      rw [s1, ← h1]
      simp [List.intercalate]
    · rw [Rs.splitGo, r2_locate_no_char c l h, r2_sub_none c r l h]
      simp [List.intercalate]

private theorem r2_replace_char (s : String) (c : Char) (r : String) :
    (Rs.replace s (Rs.pChar c) r).toList = r2_sub c r.toList s.toList := by
  unfold Rs.replace Rs.split
  rw [String.toList_intercalate]
  have := (r2_splitGo_char c r.toList s.length s.toList (by rw [String.length_toList])).1
  simpa using this

/-- Where a reader of SQL stands: out of quotes, inside quotes, after the semicolon. -/
inductive R2At where
  | out
  | inside
  | done
deriving DecidableEq

/-- Reading a statement of SQL character by character: where the reader stands, and how many commas stood out of quotes.
`none` when something follows the semicolon that ended the statement. -/
def r2_scan : R2At × ℕ → List Char → Option (R2At × ℕ)
  | a, [] => some a
  | (.inside, n), c :: r => if c = '\'' then r2_scan (.out, n) r else r2_scan (.inside, n) r
  | (.out, n), c :: r =>
    if c = '\'' then r2_scan (.inside, n) r else if c = ';' then r2_scan (.done, n) r
    else if c = ',' then r2_scan (.out, n + 1) r else r2_scan (.out, n) r
  | (.done, _), _ :: _ => none

variable (α) in
/-- `R2Run a s b`: reading `s` goes from `a` to `b`. The text of a number is taken to have neither quote, comma nor
semicolon. -/
inductive R2Run : R2At × ℕ → String → R2At × ℕ → Prop
  | text {a b : R2At × ℕ} {s : String} (h : r2_scan a s.toList = some b) : R2Run a s b
  | number (n : ℕ) (x : α) : R2Run (.out, n) (insert.number x) (.out, n)
  | append {a b c : R2At × ℕ} {s t : String} (h : R2Run a s b) (k : R2Run b t c) : R2Run a (s ++ t) c

private theorem r2_scan_shift (l : List Char) (q p : R2At) (n m k : ℕ) (h : r2_scan (q, n) l = some (p, m)) :
    r2_scan (q, n + k) l = some (p, m + k) := by
  induction l generalizing q n with
  | nil => cases q <;> cases h <;> rfl
  | cons c l ih =>
    cases q
    · simp only [r2_scan] at h ⊢
      split_ifs at h ⊢
      · exact ih _ _ h
      · exact ih _ _ h
      · have := ih _ _ h
        rwa [show n + 1 + k = n + k + 1 by omega] at this
      · exact ih _ _ h
    · simp only [r2_scan] at h ⊢
      split_ifs at h ⊢ <;> exact ih _ _ h
    · cases h

private theorem r2_lit {q p : R2At} {m : ℕ} (s : String) (n : ℕ) (h : r2_scan (q, 0) s.toList = some (p, m)) :
    R2Run α (q, n) s (p, n + m) := by
  refine .text ?_
  have := r2_scan_shift _ _ _ _ _ n h
  rwa [Nat.zero_add, Nat.add_comm] at this

private theorem r2_quote (t : String) (n : ℕ) : R2Run α (.inside, n) (quote (α := α) t) (.inside, n) := by
  refine .text ?_
  unfold quote
  rw [r2_replace_char]
  induction t.toList with
  | nil => rfl
  | cons c l ih =>
    by_cases h : c = '\''
    · subst h
      have e : r2_sub '\'' "''".toList ('\'' :: l) = '\'' :: '\'' :: r2_sub '\'' "''".toList l := by simp [r2_sub]
      rw [e]; simpa [r2_scan] using ih
    · have e : r2_sub '\'' "''".toList (c :: l) = c :: r2_sub '\'' "''".toList l := by simp [r2_sub, h]
      rw [e]; simpa [r2_scan, h] using ih

private def r2_split (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
  match e.consumeMData with
  | .app (.app f x) q => some (f, x.consumeMData, q)
  | _ => none

open Lean Meta Elab Tactic in
local elab "r2_let" x:ident h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, y, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE _ t v b _ := y | throwError "not a let"
  let rest ← withLocalDeclD x.getId t fun j => do
    withLocalDeclD h.getId (← mkEq j v) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let next ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 next v (← mkEqRefl v))
  let (_, m) ← next.mvarId!.introNP 2
  replaceMainGoal [m]

open Lean Meta Elab Tactic in
local elab "r2_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  replaceMainGoal [← g.change (mkApp2 f x.headBeta q) (checkDefEq := false)]

open Lean Meta Elab Tactic in
local elab "r2_jp" p:(ppSpace colGt term:max)? : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE n t v b _ := x | throwError "not a let"
  let given ← p.mapM fun s => do elabTermEnsuringType s (← mkArrow t (mkSort .zero))
  let all (j : Expr) : MetaM Expr := match given with
    | some p => return (mkApp p j).headBeta
    | none => forallTelescope t fun xs _ => do
      if xs.isEmpty then throwError "not a function"
      mkForallFVars xs (mkApp2 f (mkAppN j xs).headBeta q)
  let first ← mkFreshExprSyntheticOpaqueMVar (← all v)
  let rest ← withLocalDeclD n t fun j => do
    withLocalDeclD `keep (← all j) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let second ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 second v first)
  replaceMainGoal [first.mvarId!, second.mvarId!]

open Lean Meta Elab Tactic in
local elab "r2_match" : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  match ← reduceMatcher? x with
  | .reduced z => replaceMainGoal [← g.change (mkApp2 f z.headBeta q) (checkDefEq := false)]
  | _ => throwError "stuck"

private theorem r2_cast {a : R2At × ℕ} {s : String} {p : R2At} {n m : ℕ} (h : R2Run α a s (p, n)) (e : n = m) : R2Run α a s (p, m) := e ▸ h
private theorem r2_q {a : R2At × ℕ} {s : String} {n : ℕ} (h : R2Run α a s (.inside, n)) (t : String) :
    R2Run α a (s ++ quote (α := α) t) (.inside, n) := h.append (r2_quote t n)
private theorem r2_sep {a : R2At × ℕ} {s : String} {n : ℕ} (h : R2Run α a s (.inside, n)) : R2Run α a (s ++ "','") (.inside, n + 1) :=
  h.append (r2_lit (q := .inside) (p := .inside) (m := 1) "','" n (by decide))
private theorem r2_close {a : R2At × ℕ} {s : String} {n : ℕ} (h : R2Run α a s (.inside, n)) : R2Run α a (s ++ "'") (.out, n) :=
  h.append (r2_lit (q := .inside) (p := .out) (m := 0) "'" n (by decide))

/-- What `conversion` leaves when it answers. -/
private def r2_Row (w : Writer α) (c : model.Conversion α) (domains : Array (model.ObjectDomain α)) (auth code : String) (v : Writer α) : Prop :=
  ∃ (s t : Writer α) (sql : String) (written : Array (model.Parameter α)),
    Relation.ReflTransGen (fun a b : Writer α => ∃ u k, a.unit u auth = .ok (k, b)) w s ∧ s.push sql = .ok t ∧
    t.usages domains "conversion" auth code = .ok v ∧
    R2Run α (.out, 0) sql (.done, 49) ∧
    written.size = c.parameters'.size ∧ written.size ≤ 7 ∧
    ∀ p ∈ written, p ∈ c.parameters' ∧ ∃ m, p.value' = .Measure m

private theorem r2_row (w : Writer α) (c : model.Conversion α) (domains : Array (model.ObjectDomain α)) (auth code : String) :
    R2Ens (w.conversion c domains auth code) (r2_Row w c domains auth code) := by
  delta Writer.conversion
  r2_let me hme
  r2_let MAX hMAX
  r2_let method hmethod
  r2_let dflt hdflt
  r2_jp
  · rintro - x
    split
    rename_i ma mc
    r2_let mapping hmapping
    clear hmapping
    r2_let sources hsources
    r2_jp (fun j => c.parameters'.size ≤ 7 → R2Ens (j ()) (r2_Row w c domains auth code))
    · intro few
      r2_beta
      r2_let none' hnone
      r2_jp (fun j => ∀ o : Array (model.Parameter α), (∀ p ∈ o, p ∈ c.parameters') → R2Ens (j () o) (r2_Row w c domains auth code))
      · intro o ho
        r2_beta
        r2_jp (fun j => ∀ o : Array (model.Parameter α), o.size = c.parameters'.size → (∀ p ∈ o, p ∈ c.parameters') →
          R2Ens (j () o) (r2_Row w c domains auth code))
        · clear ho o
          intro o hn ho
          r2_beta
          r2_let sql0 hsql0
          refine r2i_bind (r2i_array o _ (fun d s => Relation.ReflTransGen (fun a b : Writer α => ∃ u k, a.unit u auth = .ok (k, b)) w s.1 ∧
            R2Run α (.out, 0) s.2 (.out, 6 + 6 * d.length) ∧ ∀ p ∈ d, ∃ m, p.value' = .Measure m) _ ?_ ?_) ?_
          · refine ⟨hme ▸ .refl, ?_, by simp⟩
            rw [hsql0]
            refine r2_cast (r2_close (r2_q (r2_sep (r2_q (r2_sep (r2_q ((r2_q (r2_sep (r2_q (r2_sep (r2_q (r2_lit _ _ (m := 0) (by decide)) _)) _)) _).append
              (r2_lit _ _ (m := 2) (by decide))) _)) _)) _)) (by simp)
          · intro p hp d s
            rintro ⟨h1, h2, h3⟩
            r2_beta
            r2_let me1 hme1
            r2_let sql1 hsql1
            r2_let dflt1 hdflt1
            r2_jp
            · rintro - y
              split
              rename_i pa pc
              split
              · rename_i m hm
                refine r2i_bind r2i_self ?_
                rintro ⟨⟨ua, uc⟩, s'⟩ hu
                refine r2i_pure ⟨_, rfl, h1.tail ⟨_, _, hme1 ▸ hu⟩, ?_, ?_⟩
                · rw [← hsql1] at h2
                  refine r2_cast (h2.append (r2_close (r2_q (r2_sep (r2_q (((r2_q (r2_sep (r2_q (r2_sep (r2_q (r2_lit _ _ (m := 1) (by decide)) _)) _)) _).append
                    (r2_lit _ _ (p := .out) (m := 1) (by decide))).append (.number _ _) |>.append (r2_lit _ _ (p := .inside) (m := 1) (by decide))) _)) _))) ?_
                  simp; omega
                · intro q hq
                  rcases List.mem_append.1 hq with hq | hq
                  · exact h3 q hq
                  · rw [List.mem_singleton.1 hq]; exact ⟨m, hm⟩
              · exact r2i_throw_bind
            · intro j hj
              split
              · r2_let epsg hepsg
                clear hepsg
                r2_jp
                · intro _
                  exact hj _ _
                · intro k hk
                  split
                  · exact r2i_throw_bind
                  · exact hk _
              · exact hj _ _
          · rintro ⟨s, q⟩ ⟨h1, h2, h3⟩
            r2_beta
            r2_let me2 hme2
            r2_let sql2 hsql2
            refine r2i_bind (r2i_array _ _ (fun d q => R2Run α (.out, 0) q (.out, 6 + 6 * o.toList.length + 6 * d.length)) _ (by rw [hsql2]; simpa using h2) ?_) ?_
            · intro _ _ d q hq
              refine r2i_pure ⟨_, rfl, ?_⟩
              exact r2_cast (hq.append (r2_lit _ _ (m := 6) (by decide))) (by simp; omega)
            · intro q hq
              r2_beta
              r2_let sql3 hsql3
              r2_let sql4 hsql4
              refine r2i_bind r2i_self ?_
              intro t ht
              have full : R2Run α (.out, 0) sql4 (.done, 49) := by
                rw [hsql4, hsql3]
                refine r2_cast (hq.append (r2_lit _ _ (m := 1) (by decide))) ?_
                simp [Rs.rangeI, hMAX]; omega
              dsimp only
              cases hu : t.usages domains "conversion" auth code with
              | error e => intro r e; cases e
              | ok y =>
                intro r e; cases e
                exact ⟨s, t, _, o, h1, by rw [hme2] at ht; exact ht, hu, full, hn, hn ▸ few, fun p hp => ⟨ho p hp, h3 p (Array.mem_toList_iff.2 hp)⟩⟩
        · intro j hj
          split
          · exact hj _ (by rw [hsources]) fun p h => hsources ▸ h
          · rename_i hs
            exact hj _ (by simpa [hsources] using hs) ho
      · intro j hj
        split
        · refine r2i_bind (r2i_array _ _ (fun d o => ∀ p ∈ o, p ∈ c.parameters') _ (by simp [hnone]) ?_) ?_
          · intro m _ d o ho
            refine r2i_pure ⟨_, rfl, ?_⟩
            intro p hp
            rcases Array.mem_append.1 hp with hp | hp
            · exact ho p hp
            · exact hsources ▸ (Array.mem_filter.1 hp).1
          · intro o ho
            exact hj _ ho
        · exact hj _ (by simp [hnone])
    · intro j hj
      split
      · exact r2i_throw_bind
      · rename_i hs
        exact hj (by rw [hsources, hMAX] at hs; simpa using hs)
  · intro j hj
    generalize parammap.method_by_name (α := α) method.name' = found
    clear hmethod
    generalize Rs.getO method.identifiers 0 = ident
    cases ident with
    | some id' => dsimp only; exact hj _ _
    | none =>
      cases found with
      | none => dsimp only; exact r2i_throw_bind
      | some map =>
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := map
        cases n4 with
        | none =>
          dsimp only
          split
          · exact hj _ _
          · exact r2i_throw_bind
        | some n4 =>
          dsimp only
          split <;> exact hj _ _

/-- Every conversion written: units first when they are missing, then one row of 50 values, the number of columns of the table,
whatever the texts hold (quotes closed, nothing after the one semicolon), then the usages; at most seven parameters, all numbers. -/
theorem r2_conversion (w v : Writer α) (c : model.Conversion α) (domains : Array (model.ObjectDomain α)) (auth code : String)
    (h : w.conversion c domains auth code = .ok v) :
    ∃ (s t : Writer α) (sql : String) (written : Array (model.Parameter α)),
      Relation.ReflTransGen (fun a b : Writer α => ∃ u k, a.unit u auth = .ok (k, b)) w s ∧ s.push sql = .ok t ∧
      t.usages domains "conversion" auth code = .ok v ∧
      R2Run α (.out, 0) sql (.done, 49) ∧
      written.size = c.parameters'.size ∧ written.size ≤ 7 ∧
      ∀ p ∈ written, p ∈ c.parameters' ∧ ∃ m, p.value' = .Measure m := r2_row w c domains auth code v h

/-- Where the datum of a CRS stands once `s` is reached from `w`: `(a, c)` is one the database has, nothing written, or the code
under the authority of the CRS where it was just written. -/
def R2Datum (w s : Writer α) (auth a c : String) (o : factory.AuthorityObject α) (write : String → Except model.FactoryError (Writer α)) : Prop :=
  (w.existing auth o = .ok (some (a, c)) ∧ s = w) ∨ (w.existing auth o = .ok none ∧ a = auth ∧ write c = .ok s)

/-- What `vertical_crs` leaves when it answers. -/
def R2Vertical (w : Writer α) (c : model.VerticalCRS α) (auth code : String) (v : Writer α) : Prop :=
  ∃ (s t u : Writer α) (da dc ca cc sql : String),
    ((∃ e, c.datum_ensemble = some e ∧ R2Datum w s auth da dc (.DatumEnsemble e) (w.datum_ensemble e auth)) ∨
     (c.datum_ensemble = none ∧ ∃ d, c.datum' = some d ∧ R2Datum w s auth da dc (.Datum (.Vertical d)) (w.vertical_datum d auth))) ∧
    s.coordinate_system (.Vertical c.coordinate_system') "VERTICAL_CRS" auth code = .ok ((ca, cc), t) ∧
    t.push sql = .ok u ∧ u.usages c.domains "vertical_crs" auth code = .ok v ∧ R2Run α (.out, 0) sql (.done, 8)

private theorem r2_vertical (w : Writer α) (c : model.VerticalCRS α) (auth code : String) :
    R2Ens (w.vertical_crs c auth code) (R2Vertical w c auth code) := by
  delta Writer.vertical_crs
  r2_let me hme
  subst hme
  r2_let dflt hdflt
  r2_jp (fun j => ∀ (s : Writer α) (x : String × String),
    ((∃ e, c.datum_ensemble = some e ∧ R2Datum me s auth x.1 x.2 (.DatumEnsemble e) (me.datum_ensemble e auth)) ∨
     (c.datum_ensemble = none ∧ ∃ d, c.datum' = some d ∧ R2Datum me s auth x.1 x.2 (.Datum (.Vertical d)) (me.vertical_datum d auth))) →
    R2Ens (j () s x) (R2Vertical me c auth code))
  · rintro s ⟨da, dc⟩ hd
    dsimp only
    refine r2i_bind r2i_self ?_
    rintro ⟨⟨ca, cc⟩, t⟩ ht
    dsimp only
    refine r2i_bind r2i_self ?_
    intro u hu
    cases hv : u.usages c.domains "vertical_crs" auth code with
    | error e => intro r e; cases e
    | ok y =>
      intro r e; cases e
      refine ⟨s, t, u, da, dc, ca, cc, _, hd, ht, hu, hv, ?_⟩
      exact r2_cast ((r2_q (r2_sep (r2_q (r2_sep (r2_q (r2_sep (r2_q ((r2_q (r2_sep (r2_q (r2_sep (r2_q (r2_lit _ _ (m := 0) (by decide)) _)) _)) _).append
        (r2_lit _ _ (m := 2) (by decide))) _)) _)) _)) _).append (r2_lit _ _ (m := 1) (by decide))) (by simp)
  · intro j hj
    cases he : c.datum_ensemble with
    | some e =>
      r2_match
      r2_let object ho
      subst ho
      refine r2i_bind r2i_self ?_
      intro found hf
      cases found with
      | some known =>
        exact hj me known (.inl ⟨e, he, .inl ⟨hf, rfl⟩⟩)
      | none =>
        r2_beta
        r2_match
        refine r2i_any fun dc => ?_
        refine r2i_bind r2i_self ?_
        intro s hs
        exact hj s (auth, dc) (.inl ⟨e, he, .inr ⟨hf, rfl, hs⟩⟩)
    | none =>
      r2_match
      cases hd : c.datum' with
      | some d =>
        r2_match
        r2_let object ho
        subst ho
        refine r2i_bind r2i_self ?_
        intro found hf
        cases found with
        | some known =>
          exact hj me known (.inr ⟨he, d, hd, .inl ⟨hf, rfl⟩⟩)
        | none =>
          r2_beta
          r2_match
          refine r2i_any fun dc => ?_
          refine r2i_bind r2i_self ?_
          intro s hs
          exact hj s (auth, dc) (.inr ⟨he, d, hd, .inr ⟨hf, rfl, hs⟩⟩)
      | none => exact r2i_throw_bind

/-- Every vertical CRS written: its ensemble, or else its datum, as the database has it or just written under the authority of the CRS,
its axis system, then one row of 9 values, the columns of the table, whatever the names hold, then the usages. -/
theorem r2_vertical_crs (w v : Writer α) (c : model.VerticalCRS α) (auth code : String) (h : w.vertical_crs c auth code = .ok v) :
    R2Vertical w c auth code v := r2_vertical w c auth code v h

/-- The type written for a geodetic CRS: by its kind and its number of axes, nothing for the others. -/
def r2_geodetic_type (c : model.GeodeticCRS α) : Option String :=
  match c, c.coordinate_system.axes.size with
  | .Geographic _, 3 => some "geographic 3D"
  | .Geographic _, _ => some "geographic 2D"
  | .Geocentric _, 3 => some "geocentric"
  | _, _ => none

/-- What `geodetic` leaves when it answers. -/
def R2Geodetic (w : Writer α) (c : model.GeodeticCRS α) (auth code : String) (v : Writer α) : Prop :=
  ∃ (s t u : Writer α) (da dc ca cc sql : String),
    ((∃ e, c.datum_ensemble = some e ∧ R2Datum w s auth da dc (.DatumEnsemble e) (w.datum_ensemble e auth)) ∨
     (c.datum_ensemble = none ∧ ∃ d, c.datum = some d ∧ R2Datum w s auth da dc (.Datum (.Geodetic d)) (w.geodetic_datum d auth))) ∧
    s.coordinate_system c.coordinate_system "GEODETIC_CRS" auth code = .ok ((ca, cc), t) ∧
    (r2_geodetic_type c).isSome = true ∧
    t.push sql = .ok u ∧ u.usages c.domains "geodetic_crs" auth code = .ok v ∧ R2Run α (.out, 0) sql (.done, 10)

private theorem r2_geodetic (w : Writer α) (c : model.GeodeticCRS α) (auth code : String) :
    R2Ens (w.geodetic c auth code) (R2Geodetic w c auth code) := by
  delta Writer.geodetic
  r2_let me hme
  subst hme
  r2_let dflt hdflt
  r2_jp (fun j => ∀ (s : Writer α) (x : String × String),
    ((∃ e, c.datum_ensemble = some e ∧ R2Datum me s auth x.1 x.2 (.DatumEnsemble e) (me.datum_ensemble e auth)) ∨
     (c.datum_ensemble = none ∧ ∃ d, c.datum = some d ∧ R2Datum me s auth x.1 x.2 (.Datum (.Geodetic d)) (me.geodetic_datum d auth))) →
    R2Ens (j () s x) (R2Geodetic me c auth code))
  · rintro s ⟨da, dc⟩ hd
    dsimp only
    refine r2i_bind r2i_self ?_
    rintro ⟨⟨ca, cc⟩, t⟩ ht
    dsimp only
    have fin : ∀ k : String, r2_scan (.inside, 0) k.toList = some (.inside, 0) → (r2_geodetic_type c).isSome = true →
        R2Ens (do
          let u ← t.push ("INSERT INTO geodetic_crs VALUES('" ++ quote (α := α) auth ++ "','" ++ quote (α := α) code ++ "','" ++
            quote (α := α) c.name ++ "','','" ++ k ++ "','" ++ quote (α := α) ca ++ "','" ++ quote (α := α) cc ++ "','" ++
            quote (α := α) da ++ "','" ++ quote (α := α) dc ++ "',NULL,0);")
          match u.usages c.domains "geodetic_crs" auth code with
          | .ok y => do
            Except.map (fun _ => ()) (u.usages c.domains "geodetic_crs" auth code)
            pure y
          | .error _ => do
            Except.map (fun _ => ()) (u.usages c.domains "geodetic_crs" auth code)
            pure u) (R2Geodetic me c auth code) := by
      intro k hk hc
      refine r2i_bind r2i_self ?_
      intro u hu
      cases hv : u.usages c.domains "geodetic_crs" auth code with
      | error e => intro r e; cases e
      | ok y =>
        intro r e; cases e
        refine ⟨s, t, u, da, dc, ca, cc, _, hd, ht, hc, hu, hv, ?_⟩
        exact r2_cast ((r2_q (r2_sep (r2_q (r2_sep (r2_q (r2_sep (r2_q (r2_sep (((r2_q (r2_sep (r2_q (r2_sep (r2_q (r2_lit _ _ (m := 0) (by decide)) _)) _)) _).append
          (r2_lit _ _ (m := 2) (by decide))).append (r2_lit k _ hk))) _)) _)) _)) _).append (r2_lit _ _ (m := 2) (by decide))) (by simp)
    clear hd ht
    have three : Int.ofNat c.coordinate_system.axes.size = 3 ↔ c.coordinate_system.axes.size = 3 :=
      ⟨fun h => Int.ofNat.inj h, fun h => by rw [h]; rfl⟩
    cases c with
    | Geographic g =>
      dsimp only
      split
      · exact fin _ (by decide) (by unfold r2_geodetic_type; split <;> simp_all)
      · exact fin _ (by decide) (by unfold r2_geodetic_type; split <;> simp_all)
    | Geocentric g =>
      dsimp only
      split
      · rename_i h
        exact fin _ (by decide) (by unfold r2_geodetic_type; rw [three.1 h]; rfl)
      · exact r2i_throw_bind
    | Spherical g => exact r2i_throw_bind
  · intro j hj
    cases he : c.datum_ensemble with
    | some e =>
      r2_match
      r2_let object ho
      subst ho
      refine r2i_bind r2i_self ?_
      intro found hf
      cases found with
      | some known =>
        exact hj me known (.inl ⟨e, he, .inl ⟨hf, rfl⟩⟩)
      | none =>
        r2_beta
        r2_match
        refine r2i_any fun dc => ?_
        refine r2i_bind r2i_self ?_
        intro s hs
        exact hj s (auth, dc) (.inl ⟨e, he, .inr ⟨hf, rfl, hs⟩⟩)
    | none =>
      r2_match
      cases hd : c.datum with
      | some d =>
        r2_match
        r2_let object ho
        subst ho
        refine r2i_bind r2i_self ?_
        intro found hf
        cases found with
        | some known =>
          exact hj me known (.inr ⟨he, d, hd, .inl ⟨hf, rfl⟩⟩)
        | none =>
          r2_beta
          r2_match
          refine r2i_any fun dc => ?_
          refine r2i_bind r2i_self ?_
          intro s hs
          exact hj s (auth, dc) (.inr ⟨he, d, hd, .inr ⟨hf, rfl, hs⟩⟩)
      | none => exact r2i_throw_bind

/-- Every geodetic CRS written: its ensemble, or else its datum, as the database has it or just written under the authority of the CRS,
its axis system, then one row of 11 values, the columns of the table, whatever the names hold, then the usages; only a geographic CRS,
or a geocentric one with three axes. -/
theorem r2_geodetic_crs (w v : Writer α) (c : model.GeodeticCRS α) (auth code : String) (h : w.geodetic c auth code = .ok v) :
    R2Geodetic w c auth code v := r2_geodetic w c auth code v h

end ProjModel.R2Insert
