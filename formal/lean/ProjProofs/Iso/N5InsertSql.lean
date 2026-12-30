import ProjProofs.Iso.M2Writer
import ProjProofs.Iso.M2Quote

/-! # `iso19111::insert`: every text given is one INSERT, run by the database

A text of SQL is read here character by character, apart from the writer: outside quotes a semicolon ends the statement,
and nothing may follow it. Whatever names the objects hold, a quote or a semicolon in them stays inside its quotes. -/

namespace ProjModel.N5InsertSql

open ProjModel Gen.iso19111 Gen.iso19111.insert Gen.iso19111.insert.M2

variable {α : Type} [Num α]

/-- Where a reader of SQL stands: out of quotes, inside quotes, after the semicolon. -/
inductive At where
  | out
  | inside
  | done
deriving DecidableEq

/-- One reading of a text: `none` when something follows the semicolon that ended the statement. -/
def scan : At → List Char → Option At
  | a, [] => some a
  | .out, c :: r => if c = '\'' then scan .inside r else if c = ';' then scan .done r else scan .out r
  | .inside, c :: r => if c = '\'' then scan .out r else scan .inside r
  | .done, _ :: _ => none

theorem scan_append (b c : At) (s t : List Char) : ∀ a, scan a s = some b → scan b t = some c → scan a (s ++ t) = some c := by
  induction s with
  | nil => intro a h k; cases a <;> cases h <;> exact k
  | cons x s ih =>
    intro a h k
    cases a with
    | done => cases h
    | out =>
      simp only [scan, List.cons_append] at h ⊢
      split_ifs at h ⊢ <;> exact ih _ h k
    | inside =>
      simp only [scan, List.cons_append] at h ⊢
      split_ifs at h ⊢ <;> exact ih _ h k

variable (α) in
/-- `Run a s b`: reading `s` goes from `a` to `b`. The text of a number is taken to have neither quote nor semicolon. -/
inductive Run : At → String → At → Prop
  | text {a b : At} {s : String} (h : scan a s.toList = some b) : Run a s b
  | number (x : α) : Run .out (insert.number x) .out
  | fixed (n : ℕ) (x : α) : Run .out (Num.fixed n x) .out
  | whole (i : ℤ) : Run .out (toString i) .out
  | append {a b c : At} {s t : String} (h : Run a s b) (k : Run b t c) : Run a (s ++ t) c

/-- A quoted text, whatever it holds, never leaves its quotes. -/
theorem quote_inside (t : String) : Run α .inside (quote (α := α) t) .inside := by
  refine .text ?_
  unfold quote
  rw [replace_char]
  induction t.toList with
  | nil => rfl
  | cons c l ih =>
    by_cases h : c = '\''
    · subst h
      have e : sub '\'' "''".toList ('\'' :: l) = '\'' :: '\'' :: sub '\'' "''".toList l := by simp [sub]
      rw [e]; simpa [scan] using ih
    · have e : sub '\'' "''".toList (c :: l) = c :: sub '\'' "''".toList l := by simp [sub, h]
      rw [e]; simpa [scan, h] using ih

theorem optional_out (t : Option String) : Run α .out (insert.optional (α := α) t) .out := by
  cases t with
  | none => exact .text (s := "NULL") rfl
  | some t => exact .append (.append (.text (b := .inside) rfl) (quote_inside t)) (.text rfl)

theorem or_null {β : Type} (o : Option β) (f : β → String) (h : ∀ x, Run α .out (f x) .out) (d : String) (hd : d = "NULL") :
    Run α .out ((Option.map f o).getD d) .out := by
  subst hd
  cases o with
  | none => exact .text (s := "NULL") rfl
  | some x => exact h x

theorem unit_type_inside (k : model.UnitKind) (t : String) (h : unit_database_type (α := α) k = some t) :
    Run α .inside t .inside := by
  cases k <;> cases h <;> exact .text rfl

variable (α) in
/-- One INSERT: it starts so, its quotes are closed, its one semicolon out of quotes is its last character. -/
def Insert (q : String) : Prop := Run α .out q .done ∧ "INSERT INTO ".toList <+: q.toList

theorem pre_append {p : List Char} {s t : String} (h : p <+: s.toList) : p <+: (s ++ t).toList := by
  rw [String.toList_append]; exact h.trans (List.prefix_append _ _)

/-- `b` is `a` with statements added at the end, each one an INSERT that the database of `a` ran. -/
def Runs (a b : Writer α) : Prop :=
  b.db = a.db ∧ b.allowed = a.allowed ∧ b.components = a.components ∧
    ∃ l, b.statements.toList = a.statements.toList ++ l ∧ ∀ q ∈ l, Insert α q ∧ a.db.execute_batch q = .ok ()

theorem Runs.refl (a : Writer α) : Runs a a := ⟨rfl, rfl, rfl, [], by simp, by simp⟩

theorem Runs.trans {a b c : Writer α} (h : Runs a b) (k : Runs b c) : Runs a c := by
  obtain ⟨h1, h2, h3, l, h4, h5⟩ := h
  obtain ⟨k1, k2, k3, m, k4, k5⟩ := k
  refine ⟨k1.trans h1, k2.trans h2, k3.trans h3, l ++ m, by rw [k4, h4, List.append_assoc], ?_⟩
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact h5 q hq
  · rw [← h1]; exact k5 q hq

variable {w s : Writer α}

theorem push_runs (h : Runs w s) (q : String) (hq : Insert α q) : Ens (s.push q) (Runs w) := by
  intro r e
  obtain ⟨g, rfl⟩ := push_ok q r e
  exact h.trans ⟨rfl, rfl, rfl, [q], by simp, by simpa using ⟨hq, g⟩⟩

/-- What a loop keeps: every writer in its state comes from `w`. -/
class Holds (α : Type) (σ : Type) where
  inv : Writer α → σ → Prop
instance (priority := low) {α σ : Type} : Holds α σ := ⟨fun _ _ => True⟩
instance : Holds α (Writer α) := ⟨Runs⟩
instance {α σ τ : Type} [Holds α σ] [Holds α τ] : Holds α (σ × τ) := ⟨fun w s => Holds.inv w s.1 ∧ Holds.inv w s.2⟩
instance {α σ : Type} [Holds α σ] : Holds α (Option σ) := ⟨fun w s => ∀ r, s = some r → Holds.inv w r⟩

theorem holds_writer (a b : Writer α) : Holds.inv a b = Runs a b := rfl
section
omit [Num α]
theorem holds_prod {σ τ : Type} [Holds α σ] [Holds α τ] (w : Writer α) (s : σ × τ) :
    Holds.inv w s = (Holds.inv w s.1 ∧ Holds.inv w s.2) := rfl
theorem holds_option {σ : Type} [Holds α σ] (w : Writer α) (s : Option σ) :
    Holds.inv w s = ∀ r, s = some r → Holds.inv w r := rfl
theorem holds_string (w : Writer α) (s : String) : Holds.inv w s = True := rfl
theorem holds_unit (w : Writer α) (s : Unit) : Holds.inv w s = True := rfl
theorem holds_array {σ : Type} (w : Writer α) (s : Array σ) : Holds.inv w s = True := rfl
end

theorem of_self (h : Holds.inv w s) : Runs w s := h
theorem of_fst {σ : Type} {p : Writer α × σ} [Holds α σ] (h : Holds.inv w p) : Runs w p.1 := h.1
theorem of_snd {σ : Type} {p : σ × Writer α} [Holds α σ] (h : Holds.inv w p) : Runs w p.2 := h.2
theorem to_self (h : Runs w s) : Holds.inv w s := h
theorem to_fst (h : Runs w s) (b : String) : Holds.inv w (s, b) := ⟨h, trivial⟩
theorem to_snd {τ : Type} (h : Runs w s) (b : Array τ) : Holds.inv w (b, s) := ⟨trivial, h⟩
omit [Num α] in
theorem to_yield {σ : Type} [Holds α σ] {p : σ} (h : Holds.inv w p) : Holds.inv w (ForInStep.yield p).value := h

macro "held5" : tactic => `(tactic| with_reducible first
  | assumption
  | exact of_self (by assumption)
  | exact of_fst (by assumption)
  | exact of_snd (by assumption))

macro "holds5" : tactic => `(tactic| first
  | held5
  | (with_reducible refine to_yield (to_self ?_); held5)
  | (with_reducible refine to_yield (to_fst ?_ _); held5)
  | (with_reducible refine to_yield (to_snd ?_ _); held5)
  | (with_reducible refine to_self ?_; held5)
  | (with_reducible refine to_fst ?_ _; held5)
  | (with_reducible refine to_snd ?_ _; held5)
  | (simp only [holds_writer, holds_prod, holds_option, holds_string, holds_unit, holds_array, value_yield, value_done,
      and_true, true_and, reduceCtorEq, false_implies, implies_true, Option.some.injEq, forall_eq', *]; done)
  | (simp_all only [holds_writer, holds_prod, holds_option, holds_string, holds_unit, holds_array, value_yield, value_done,
      and_true, true_and, reduceCtorEq, false_implies, implies_true, Option.some.injEq, forall_eq']; done))

syntax "sql5" : tactic
macro_rules | `(tactic| sql5) => `(tactic| (
  refine ⟨?_, ?_⟩
  · repeat' first
      | with_reducible assumption
      | with_reducible exact quote_inside _
      | with_reducible apply Run.append
      | with_reducible exact optional_out _
      | with_reducible exact Run.number _
      | with_reducible exact Run.fixed _ _
      | with_reducible exact Run.whole _
      | with_reducible exact or_null _ _ (fun _ => Run.fixed _ _) _ rfl
      | with_reducible exact or_null _ _ (fun _ => Run.number _) _ rfl
      | with_reducible exact unit_type_inside _ _ (by assumption)
      | exact Run.text (b := .inside) (by decide)
      | exact Run.text (b := .out) (by decide)
      | exact Run.text (b := .done) (by decide)
      | split
  · repeat' first
      | with_reducible refine pre_append ?_
      | decide))

syntax "call5" : tactic
set_option hygiene false in
macro_rules | `(tactic| call5) => `(tactic| (with_reducible refine push_runs ?_ _ ?_) <;> [holds5; sql5])
set_option hygiene false in
macro_rules | `(tactic| call5) => `(tactic| (with_reducible refine Ens.bind (P := Runs w) (push_runs ?_ _ ?_) ?_) <;> [holds5; sql5; intro _ _])

set_option hygiene false in
macro "steps5" : tactic => `(tactic|
  repeat' first
    | (with_reducible exact Ens.throw)
    | (with_reducible refine Ens.pure ?_; holds5)
    | call5
    | (with_reducible refine Ens.bind (Ens.array _ _ (Holds.inv w) _ (by holds5) ?_) ?_ <;> intro _ _)
    | (with_reducible intro _)
    | (dsimp only)
    | split
    | (with_reducible refine Ens.any ?_; intro _))

theorem n5_celestial_body_runs (h : Runs w s) (a : α) (n b c : String) :
    Ens (s.celestial_body a n b c) fun r => Runs w r.2 := by
  unfold Writer.celestial_body
  steps5

theorem n5_unit_runs (h : Runs w s) (u : model.UnitOfMeasure α) (owner : String) :
    Ens (s.unit u owner) fun r => Runs w r.2 := by
  unfold Writer.unit
  steps5

theorem usage_unknown (a t c u : String) (ht : Run α .inside t .inside) :
    Insert α ("INSERT INTO usage VALUES('" ++ (quote (α := α) a) ++ "','" ++ (quote (α := α) u) ++ "','" ++ t ++ "','" ++
      (quote (α := α) a) ++ "','" ++ (quote (α := α) c) ++ "','PROJ','EXTENT_UNKNOWN','PROJ','SCOPE_UNKNOWN');") := by
  sql5

theorem usage_known (a t c u x1 x2 x3 x4 : String) (ht : Run α .inside t .inside) :
    Insert α ("INSERT INTO usage VALUES('" ++ (quote (α := α) a) ++ "','" ++ (quote (α := α) u) ++ "','" ++ t ++ "','" ++
      (quote (α := α) a) ++ "','" ++ (quote (α := α) c) ++ "','" ++ (quote (α := α) x1) ++ "','" ++ (quote (α := α) x2) ++
      "','" ++ (quote (α := α) x3) ++ "','" ++ (quote (α := α) x4) ++ "');") := by
  sql5

theorem scope_new (a c t : String) :
    Insert α ("INSERT INTO scope VALUES('" ++ (quote (α := α) a) ++ "','" ++ (quote (α := α) c) ++ "','" ++
      (quote (α := α) t) ++ "',0);") := by
  sql5

theorem extent_new (a c t : String) (x1 x2 x3 x4 : α) :
    Insert α ("INSERT INTO extent VALUES('" ++ (quote (α := α) a) ++ "','" ++ (quote (α := α) c) ++ "','" ++
      (quote (α := α) t) ++ "','" ++ (quote (α := α) t) ++ "'," ++ (insert.number x1) ++ "," ++ (insert.number x2) ++ "," ++
      (insert.number x3) ++ "," ++ (insert.number x4) ++ ",0);") := by
  sql5

macro_rules | `(tactic| sql5) => `(tactic| with_reducible first
  | exact usage_unknown _ _ _ _ (by assumption)
  | exact usage_known _ _ _ _ _ _ _ _ (by assumption)
  | exact scope_new _ _ _
  | exact extent_new _ _ _ _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem n5_usages_runs (h : Runs w s) (d : Array (model.ObjectDomain α)) (a b c : String) (hb : Run α .inside b .inside) :
    Ens (s.usages d b a c) (Runs w) := by
  unfold Writer.usages
  steps5

omit [Num α] in
theorem map_failed {x : Except model.FactoryError (Writer α)} {e : model.FactoryError} {f : Writer α → Unit} {β : Type}
    {k : Unit → Except model.FactoryError β} {Q : β → Prop} (h : x = .error e) : Ens (Except.map f x >>= k) Q := by
  subst h; intro r g; cases g

set_option hygiene false in
macro_rules | `(tactic| call5) => `(tactic| (with_reducible refine Ens.bind (P := fun r => Runs w r.2) (n5_unit_runs ?_ _ _) ?_) <;> [holds5; intro _ _])
set_option hygiene false in
macro_rules | `(tactic| call5) => `(tactic| (with_reducible refine Ens.bind (P := fun r => Runs w r.2) (n5_celestial_body_runs ?_ _ _ _ _) ?_) <;> [holds5; intro _ _])
set_option hygiene false in
macro_rules | `(tactic| call5) => `(tactic| (with_reducible refine Ens.bind (P := Runs w) (n5_usages_runs ?_ _ _ _ _ ?_) ?_) <;> [holds5; (first | assumption | exact Run.text (by decide)); intro _ _])
macro_rules | `(tactic| call5) => `(tactic| (with_reducible exact map_failed (by assumption)))
macro_rules | `(tactic| call5) => `(tactic| ((with_reducible refine Ens.pure ?_); refine n5_usages_runs ?_ _ _ _ _ ?_ _ (by assumption)) <;> [holds5; exact Run.text (by decide)])

theorem cs_inside (c : model.CoordinateSystem α) (t : String) (h : (match c with
    | .Ellipsoidal _ => some "ellipsoidal" | .Cartesian _ => some "Cartesian" | .Vertical _ => some "vertical"
    | _ => none) = some t) : Run α .inside t .inside := by
  cases c <;> cases h <;> exact Run.text (by decide)

theorem n5_vertical_datum_runs (h : Runs w s) (d : model.VerticalReferenceFrame α) (a b : String) :
    Ens (s.vertical_datum d a b) (Runs w) := by
  unfold Writer.vertical_datum
  steps5

theorem n5_prime_meridian_runs (h : Runs w s) (d : model.PrimeMeridian α) (a b : String) :
    Ens (s.prime_meridian d a b) (Runs w) := by
  unfold Writer.prime_meridian
  steps5

theorem n5_ellipsoid_runs (h : Runs w s) (d : model.Ellipsoid α) (a b : String) :
    Ens (s.ellipsoid d a b) (Runs w) := by
  unfold Writer.ellipsoid
  steps5

set_option hygiene false in
macro_rules | `(tactic| call5) => `(tactic| (with_reducible refine Ens.bind (P := Runs w) (n5_ellipsoid_runs ?_ _ _ _) ?_) <;> [holds5; intro _ _])
set_option hygiene false in
macro_rules | `(tactic| call5) => `(tactic| (with_reducible refine Ens.bind (P := Runs w) (n5_prime_meridian_runs ?_ _ _ _) ?_) <;> [holds5; intro _ _])

/-- A geodetic datum with its ellipsoid and its meridian: only INSERTs are added, each run by the database. -/
theorem n5_geodetic_datum_runs (h : Runs w s) (d : model.GeodeticReferenceFrame α) (a b : String) :
    Ens (s.geodetic_datum d a b) (Runs w) := by
  unfold Writer.geodetic_datum
  steps5

macro_rules | `(tactic| call5) => `(tactic| ((with_reducible refine Ens.pure ?_); first
  | (refine n5_geodetic_datum_runs ?_ _ _ _ _ (by assumption); holds5)
  | (refine n5_vertical_datum_runs ?_ _ _ _ _ (by assumption); holds5)))

/-- A datum: geodetic or vertical, an engineering one is refused. -/
theorem n5_statements_of_datum_runs (h : Runs w s) (d : model.Datum α) (a b : String) :
    Ens (s.statements_of_datum d a b) (Runs w) := by
  unfold Writer.statements_of_datum
  steps5

end ProjModel.N5InsertSql
