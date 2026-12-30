import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.wkt.s16

/-! # The tables of the grammar, the names of ESRI and the entry of the reader -/

namespace ProjModel.Q2Entry

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem q2_map_ok {ε β γ : Type} {x : Except ε β} {f : β → γ} {c : γ} (h : Except.map f x = .ok c) : ∃ b, x = .ok b ∧ f b = c := by
  cases x with
  | error e => cases h
  | ok b => cases h; exact ⟨b, rfl, rfl⟩

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)


private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h

private theorem q2_loop {ι σ : Type} (l : Array ι) (f : ι → σ → Id (ForInStep σ)) (P : σ → Prop)
    (h : ∀ a ∈ l, ∀ s, P s → ∃ s', f a s = .yield s' ∧ P s') (s : σ) (hs : P s) : P (forIn (m := Id) l s f) := by
  rw [← Array.forIn_toList]
  replace h : ∀ a ∈ l.toList, ∀ s, P s → ∃ s', f a s = .yield s' ∧ P s' := fun a ha => h a (Array.mem_toList_iff.mp ha)
  generalize l.toList = l at h
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    rw [List.forIn_cons]
    obtain ⟨s', e, hp⟩ := h a (by simp) s hs
    rw [e]
    exact ih s' hp fun b hb => h b (by simp [hb])

/-- The tables of the grammar give an action only from an entry that belongs to this symbol, inside the table. -/
theorem q2_tables_action (t : wkt_grammar.Tables) (s y a : Int) (h : wkt_grammar.Tables.action (α := α) t s y = some a) :
    wkt_grammar.cell (α := α) t.yypact s ≠ t.yypact_ninf ∧ 0 ≤ wkt_grammar.cell (α := α) t.yypact s + y ∧
      wkt_grammar.cell (α := α) t.yypact s + y ≤ t.yylast ∧ wkt_grammar.cell (α := α) t.yycheck (wkt_grammar.cell (α := α) t.yypact s + y) = y ∧
      a = wkt_grammar.cell (α := α) t.yytable (wkt_grammar.cell (α := α) t.yypact s + y) := by
  unfold wkt_grammar.Tables.action at h
  dsimp only [Id.run, pure] at h
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  refine q2_ite h (fun e h => ?_) (fun _ h => by cases h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  cases h
  exact ⟨k, e.1.1, e.1.2, e.2, rfl⟩

/-- Whatever the state of the tables, the message of a refused text starts with `syntax error`; it names what was read when something
was read. -/
theorem q2_syntax_error (t : wkt_grammar.Tables) (s y : Int) :
    wkt_grammar.Tables.syntax_error (α := α) t s y = "syntax error" ∨
      ∃ r, wkt_grammar.Tables.syntax_error (α := α) t s y = "syntax error, unexpected " ++ r := by
  unfold wkt_grammar.Tables.syntax_error
  dsimp only [Id.run, pure, bind]
  have fin : ∀ (l : Array (Int × String)) (u : String), ∃ r,
      (forIn (m := Id) l ("syntax error, unexpected " ++ u) fun x m =>
        ForInStep.yield (m ++ (if x.1 = (0 : Int) then ", expecting " else " or ") ++ x.2)) = "syntax error, unexpected " ++ r := by
    intro l u
    refine q2_loop l _ (fun m => ∃ r, m = "syntax error, unexpected " ++ r) ?_ _ ⟨u, rfl⟩
    rintro x hx m ⟨r, rfl⟩
    exact ⟨_, rfl, _, by rw [String.append_assoc, String.append_assoc]⟩
  split
  · split
    · split
      · next hh => exact .inr (fin _ _)
      · exact .inl rfl
    · split
      · exact .inr (fin _ _)
      · exact .inl rfl
  · exact .inl rfl

/-- The measure found for a parameter of the Adams square projection is that of a parameter of the conversion, under this name or an
equivalent one. -/
theorem q2_adams_measure (c : Conversion α) (n : String) (m : Measure α) (h : buildop.adams_measure (α := α) c n = some m) :
    ∃ x ∈ c.parameters, x.value = .Measure m ∧
      (equiv.equivalent_name (α := α) x.name n = true ∨ equiv.are_equivalent_parameters (α := α) x.name n = true) := by
  unfold buildop.adams_measure at h
  obtain ⟨x, hx, h⟩ := Array.exists_of_findSome?_eq_some h
  refine ⟨x, hx, ?_⟩
  dsimp only [Id.run, pure] at h
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  split at h
  · next v e => cases h; exact ⟨e, by simpa only [not_not, Bool.or_eq_true] using k⟩
  · cases h

/-- Two conversions found equivalent, but for the strict criterion, have equivalent methods; an inverse is compared as an inverse. -/
theorem q2_conversion_equivalent (s o : Conversion α) (k : equiv.Equivalence) (hk : k ≠ .Strict)
    (h : Conversion.is_equivalent_to_with (α := α) s o k = true) :
    OperationMethod.is_equivalent_to_with (α := α) (Conversion.exposed_method (α := α) s) (Conversion.exposed_method (α := α) o) k = true := by
  unfold Conversion.is_equivalent_to_with at h
  generalize equiv.conversion_equivalent.deep (α := α) Rs.loopFuel = d at h
  unfold Conversion.is_equivalent_to_with.once at h
  dsimp only [Id.run, pure] at h
  refine q2_ite h (fun e _ => absurd e hk) (fun _ h => ?_)
  exact q2_ite h (fun _ h => by cases h) (fun e _ => not_not.mp e)

/-- The old names of ESRI are looked for by identifier only: a CRS or a datum with none has no old name. -/
theorem q2_esri_old_names (x : Identified α) (t n : String) (db : factory.DatabaseContext α) (h : x.identifiers = #[]) :
    wkt.esri_crs_epsg_old_name (α := α) x t n db = none ∧ wkt.esri_datum_epsg_old_name (α := α) x db = none := by
  unfold wkt.esri_crs_epsg_old_name wkt.esri_datum_epsg_old_name
  rw [h]
  exact ⟨rfl, rfl⟩

/-- WGS 84 has the names of ESRI whatever the database, two for its two numbers of axes. -/
theorem q2_esri_geographic_name (x : Identified α) (k : Int) (f : wkt.WktFormatter α) (h : x.name = "WGS 84") :
    wkt.esri_geographic_name (α := α) x k f = if k = 3 then "WGS_1984_3D" else "GCS_WGS_1984" := by
  unfold wkt.esri_geographic_name
  simp only [h, Id.run, pure, ite_true]

/-- The canonical form of a name is made character by character: that of two names put end to end is their two forms end to end. -/
theorem q2_canonical_name (a b : String) :
    parammap.canonical_name (α := α) (a ++ b) = parammap.canonical_name (α := α) a ++ parammap.canonical_name (α := α) b := by
  unfold parammap.canonical_name Rs.chars
  rw [← String.ofList_append]
  congr 1
  simp

/-- An object is read from a text only when the text starts with a well-formed node; a node `ID` gives an identifier and nothing
else. -/
theorem q2_build_from_wkt (p q : WktParser α) (s : String) (o : WktObject α) (h : WktParser.build_from_wkt (α := α) p s = .ok (o, q)) :
    ∃ r i, parse_node (α := α) s 0 0 = .ok (r, i) ∧ (ci_eq (α := α) r.value "ID" = true → ∃ x, o = .Identifier x) := by
  unfold WktParser.build_from_wkt at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_from_wkt.once at h
  obtain ⟨⟨r, i⟩, hr, h⟩ := q2_bind_ok h
  refine ⟨r, i, hr, fun k => ?_⟩
  dsimp only at h
  rw [ite_eq_left k] at h
  obtain ⟨⟨x, p1⟩, -, h⟩ := q2_bind_ok h
  cases h
  exact ⟨x, rfl⟩

end ProjModel.Q2Entry
