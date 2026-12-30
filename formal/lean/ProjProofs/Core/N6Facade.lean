import ProjProofs.LemmasC
import ProjModel.Gen.api.transformer
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.s19
import ProjModel.Gen.proj.s16
import ProjModel.Gen.proj.s08

/-! # `proj`, `api::transformer`: what an object made is made of

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Facade

open LotC

variable {α : Type} [Num α]

theorem guard_ok {ε β : Type} {c : Prop} [Decidable c] {e : ε} {k : Unit → Except ε β} {r : β}
    (h : (if c then (throw e : Except ε PUnit) >>= k else k ()) = .ok r) : ¬ c ∧ k () = .ok r := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

theorem of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | ok b => cases h; rfl
  | error e => cases h

theorem of_toOption {ε β : Type} {x : Except ε β} {a : β} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok b => cases h; rfl
  | error e => cases h

/-! ## `Proj` -/

/-- An object made from a text keeps this text, which is not blank. It is a single CRS without a pipeline, or an
operation that `Operation::create` made from this same text; never a pair of CRS. -/
theorem n6_proj_new (d : String) (p : Gen.proj.Proj α) (h : Gen.proj.Proj.new (α := α) d = .ok p) :
    p.definition = d ∧ (Rs.trim d).isEmpty = false ∧ p.area = none ∧ p.epoch = none ∧ p.known = false ∧
      ((p.body = .Single ∧ p.pipeline = none ∧ (Gen.proj.is_epsg (α := α) d = true ∨ Gen.crs_text.is_crs_text (α := α) d = true)) ∨
        ∃ op, p.body = .Native op ∧ Gen.engine.Operation.create (α := α) d = .ok op ∧ p.pipeline = some (Gen.iso19111.pipeline.Pipeline.parse (α := α) d)) := by
  have key : (Rs.trim d).isEmpty = false ∧ ((p = Gen.proj.built (α := α) .Single d none ∧ (Gen.proj.is_epsg (α := α) d = true ∨ Gen.crs_text.is_crs_text (α := α) d = true)) ∨
      ∃ op, p = { Gen.proj.built (α := α) (.Native op) d none with pipeline := some (Gen.iso19111.pipeline.Pipeline.parse (α := α) d) } ∧
        Gen.engine.Operation.create (α := α) d = .ok op) := by
    unfold Gen.proj.Proj.new at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    extract_lets jb ja at h
    have hb : ∀ u, jb u = .ok p → p = Gen.proj.built (α := α) .Single d none := fun _ h => (Except.ok.inj h).symm
    clear_value jb
    split at h
    · cases h
    next c =>
    refine ⟨by simpa using c, ?_⟩
    unfold ja at h
    beta_reduce at h
    clear ja
    split at h
    · next c1 =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact .inl ⟨(Except.ok.inj h).symm, .inl c1⟩
    split at h
    · next c2 =>
      refine .inl ⟨?_, .inr c2⟩
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact hb _ h
      · exact hb _ h
    obtain ⟨op, ho, h⟩ := bind_eq_ok h
    exact .inr ⟨op, (Except.ok.inj h).symm, of_mapError ho⟩
  obtain ⟨c, ⟨e, k⟩ | ⟨op, e, k⟩⟩ := key
  · rw [e]; exact ⟨rfl, c, rfl, rfl, rfl, .inl ⟨rfl, rfl, k⟩⟩
  · rw [e]; exact ⟨rfl, c, rfl, rfl, rfl, .inr ⟨op, rfl, k, rfl⟩⟩

/-- A pair of CRS made from two texts: the pair selected for these two, in this order, inside the area given. -/
theorem n6_new_known_crs (s t : String) (area : Option (Gen.proj.Area α)) (p : Gen.proj.Proj α)
    (h : Gen.proj.Proj.new_known_crs (α := α) s t area = .ok p) :
    p.definition = s ++ " -> " ++ t ∧ p.area = area ∧ p.over = .No ∧ ∃ pipe req, p.body = .Iso pipe ∧
      Gen.proj_iso.iso_pipeline_at (α := α) s t .No req = some pipe ∧ req.filter.area_of_interest = Gen.proj.area_of_interest (α := α) area := by
  unfold Gen.proj.Proj.new_known_crs at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · next pipe hp => cases h; exact ⟨rfl, rfl, rfl, pipe, _, rfl, hp, rfl⟩
  · cases h

/-- A pair made from two objects: both are single CRS, the pair is the one selected for their two texts, source first,
with their two epochs and the area given. -/
theorem n6_from_pj (s t p : Gen.proj.Proj α) (area : Option (Gen.proj.Area α)) (o : Option (Array String))
    (h : s.create_crs_to_crs_from_pj t area o = .ok p) :
    s.is_single_crs = true ∧ t.is_single_crs = true ∧ p.definition = s.definition ++ " -> " ++ t.definition ∧ p.area = area ∧
      ∃ pipe req, p.body = .Iso pipe ∧ Gen.proj_iso.iso_pipeline_at (α := α) s.definition t.definition p.over req = some pipe ∧
        req.epochs = (s.epoch, t.epoch) ∧ req.filter.area_of_interest = Gen.proj.area_of_interest (α := α) area := by
  unfold Gen.proj.Proj.create_crs_to_crs_from_pj at h
  obtain ⟨⟨ov, req⟩, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases h
  · next c1 =>
    split at h
    · cases h
    · next c2 =>
      split at h
      · next pipe hp =>
        cases h
        exact ⟨not_not.1 c1, not_not.1 c2, rfl, rfl, pipe, _, rfl, hp, rfl, rfl⟩
      · cases h

/-- A pair of CRS is no single CRS, and it cannot be used as one of the two sides of another pair. -/
theorem n6_pair_is_no_side (s t : Gen.proj.Proj α) (pipe : Gen.proj_iso.IsoPipeline α) (area : Option (Gen.proj.Area α))
    (o : Option (Array String)) (hp : s.body = .Iso pipe ∨ t.body = .Iso pipe) : ∀ p, s.create_crs_to_crs_from_pj t area o ≠ .ok p := by
  intro p h
  obtain ⟨h1, h2, _⟩ := n6_from_pj s t p area o h
  rcases hp with hp | hp
  · unfold Gen.proj.Proj.is_single_crs at h1; rw [hp] at h1; cases h1
  · unfold Gen.proj.Proj.is_single_crs at h2; rw [hp] at h2; cases h2

/-- The object made from an operation of the database holds the PROJ text of this operation. -/
theorem n6_proj_from_operation (b : Gen.proj.ProjBuilder α) (o : Gen.iso19111.model.CoordinateOperation α)
    (db : Gen.iso19111.factory.DatabaseContext α) (p : Gen.proj.Proj α) (h : b.proj_from_operation o db = .ok p) :
    o.export_to_proj_string_with_database db .Single = .ok p.definition ∧ Gen.proj.Proj.new (α := α) p.definition = .ok p := by
  unfold Gen.proj.ProjBuilder.proj_from_operation at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  have h : Gen.proj.Proj.new (α := α) d = .ok p := h
  have e := (n6_proj_new d p h).1
  rw [e]
  exact ⟨of_mapError hd, h⟩

/-- What is told of an object: the inverse is said to be there only when it is; the accuracy is never known; the text is
the definition the object gives, and a pair not used yet gives nothing but words to say so. -/
theorem n6_proj_info (p : Gen.proj.Proj α) :
    p.proj_info.accuracy = -1.0 ∧ p.proj_info.definition = p.def'.toOption ∧ (p.proj_info.has_inverse = true → p.has_inverse = true) ∧
      ((∀ op, p.body ≠ .Native op) → p.def'.toOption = some "unavailable until proj_trans is called" →
        p.proj_info.id' = some "unknown" ∧ p.proj_info.has_inverse = false) := by
  unfold Gen.proj.Proj.proj_info
  simp only [id_run, id_pure]
  split
  · next h =>
    refine ⟨rfl, rfl, id, fun hn => ?_⟩
    exfalso
    cases hb : p.body with
    | Native op => exact absurd hb (hn op)
    | Iso x => rw [hb] at h; cases h
    | Single => rw [hb] at h; cases h
  · refine ⟨rfl, rfl, fun h => (Bool.and_eq_true_iff.1 h).2, fun _ hd => ?_⟩
    simp [hd]

/-- The area used to select a pair is the one given, when it is a box that is accepted; else there is none. -/
theorem n6_area_of_interest (a : Option (Gen.proj.Area α)) (b : Gen.iso19111.model.BoundingBox α) :
    Gen.proj.area_of_interest (α := α) a = some b ↔
      ∃ x, a = some x ∧ Gen.iso19111.model.BoundingBox.create (α := α) x.west x.south x.east x.north = .ok b := by
  unfold Gen.proj.area_of_interest
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, of_toOption h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by dsimp only; rw [h]; rfl⟩

/-! ## `Transformer` -/

/-- The point given to the operation, and the one given back, for the two sides of a way. -/
def into (p : Gen.api.point.Point α) (s : Gen.api.transformer.Swap) : Gen.engine.Coord α :=
  { x := if s = .Swapped then p.y else p.x, y := if s = .Swapped then p.x else p.y, z := p.z, t := if Num.isInfinite p.t = true then 0.0 else p.t }

def back (c : Gen.engine.Coord α) (t : α) (s : Gen.api.transformer.Swap) : Gen.api.point.Point α :=
  { x := if s = .Swapped then c.y else c.x, y := if s = .Swapped then c.x else c.y, z := c.z, t := if Num.isInfinite t = true then t else c.t }

theorem run_iff (f : Gen.api.transformer.Transformer α) (p q : Gen.api.point.Point α) (w : Gen.proj.Direction) :
    f.run p w = .ok q ↔ (Num.isFinite p.x = true ∧ Num.isFinite p.y = true ∧ Num.isFinite p.z = true ∧ Num.isNan p.t = false) ∧
      ∃ out, f.map (into p (f.swaps w).1) w = .ok out ∧ q = back out p.t (f.swaps w).2 := by
  have fc : ∀ c t s, Gen.api.transformer.from_coord (α := α) c t s = back c t s := by
    intro c t s; unfold Gen.api.transformer.from_coord back; cases s <;> rfl
  unfold Gen.api.transformer.Transformer.run Gen.api.transformer.to_coord
  dsimp only
  by_cases h : (((Num.isFinite p.x = true ∧ Num.isFinite p.y = true) ∧ Num.isFinite p.z = true) ∧ ¬ Num.isNan p.t = true)
  · rw [if_neg (not_not.2 h)]
    have e : (if (f.swaps w).1 = .Swapped then (p.y, p.x) else (p.x, p.y)) =
        (if (f.swaps w).1 = .Swapped then p.y else p.x, if (f.swaps w).1 = .Swapped then p.x else p.y) := by split <;> rfl
    rw [e]
    show (f.map (into p (f.swaps w).1) w >>= fun out => (pure (Gen.api.transformer.from_coord (α := α) out p.t (f.swaps w).2) : Except _ _)) = .ok q ↔ _
    constructor
    · intro k
      obtain ⟨out, h1, h2⟩ := bind_eq_ok k
      cases h2
      exact ⟨⟨h.1.1.1, h.1.1.2, h.1.2, by simpa using h.2⟩, out, h1, fc _ _ _⟩
    · rintro ⟨_, out, h1, h2⟩
      rw [h1, except_bind_ok, h2, fc]; rfl
  · rw [if_pos h]
    constructor
    · intro k; cases k
    · rintro ⟨⟨a, b, c, d⟩, _⟩; exact absurd ⟨⟨⟨a, b⟩, c⟩, by simp [d]⟩ h

/-- A point is transformed exactly when its three coordinates are finite, its time is a number or infinite, and the
operation takes it; the answer is the one of the operation, with the axes of each side exchanged when they must be, and
a time that was infinite is given back as it was. -/
theorem n6_transformer_forward (f : Gen.api.transformer.Transformer α) (p q : Gen.api.point.Point α) :
    f.forward p = .ok q ↔ (Num.isFinite p.x = true ∧ Num.isFinite p.y = true ∧ Num.isFinite p.z = true ∧ Num.isNan p.t = false) ∧
      ∃ out, f.map (into p (f.swaps .Forward).1) .Forward = .ok out ∧ q = back out p.t (f.swaps .Forward).2 := run_iff f p q .Forward

/-- The same in the other way, and the sides are exchanged: the axes of the target are read, those of the source written. -/
theorem n6_transformer_inverse (f : Gen.api.transformer.Transformer α) (p q : Gen.api.point.Point α) :
    f.inverse p = .ok q ↔ (Num.isFinite p.x = true ∧ Num.isFinite p.y = true ∧ Num.isFinite p.z = true ∧ Num.isNan p.t = false) ∧
      ∃ out, f.map (into p (f.swaps .Forward).2) .Inverse = .ok out ∧ q = back out p.t (f.swaps .Forward).1 := by
  have e : f.swaps .Inverse = ((f.swaps .Forward).2, (f.swaps .Forward).1) := by
    unfold Gen.api.transformer.Transformer.swaps
    simp only [id_run, id_pure]
    split <;> rfl
  have := run_iff f p q .Inverse
  rw [e] at this
  exact this

/-- Between two CRS whose axes are not exchanged, an operation that undoes itself on a point gives the point back through
the transformer too, with its time. -/
theorem n6_transformer_round_trip (f : Gen.api.transformer.Transformer α) (p q : Gen.api.point.Point α)
    (h : f.forward p = .ok q) (hq : Num.isFinite q.x = true ∧ Num.isFinite q.y = true ∧ Num.isFinite q.z = true) (ht : Num.isInfinite p.t = false)
    (hq' : Num.isNan q.t = false ∧ Num.isInfinite q.t = false)
    (undo : ∀ b, f.map (into p (f.swaps .Forward).1) .Forward = .ok b → f.map b .Inverse = .ok (into p (f.swaps .Forward).1)) : f.inverse q = .ok p := by
  obtain ⟨hp, out, h1, h2⟩ := (n6_transformer_forward f p q).1 h
  have h3 : out = into q (f.swaps .Forward).2 := by
    have ht' : q.t = out.t := by rw [h2]; unfold back; simp [ht]
    have hi := hq'.2
    unfold into
    simp only [hi, ht', Bool.false_eq_true, if_false]
    rw [h2]; unfold back
    have hi' : Num.isInfinite out.t = false := by rw [← ht']; exact hi
    simp only [hi', ht, Bool.false_eq_true, if_false]
    cases (f.swaps .Forward).2 <;> rfl
  rw [n6_transformer_inverse]
  refine ⟨⟨hq.1, hq.2.1, hq.2.2, hq'.1⟩, into p (f.swaps .Forward).1, ?_, ?_⟩
  · rw [← h3]; exact undo out h1
  · unfold back into
    simp only [hq'.2, ht, Bool.false_eq_true, if_false]
    cases (f.swaps .Forward).1 <;> rfl

end ProjModel.N6Facade
