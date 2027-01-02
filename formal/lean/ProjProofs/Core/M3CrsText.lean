import ProjProofs.Reals
import ProjModel.Gen.crs_text
import ProjModel.Gen.projections.models.json

/-! # Look-ups in WKT nodes and JSON objects, and which texts give a PROJ string -/

namespace ProjModel.M3CrsText

open ProjModel Gen.crs_text

variable {α : Type} [Num α]

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem okOr_ok {β ε : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  unfold Rs.okOr at h
  cases x <;> cases h
  rfl

/-! ### JSON objects -/

/-- What is read under a key is in the object under that key. -/
theorem m3_object_get_mem (o : Object α) (k : String) (v : Value α) (h : o.get k = some v) : (k, v) ∈ o.f0 := by
  unfold Object.get at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨n, w⟩, h1, h2⟩ := h
  have e := Array.find?_some h1
  have m := Array.mem_of_find?_eq_some h1
  simp only [decide_eq_true_eq] at e
  dsimp only at h2
  subst e h2
  exact m

/-- A key is missing only when no pair of the object has it. -/
theorem m3_object_get_none (o : Object α) (k : String) : o.get k = none ↔ ∀ v, (k, v) ∉ o.f0 := by
  constructor
  · intro h v m
    unfold Object.get at h
    rw [Option.map_eq_none_iff, Array.find?_eq_none] at h
    exact h _ m (by simp)
  · intro h
    cases e : o.get k with
    | none => rfl
    | some v => exact absurd (m3_object_get_mem o k v e) (h v)

/-! ### WKT nodes -/

theorem m3_numbers_of (n : Node α) (x : α) : x ∈ numbers_of n ↔ Item.Number x ∈ n.values := by
  unfold numbers_of
  rw [Array.mem_filterMap]
  constructor
  · rintro ⟨i, h, e⟩
    split at e <;> cases e
    exact h
  · intro h; exact ⟨_, h, rfl⟩

theorem m3_first_string (n : Node α) (s : String) (h : first_string n = some s) : Item.String s ∈ n.values := by
  unfold first_string at h
  obtain ⟨i, h, e⟩ := Array.exists_of_findSome?_eq_some h
  split at e <;> cases e
  exact h

/-- The node found is the first one of one of the keywords asked. -/
theorem m3_find_one (n : Node α) (ks : Array String) (r : Node α) (h : find_one n ks = some r) :
    ∃ k ∈ ks, Rs.getO (find_all n k) 0 = some r := by
  unfold find_one at h
  simp only [Id.run, pure, bind] at h
  rw [← Array.forIn_toList] at h
  have g : ∀ l : List String, (∀ k ∈ l, k ∈ ks) →
      (∃ k ∈ ks, Rs.getO (find_all n k) 0 = some r) ∨
      (forIn (m := Id) l ((none, ()) : Option (Option (Node α)) × Unit) fun k _ =>
        match Rs.getO (find_all n k) 0 with
        | some first => ForInStep.done (some (some first), ())
        | _ => ForInStep.yield (none, ())).1 ≠ some (some r) := by
    intro l
    induction l with
    | nil => intro _; right; rw [List.forIn_nil]; simp [pure]
    | cons k l ih =>
      intro hl
      cases e : Rs.getO (find_all n k) 0 with
      | none =>
        rcases ih fun k h => hl k (List.mem_cons_of_mem _ h) with g | g
        · exact .inl g
        · right; rw [List.forIn_cons]; simp only [e, bind]; exact g
      | some v =>
        by_cases c : v = r
        · exact .inl ⟨k, hl k List.mem_cons_self, by rw [e, c]⟩
        · right; rw [List.forIn_cons]; simp only [e, bind, pure]; simpa using c
  rcases g ks.toList (fun k h => by simpa using h) with g | g
  · exact g
  · exfalso; apply g
    split at h
    · next x e => rw [h] at e; exact e
    · cases h

/-- The ellipsoid of a WKT CRS has a positive semi-major axis and an inverse flattening. -/
theorem m3_ellipsoid_of (n : Node ℝ) (s : Shape ℝ) (h : ellipsoid_of (α := ℝ) n = .ok s) :
    0 < s.a ∧ s.rf.isSome = true ∧ s.b = none := by
  unfold ellipsoid_of at h
  obtain ⟨e, -, h⟩ := bind_ok h
  obtain ⟨a, -, h⟩ := bind_ok h
  have h := okOr_ok h
  unfold Shape.new at h
  simp only [Id.run, pure] at h
  split at h
  · cases h
  next k =>
  split at h
  · cases h
  next m =>
  injection h with h
  subst h
  norm_num [num_ofScientific] at k
  simp only [Option.isNone_none, and_true] at m
  exact ⟨k, by simpa [Option.isSome_iff_ne_none] using m, rfl⟩

theorem m3_bump_end (p : WktParser) (h : Rs.getO (Rs.chars (Rs.sliceStr p.text p.index (Rs.slen p.text))) 0 = none) :
    WktParser.bump (α := α) p = (none, p) := by
  unfold WktParser.bump
  simp [Id.run, pure, h]

theorem m3_bump (p : WktParser) (c : Char)
    (h : Rs.getO (Rs.chars (Rs.sliceStr p.text p.index (Rs.slen p.text))) 0 = some c) :
    WktParser.bump (α := α) p = (some c, { p with index := p.index + c.utf8Size }) := by
  unfold WktParser.bump
  simp [Id.run, pure, h]

/-! ### JSON escapes -/

/-- Four hexadecimal digits are read, and the reader moves by four bytes. -/
theorem m3_hex4 (p q : JsonParser) (n : ℤ) (h : JsonParser.hex4 (α := α) p = .ok (n, q)) :
    q.index = p.index + 4 ∧ q.bytes = p.bytes ∧ p.index + 4 ≤ p.bytes.size := by
  unfold JsonParser.hex4 at h
  obtain ⟨d, hd, h⟩ := bind_ok h
  obtain ⟨t, -, h⟩ := bind_ok h
  obtain ⟨v, -, h⟩ := bind_ok h
  cases h
  have hd := okOr_ok hd
  split at hd
  · next k => exact ⟨rfl, rfl, by simpa using k.2⟩
  · cases hd

/-- A `\u` escape is one code of four digits, or a surrogate pair of twelve bytes with its `\u`. -/
theorem m3_unicode_escape (p q : JsonParser) (c : Char) (h : JsonParser.unicode_escape (α := α) p = .ok (c, q)) :
    (q.index = p.index + 4 ∨ q.index = p.index + 10) ∧ q.bytes = p.bytes := by
  unfold JsonParser.unicode_escape at h
  obtain ⟨⟨n, p1⟩, hv, h⟩ := bind_ok h
  have a := m3_hex4 (α := α) _ _ _ hv
  dsimp only at h
  split at h
  · generalize (if p1.index ≤ p1.index + 2 ∧ p1.index + 2 ≤ Int.ofNat p1.bytes.size then
      some (Rs.slice p1.bytes p1.index (p1.index + 2)) else none) = o at h
    split at h
    · obtain ⟨_, k, -⟩ := bind_ok h
      cases k
    · obtain ⟨⟨m, p2⟩, hw, h⟩ := bind_ok h
      have b := m3_hex4 (α := α) _ _ _ hw
      dsimp only at h b
      split at h
      · obtain ⟨_, k, -⟩ := bind_ok h
        cases k
      · obtain ⟨x, -, h⟩ := bind_ok h
        cases h
        exact ⟨.inr (by rw [b.1, a.1]; ring), by rw [b.2.1, a.2.1]⟩
  · obtain ⟨x, -, h⟩ := bind_ok h
    cases h
    exact ⟨.inl a.1, a.2.1⟩

/-! ### Which texts give a PROJ string -/

/-- Only a text seen as WKT or PROJJSON gives a PROJ string. -/
theorem m3_to_proj (t r : String) (h : to_proj (α := α) t = .ok r) : is_crs_text (α := α) t = true := by
  unfold to_proj at h
  unfold is_crs_text
  dsimp only at h ⊢
  repeat' split at h
  all_goals try cases h
  all_goals simp_all

/-- PROJJSON gives a PROJ string only for an object of type `GeographicCRS` or `ProjectedCRS`. -/
theorem m3_json_proj (t r : String) (h : json_proj (α := α) t = .ok r) :
    ∃ o, parse_json (α := α) t = .ok (Value.Object o) ∧
      (o.get "type" = some (Value.String "GeographicCRS") ∨ o.get "type" = some (Value.String "ProjectedCRS")) := by
  unfold json_proj at h
  obtain ⟨v, hv, h1⟩ := bind_ok h
  obtain ⟨o, ho, h2⟩ := bind_ok h1
  obtain ⟨k, hk, h3⟩ := bind_ok h2
  clear h h1 h2
  have ho := okOr_ok ho
  have hk := okOr_ok hk
  have e : v = Value.Object o := by
    unfold Value.as_object at ho
    split at ho <;> cases ho
    rfl
  have g : o.get "type" = some (Value.String k) := by
    obtain ⟨w, hw, e⟩ := Option.bind_eq_some_iff.1 hk
    unfold Value.as_str at e
    split at e <;> cases e
    exact hw
  refine ⟨o, by rw [hv, e], ?_⟩
  dsimp only at h3
  split at h3
  · exact .inl g
  · exact .inr g
  · cases h3

theorem m3_wkt_proj (t r : String) (h : wkt_proj (α := α) t = .ok r) :
    ∃ n, parse_wkt (α := α) t = .ok n ∧ has_keyword n "TOWGS84" = false := by
  unfold wkt_proj at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, k, -⟩ := bind_ok h
    cases k
  next k => exact ⟨n, hn, by simpa using k⟩

/-- A projected WKT gives a PROJ string only when its prime meridian is accepted by `greenwich` and it has an ellipsoid. -/
theorem m3_projected_wkt (n : Node α) (r : String) (h : projected_wkt n = .ok r) :
    (∃ s, ellipsoid_of n = .ok s) ∧ greenwich n = .ok () ∧ ∃ m, find_one n #["PROJECTION", "METHOD"] = some m := by
  unfold projected_wkt at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  obtain ⟨u, hu, h⟩ := bind_ok h
  obtain ⟨m, hm, h⟩ := bind_ok h
  exact ⟨⟨s, hs⟩, hu, m, okOr_ok hm⟩

/-! ### `projections::models::json` -/

local notation "Json" => Gen.projections.models.json.Value

/-- The two readers of a text member of a model file agree: a member that is absent and one that is not a text are the same. -/
theorem m3_req_str (m : Array (String × Json α)) (k : String) :
    Gen.projections.models.json.req_str m k = Gen.projections.models.json.opt_str m k := rfl

theorem m3_opt_str (m : Array (String × Json α)) (k s : String) :
    Gen.projections.models.json.opt_str m k = some s ↔ Rs.mapGet m k = some (.String s) := by
  unfold Gen.projections.models.json.opt_str
  cases Rs.mapGet m k with
  | none => simp
  | some v => cases v <;> simp [Gen.projections.models.json.Value.as_str]

theorem m3_arr (m : Array (String × Json α)) (k : String) (a : Array (Json α)) :
    Gen.projections.models.json.arr m k = some a ↔ Rs.mapGet m k = some (.Array a) := by
  unfold Gen.projections.models.json.arr
  cases Rs.mapGet m k with
  | none => simp
  | some v => cases v <;> simp [Gen.projections.models.json.Value.as_array]

end ProjModel.M3CrsText
