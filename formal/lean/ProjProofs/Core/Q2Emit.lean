import ProjProofs.LemmasA
import ProjModel.Gen.crs_text

/-! # The PROJ text of a projection method, and which texts are seen as WKT -/

namespace ProjModel.Q2Emit

open ProjModel Gen.crs_text LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)

/-- The projections `emit_method` writes. -/
def projections : List String := ["tmerc", "lcc", "merc", "aea", "laea", "cass", "sterea", "stere", "poly", "krovak", "nzmg",
  "eqc", "cea", "bonne", "ortho", "aeqd", "omerc"]

/-- A parameter in a PROJ text. -/
def word (p : String × α) : String := "+" ++ p.1 ++ "=" ++ Gen.crs_text.format_number (α := α) p.2

private theorem q2_words (a : Array (String × α)) (m : Bool) (hm : ∀ p ∈ a, ¬ (m = true ∧ p.1 = "lat_0")) (acc : Array String) :
    forIn (m := Except String) (Rs.rangeI 0 (Int.ofNat a.size)) acc (fun i (s : Array String) =>
      if (m = true) ∧ ((Rs.idx a i).1 = "lat_0") then pure (.yield s) else pure (.yield (s.push (word (Rs.idx a i))))) =
      .ok (acc ++ a.map word) := by
  have key : ∀ (n k : Nat), k + n = a.size → ∀ acc : Array String,
      forIn (m := Except String) ((List.range' k n).map fun (j : Nat) => (j : Int)) acc (fun i (s : Array String) =>
        if (m = true) ∧ ((Rs.idx a i).1 = "lat_0") then pure (.yield s) else pure (.yield (s.push (word (Rs.idx a i))))) =
        .ok (acc ++ (a.extract k a.size).map word) := by
    intro n
    induction n with
    | zero => intro k h acc; simp at h; subst h; simp
    | succ n ih =>
      intro k h acc
      have hk : k < a.size := by omega
      have e : Rs.idx a (k : Int) = a[k] := by simp [Rs.idx, hk]
      rw [List.range'_succ, List.map_cons, List.forIn_cons, e, ite_eq_right (hm _ (Array.getElem_mem hk))]
      refine (ih (k + 1) (by omega) _).trans ?_
      congr 1
      have : a.extract k a.size = #[a[k]] ++ a.extract (k + 1) a.size := by
        apply Array.ext
        · simp; omega
        · intro i h1 h2
          rcases i with _ | i
          · simp
          · simp only [Array.getElem_extract, Array.getElem_append]
            simp; congr 1; omega
      rw [this]; simp
  have := key a.size 0 (by omega) acc
  rw [← Array.forIn_toList]
  have e : (Rs.rangeI 0 (Int.ofNat a.size)).toList = (List.range' 0 a.size).map fun (j : Nat) => (j : Int) := by
    simp [Rs.rangeI, List.range_eq_range']
  rw [e]
  simpa using this

/-- What is said of an answer. -/
def Q2Goal (params : Array (String × α)) (shape : Shape α) (s : String) (out : Array (String × α)) : Prop :=
  ∃ proj ell, proj ∈ projections ∧
    (ell = shape.clause ∨ ell = "+a=" ++ Gen.crs_text.format_number (α := α) shape.a ++ " +b=" ++ Gen.crs_text.format_number (α := α) shape.a) ∧
    s = " ".intercalate (["+proj=" ++ proj] ++ (out.map word).toList ++ [ell, "+no_defs"]) ∧
    (∀ p ∈ out, p ∈ params ∨ (p.1 = "lat_1" ∧ ("lat_0", p.2) ∈ params)) ∧ (∀ p ∈ params, p ∈ out ∨ p.1 = "lat_0")

/-- **What `emit_method` writes, for every method it knows**: `+proj=` and one of the seventeen projections, the parameters it
gives back in their order, the ellipsoid, `+no_defs`. Each of these parameters is one it was given, or `lat_1` with the value
of `lat_0` (Lambert with one parallel); each one given is kept, but for a `lat_0` (Mercator of the equator). -/
theorem q2_emit_method (name : String) (shape : Shape α) (params out : Array (String × α)) (s : String)
    (h : emit_method (α := α) name shape params = .ok (s, out)) : Q2Goal params shape s out := by
  unfold emit_method at h
  extract_lets p0 meth t0 jp at h
  have fin : ∀ proj sph one m, proj ∈ projections → jp () (proj, sph, one, m) = .ok (s, out) → Q2Goal params shape s out := by
    intro proj sph one m hp h
    unfold jp at h
    dsimp (config := { zeta := false, zetaDelta := false }) only at h
    extract_lets pr jB jA at h
    have hB : ∀ q : Array (String × α), (∀ p ∈ q, p ∈ params ∨ (p.1 = "lat_1" ∧ ("lat_0", p.2) ∈ params)) →
        (∀ p ∈ params, p ∈ q ∨ p.1 = "lat_0") → (∀ p ∈ q, ¬ (m = true ∧ p.1 = "lat_0")) →
        jB () q = .ok (s, out) → Q2Goal params shape s out := by
      intro q h1 h2 h3 h
      unfold jB at h
      obtain ⟨ps, hps, h⟩ := q2_bind_ok h
      replace hps := (q2_words q m h3 pr).symm.trans hps
      cases hps
      refine q2_ite h (fun _ h => ?_) (fun _ h => ?_) <;> cases h
      · exact ⟨proj, _, hp, .inr rfl, by simp [Rs.join, pr], h1, h2⟩
      · exact ⟨proj, _, hp, .inl rfl, by simp [Rs.join, pr], h1, h2⟩
    clear_value jB
    have hA : ∀ q : Array (String × α), (∀ p ∈ q, p ∈ params ∨ (p.1 = "lat_1" ∧ ("lat_0", p.2) ∈ params)) → (∀ p ∈ params, p ∈ q) →
        jA () q = .ok (s, out) → Q2Goal params shape s out := by
      intro q h1 h2 h
      unfold jA at h
      refine q2_ite h (fun _ h => ?_) (fun k h => hB q h1 (fun p hp => .inl (h2 p hp)) (fun p _ c => k c.1) h)
      have fil : jB () (q.filter fun p => decide (p.1 ≠ "lat_0")) = .ok (s, out) → Q2Goal params shape s out := by
        refine hB _ (fun p hp => h1 p (Array.mem_filter.mp hp).1) (fun p hp => ?_) (fun p hp c => ?_)
        · by_cases k : p.1 = "lat_0"
          · exact .inr k
          · exact .inl (Array.mem_filter.mpr ⟨h2 p hp, by simpa using k⟩)
        · exact absurd c.2 (by simpa using (Array.mem_filter.mp hp).2)
      dsimp (config := { zetaDelta := false }) only at h
      split at h
      · exact q2_ite h (fun _ h => by cases h) (fun _ h => fil h)
      · exact fil h
    clear_value jA
    refine q2_ite h (fun _ h => ?_) (fun _ h => hA params (fun p hp => .inl hp) (fun p hp => hp) h)
    split at h
    · next lat e =>
      have e2 := Array.mem_of_find?_eq_some e
      have e1 := Array.find?_some e
      simp only [decide_eq_true_eq] at e1
      subst e1
      refine hA _ (fun p hp => ?_) (fun p hp => Array.mem_push_of_mem _ hp) h
      rcases Array.mem_push.mp hp with hp | rfl
      · exact .inl hp
      · exact .inr ⟨rfl, e2⟩
    · exact hA params (fun p hp => .inl hp) (fun p hp => hp) h
  clear_value jp meth
  split at h
  all_goals first
    | exact fin _ _ _ _ (by simp [projections]) h
    | cases h

/-! ## Which texts are WKT -/

private theorem q2_upper_lower (s : String) : Rs.upper (Rs.lower s) = Rs.upper s := by
  unfold Rs.upper Rs.lower
  rw [String.toList_ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  show Rs.upperC (Rs.lowerC c) = Rs.upperC c
  by_cases h : Rs.isUpper (Rs.cp c) = true
  · have b : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by simp [Rs.isUpper, Rs.cp] at h; omega
    rw [← Char.ofNat_toNat c]
    generalize c.toNat = n at b
    obtain ⟨h1, h2⟩ := b
    interval_cases n <;> decide
  · have : Rs.lowerC c = c := by unfold Rs.lowerC; exact ite_eq_right h
    rw [this]

/-- The keyword at the head of a CRS is known whatever its capitals. -/
theorem q2_wkt_keyword_case (a b : String) (h : Rs.lower a = Rs.lower b) : wkt_keyword (α := α) a = wkt_keyword (α := α) b := by
  unfold wkt_keyword
  rw [← q2_upper_lower a, h, q2_upper_lower]

/-- A text read as a derived projected CRS is one read as a CRS: it is never taken for a PROJ string. -/
theorem q2_derived_is_crs (t : String) (h : is_derived_projected (α := α) t = true) :
    is_wkt_head (α := α) (trim_bom (α := α) t) = true ∧ is_crs_text (α := α) t = true := by
  have w : is_wkt_head (α := α) (trim_bom (α := α) t) = true := by
    unfold is_derived_projected at h
    unfold is_wkt_head
    dsimp only [Id.run] at h ⊢
    generalize trim_bom (α := α) t = u at h ⊢
    generalize String.ofList (Rs.takeWhileA (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.chars u)).toList = head at h ⊢
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : Rs.lower head = Rs.lower "DERIVEDPROJCRS" := by simpa [Rs.eqIgnoreCase] using h1
    have h3 : wkt_keyword (α := α) head = true := by
      rw [q2_wkt_keyword_case head _ h1]
      unfold wkt_keyword
      have : Rs.upper "DERIVEDPROJCRS" = "DERIVEDPROJCRS" := by decide
      rw [this]; rfl
    have h4 : ¬ head.isEmpty = true := by
      intro k
      have : head = "" := by simpa using k
      rw [this] at h1
      exact absurd h1 (by decide)
    rw [ite_eq_right h4, h2, h3]
    rfl
  refine ⟨w, ?_⟩
  unfold is_crs_text
  simp [w]

end ProjModel.Q2Emit
