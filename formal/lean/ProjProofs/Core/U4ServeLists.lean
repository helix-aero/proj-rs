import ProjProofs.Reals
import ProjModel.Gen.bin.serve

/-! # The lists of `proj-rs serve`: CRS and grids -/

namespace ProjModel

open Gen.bin.serve

variable {α : Type} [Num α]

private theorem u4_list_loop {β σ : Type} (f : β → σ → Id (ForInStep σ)) (g : σ → β → σ) (h : ∀ a s, f a s = ForInStep.yield (g s a)) (l : Array β) (s : σ) :
    forIn (m := Id) l s f = l.toList.foldl g s := by
  simp only [← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, bind, h, List.foldl_cons]; exact ih _

/-! ## The list of CRS -/

private theorem u4_set_put (m : Array String) (k x : String) : (Rs.setPut (some Rs.cmpS) m k).contains x = (m.contains x || decide (x = k)) := by
  have h : x ∈ Rs.setPut (some Rs.cmpS) m k ↔ x ∈ m ∨ x = k := by
    unfold Rs.setPut
    split
    · next c => have : k ∈ m := by simpa using c
                constructor
                · exact .inl
                · rintro (h | rfl); exact h; exact this
    · show x ∈ Rs.insertAt (fun e => Rs.cmpS e k == .lt) m k ↔ _
      unfold Rs.insertAt
      generalize hw : m.takeWhile (fun e => Rs.cmpS e k == .lt) = w
      obtain ⟨z, hz⟩ : ∃ z, m.toList = w.toList ++ z := by
        refine ⟨m.toList.dropWhile (fun e => Rs.cmpS e k == .lt), ?_⟩
        rw [← hw, Array.toList_takeWhile, List.takeWhile_append_dropWhile]
      have e : (m.extract w.size m.size).toList = z := by
        rw [Array.toList_extract, hz, List.extract_eq_take_drop, ← Array.length_toList (xs := w), List.drop_left, List.take_of_length_le]
        have := congrArg List.length hz
        simp at this ⊢; omega
      have hm : x ∈ m ↔ x ∈ w ∨ x ∈ m.extract w.size m.size := by
        rw [← Array.mem_toList_iff, hz, List.mem_append, ← e]; simp only [Array.mem_toList_iff]
      simp only [Array.mem_append, List.mem_toArray, List.mem_singleton]
      rw [hm]; tauto
  rw [Bool.eq_iff_iff]; simp only [Array.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq]; exact h

/-- What the list says of one CRS. -/
def u4_crs_item (e : Gen.api.catalog.CrsEntry α) : String :=
  "{\"code\":" ++ js (α := α) (e.authority ++ ":" ++ e.code) ++ ",\"name\":" ++ js (α := α) e.name ++ ",\"kind\":" ++ js (α := α) (kind_name (α := α) e.kind) ++
    ",\"area\":" ++ js (α := α) (e.area_name.getD "") ++ ",\"bbox\":" ++ bbox_json e.area_of_use ++ "}"

/-- The CRS a search keeps: of the kind asked for (all of them, the vertical ones, else the horizontal ones), not deprecated, on the area asked for, with every word in the code or the name.
A CRS without an area is kept, except when a point is asked for. -/
def u4_crs_wanted (scope : String) (area : Option (Gen.api.crs.BBox α)) (at_point : Bool) (words : Array String) (e : Gen.api.catalog.CrsEntry α) : Bool :=
  (if scope = "vertical" then decide (e.kind = .Vertical) else if scope = "all" then true else is_horizontal (α := α) e.kind) && !e.deprecated &&
  (match area, e.area_of_use with
    | some a, some b => intersects a b
    | some _, none => !at_point
    | none, _ => true) &&
  words.all fun w => Rs.contains (Rs.lower (e.authority ++ ":" ++ e.code ++ " " ++ e.name)) (Rs.pStr w)

/-- The CRS of a search, in the order of the catalog, each code once. -/
def u4_crs_found (want : Gen.api.catalog.CrsEntry α → Bool) : List (Gen.api.catalog.CrsEntry α) → List String → List (Gen.api.catalog.CrsEntry α)
  | [], _ => []
  | e :: l, seen => if want e = true ∧ e.authority ++ ":" ++ e.code ∉ seen then e :: u4_crs_found want l ((e.authority ++ ":" ++ e.code) :: seen) else u4_crs_found want l seen

/-- The one word of the search is the code, with its authority or alone, in any case. -/
def u4_crs_exact (words : Array String) (e : Gen.api.catalog.CrsEntry α) : Bool :=
  decide (Int.ofNat words.size = 1) && (decide (Rs.lower (e.authority ++ ":" ++ e.code) = Rs.idx words 0) || decide (Rs.lower e.code = Rs.idx words 0))

/-- The area of a search: the box of the query, else the point of the query. -/
def u4_crs_area (p : Array (String × String)) : Option (Gen.api.crs.BBox α) :=
  (bbox_param p).or (match (Rs.mapGet p "lon").bind (fun v => (Rs.parseF v : Except Unit α).toOption), (Rs.mapGet p "lat").bind (fun v => (Rs.parseF v : Except Unit α).toOption) with
    | some lon, some lat => some (Gen.api.crs.BBox.new lon lat lon lat)
    | _, _ => none)

private def u4_crs_step (want : Gen.api.catalog.CrsEntry α → Bool) (words : Array String) (s : Array String × Array String × Array String) (e : Gen.api.catalog.CrsEntry α) : Array String × Array String × Array String :=
  if (want e && !s.1.contains (e.authority ++ ":" ++ e.code)) = true then
    if u4_crs_exact words e = true then (Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code), s.2.1.push (u4_crs_item e), s.2.2) else (Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code), s.2.1, s.2.2.push (u4_crs_item e))
  else s

private theorem u4_crs_fold (want : Gen.api.catalog.CrsEntry α → Bool) (words : Array String) : ∀ (l : List (Gen.api.catalog.CrsEntry α)) (seen : List String) (s : Array String × Array String × Array String), (∀ x, s.1.contains x = decide (x ∈ seen)) →
    (l.foldl (u4_crs_step want words) s).2.1.toList = s.2.1.toList ++ ((u4_crs_found want l seen).filter fun e => u4_crs_exact words e).map u4_crs_item ∧
    (l.foldl (u4_crs_step want words) s).2.2.toList = s.2.2.toList ++ ((u4_crs_found want l seen).filter fun e => !u4_crs_exact words e).map u4_crs_item := by
  intro l
  induction l with
  | nil => intro seen s h; simp [u4_crs_found]
  | cons e l ih =>
    intro seen s h
    rw [List.foldl_cons]
    by_cases w : want e = true ∧ e.authority ++ ":" ++ e.code ∉ seen
    · have c : (want e && !s.1.contains (e.authority ++ ":" ++ e.code)) = true := by rw [h, w.1, decide_eq_false w.2]; rfl
      have h' : ∀ x, (Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code)).contains x = decide (x ∈ (e.authority ++ ":" ++ e.code) :: seen) := by
        intro x; rw [u4_set_put, h, Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]; tauto
      have f : u4_crs_found want (e :: l) seen = e :: u4_crs_found want l ((e.authority ++ ":" ++ e.code) :: seen) := by rw [u4_crs_found, ite_eq_left w]
      rw [f]
      by_cases x : u4_crs_exact words e = true
      · have g : u4_crs_step want words s e = (Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code), s.2.1.push (u4_crs_item e), s.2.2) := by unfold u4_crs_step; rw [ite_eq_left c, ite_eq_left x]
        rw [g]
        obtain ⟨h1, h2⟩ := ih _ (Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code), s.2.1.push (u4_crs_item e), s.2.2) h'
        rw [h1, h2]; simp [x]
      · have g : u4_crs_step want words s e = (Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code), s.2.1, s.2.2.push (u4_crs_item e)) := by unfold u4_crs_step; rw [ite_eq_left c, ite_eq_right x]
        rw [g]
        obtain ⟨h1, h2⟩ := ih _ (Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code), s.2.1, s.2.2.push (u4_crs_item e)) h'
        rw [h1, h2]; simp [x]
    · have c : ¬ (want e && !s.1.contains (e.authority ++ ":" ++ e.code)) = true := by
        rw [h]; intro z; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at z; exact w z
      have f : u4_crs_found want (e :: l) seen = u4_crs_found want l seen := by rw [u4_crs_found, ite_eq_right w]
      have g : u4_crs_step want words s e = s := by unfold u4_crs_step; rw [ite_eq_right c]
      rw [f, g]; exact ih seen s h

/-- The list of CRS: those the search finds, the exact code first, then the others in the order of the catalog, cut at the limit (60 when none is given). -/
theorem u4_lists_crs_list (s : State α) (p : Array (String × String)) :
    let words := words_of (α := α) p
    let found := u4_crs_found (u4_crs_wanted ((Rs.mapGet p "scope").getD "horizontal") (u4_crs_area p) (Rs.mapHas p "lon") words) s.catalog.toList []
    let limit := ((Rs.mapGet p "limit").bind fun l => (Rs.parseInt 0 (2 ^ 64 - 1) l).toOption).getD 60
    crs_list s p = "[" ++ Rs.join ((((found.filter fun e => u4_crs_exact words e) ++ (found.filter fun e => !u4_crs_exact words e)).map u4_crs_item).take limit.toNat).toArray "," ++ "]" := by
  intro words found limit
  unfold crs_list
  simp only [Id.run, pure, bind]
  have ha : ((bbox_param p).or
      (((Rs.mapGet p "lon").bind fun v => (Rs.parseF v : Except Unit α).toOption).bind fun a => ((Rs.mapGet p "lat").bind fun v => (Rs.parseF v : Except Unit α).toOption).bind fun a_1 =>
        ((Rs.mapGet p "lon").bind fun v => (Rs.parseF v : Except Unit α).toOption).bind fun a_2 => ((Rs.mapGet p "lat").bind fun v => (Rs.parseF v : Except Unit α).toOption).bind fun t'4 => some (Gen.api.crs.BBox.new a a_1 a_2 t'4))) = u4_crs_area p := by
    unfold u4_crs_area
    cases (Rs.mapGet p "lon").bind (fun v => (Rs.parseF v : Except Unit α).toOption) <;> cases (Rs.mapGet p "lat").bind (fun v => (Rs.parseF v : Except Unit α).toOption) <;> rfl
  have hs : (Option.map (fun x__ => x__) (Rs.mapGet p "scope")).getD "horizontal" = (Rs.mapGet p "scope").getD "horizontal" := by cases Rs.mapGet p "scope" <;> rfl
  rw [hs]
  generalize hsc : (Rs.mapGet p "scope").getD "horizontal" = scope
  rw [u4_list_loop _ (u4_crs_step (u4_crs_wanted scope (u4_crs_area p) (Rs.mapHas p "lon") words) words)]
  · obtain ⟨h1, h2⟩ := u4_crs_fold (u4_crs_wanted scope (u4_crs_area p) (Rs.mapHas p "lon") words) words s.catalog.toList [] (#[], #[], #[]) (by intro x; simp)
    congr 2
    apply congrArg (fun x => Rs.join x ",")
    apply Array.toList_inj.mp
    unfold Rs.slice
    rw [Array.toList_extract, Array.toList_append, h1, h2]
    simp [found, limit, hsc]
  · intro e s
    rw [ha]
    unfold u4_crs_step u4_crs_wanted u4_crs_exact u4_crs_item
    have put : s.1.contains (e.authority ++ ":" ++ e.code) = true → Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code) = s.1 := by
      intro h; unfold Rs.setPut; rw [ite_eq_left h]
    have hwords : words = words_of (α := α) p := rfl
    simp only [hwords]
    clear hwords
    generalize ((words_of (α := α) p).all fun w => Rs.contains (Rs.lower (e.authority ++ ":" ++ e.code ++ " " ++ e.name)) (Rs.pStr w)) = L
    generalize (decide (Int.ofNat (words_of (α := α) p).size = 1) && (decide (Rs.lower (e.authority ++ ":" ++ e.code) = Rs.idx (words_of (α := α) p) 0) || decide (Rs.lower e.code = Rs.idx (words_of (α := α) p) 0))) = X
    generalize Rs.mapHas p "lon" = H
    generalize u4_crs_area (α := α) p = A
    generalize Rs.setPut (some Rs.cmpS) s.1 (e.authority ++ ":" ++ e.code) = P at put ⊢
    generalize s.1.contains (e.authority ++ ":" ++ e.code) = C at put ⊢
    generalize e.deprecated = D
    generalize e.area_of_use = U
    by_cases v : scope = "vertical"
    · subst v
      simp only [ite_true]
      generalize decide (e.kind = Gen.api.catalog.CatalogKind.Vertical) = W
      cases W <;> cases D <;> try rfl
      all_goals
        rcases A with _ | a <;> rcases U with _ | b
        · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
        · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
        · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
        · simp only
          rcases Bool.eq_false_or_eq_true (intersects (α := α) a b) with hI | hI <;> simp only [hI, not_true_eq_false, not_false_eq_true, false_or, Bool.false_eq_true, ite_true, ite_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true]
          all_goals cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
    · by_cases w : scope = "all"
      · subst w
        simp only [show ¬ ("all" = "vertical") by decide, ite_true, ite_false, Bool.true_and, not_true_eq_false, false_or]
        cases D <;> try rfl
        all_goals
         rcases A with _ | a <;> rcases U with _ | b
         · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
         · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
         · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
         · simp only
           rcases Bool.eq_false_or_eq_true (intersects (α := α) a b) with hI | hI <;> simp only [hI, not_true_eq_false, not_false_eq_true, false_or, Bool.false_eq_true, ite_true, ite_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true]
           all_goals cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
      · simp only [v, w, ite_false]
        generalize is_horizontal (α := α) e.kind = W
        cases W <;> cases D <;> try rfl
        all_goals
          rcases A with _ | a <;> rcases U with _ | b
          · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
          · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
          · cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)
          · simp only
            rcases Bool.eq_false_or_eq_true (intersects (α := α) a b) with hI | hI <;> simp only [hI, not_true_eq_false, not_false_eq_true, false_or, Bool.false_eq_true, ite_true, ite_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true]
            all_goals cases L <;> cases H <;> cases C <;> cases X <;> first | rfl | (simp only [put rfl]; rfl)

/-- A search of the code of a CRS, alone or with its authority, puts it first: the words of a search are in small letters, and so is the code they are compared with. -/
theorem u4_lists_code_case (e : Gen.api.catalog.CrsEntry α) :
    u4_crs_exact #[Rs.lower e.code] e = true ∧ u4_crs_exact #[Rs.lower (e.authority ++ ":" ++ e.code)] e = true := by
  unfold u4_crs_exact
  constructor
  · show (true && (_ || decide (Rs.lower e.code = Rs.lower e.code))) = true
    simp
  · show (true && (decide (Rs.lower (e.authority ++ ":" ++ e.code) = Rs.lower (e.authority ++ ":" ++ e.code)) || _)) = true
    simp

/-- `LAMB93`, typed so, is searched as `lamb93`. -/
theorem u4_lists_code_words : words_of (α := α) #[("q", "LAMB93")] = #[Rs.lower "LAMB93"] := by
  show (Rs.words ((Option.map (fun (q : String) => Rs.lower q) (Rs.mapGet #[("q", "LAMB93")] "q")).getD default)).map (fun (x__ : String) => x__) = _
  decide +kernel

end ProjModel
