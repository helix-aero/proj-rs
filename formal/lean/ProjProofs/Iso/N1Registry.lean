import ProjProofs.LemmasC
import ProjProofs.Iso.M2Grids
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the operations read from the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Registry

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

theorem mem_put {κ : Type} [BEq κ] [LawfulBEq κ] (c : κ → κ → Ordering) (m : Array κ) (k x : κ) :
    x ∈ Rs.setPut (some c) m k ↔ x = k ∨ x ∈ m := by
  unfold Rs.setPut
  by_cases h : m.contains k = true
  · rw [ite_eq_left h]
    have : k ∈ m := by simpa using h
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      exacts [this, h]
  · rw [ite_eq_right h]
    show x ∈ Rs.insertAt (fun e => c e k == .lt) m k ↔ _
    unfold Rs.insertAt
    generalize (fun e => c e k == Ordering.lt) = p
    have split' : x ∈ m ↔ x ∈ m.takeWhile p ∨ x ∈ m.extract (m.takeWhile p).size m.size := by
      obtain ⟨t, ht⟩ := List.takeWhile_prefix p (l := m.toList)
      have e : (m.extract (m.takeWhile p).size m.size).toList = t := by
        rw [Array.toList_extract, ← Array.length_toList, Array.toList_takeWhile, ← Array.length_toList]
        simp only [List.extract_eq_take_drop]
        rw [List.take_of_length_le (by rw [List.length_drop])]
        generalize List.takeWhile p m.toList = w at ht
        rw [← ht]
        simp
      rw [← Array.mem_toList_iff, ← Array.mem_toList_iff (xs := m.takeWhile p), ← Array.mem_toList_iff (xs := m.extract _ _), e,
        Array.toList_takeWhile, ← List.mem_append, ht]
    rw [split']
    simp only [Array.mem_append, List.mem_toArray, List.mem_singleton]
    tauto

variable {α : Type} [Num α]

/-- The cell `i` of a row, as a text. -/
def cell (row : Array (Cell α)) (i : Int) : String := (Rs.idx row i).text

/-- The search asks for what goes into the target, from anywhere. -/
def Into (search : RegistrySearch) : Prop := search = .IntoTarget ∨ search = .IntoTargetKeepingSuperseded

/-- The operation that a row names, as it is registered when the row goes the way asked for, and its inverse otherwise. -/
def Made (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (source target : String × String) (search : RegistrySearch)
    (grids : AlternativeGridNames) (row : Array (Cell α)) (o : CoordinateOperation α) : Prop :=
  ∃ registered, (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed (AuthorityFactory.create db (cell row 4)) (cell row 5)
      .Allow grids (cell row 6) = .ok registered
    ∧ ((Into search ∧ (cell row 2, cell row 3) = target ∨ ¬ Into search ∧ (cell row 0, cell row 1) = source) → o = registered)
    ∧ (¬ (Into search ∧ (cell row 2, cell row 3) = target ∨ ¬ Into search ∧ (cell row 0, cell row 1) = source) → o = registered.inverse)

/-- One operation for each row used, in the same order; the rows used are of `rows`, no two with the same authority and code. -/
def Read (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (source target : String × String) (search : RegistrySearch)
    (grids : AlternativeGridNames) (rows : Array (Array (Cell α))) (l : List (CoordinateOperation α)) : Prop :=
  ∃ used : List (Array (Cell α)), (∀ row ∈ used, row ∈ rows) ∧ (used.map fun row => (cell row 4, cell row 5)).Nodup
    ∧ List.Forall₂ (Made r db source target search grids) used l

def FromRow (rows : Array (Array (Cell α))) (p : OperationRow α) : Prop :=
  ∃ row ∈ rows, p.source = (cell row 0, cell row 1) ∧ p.target = (cell row 2, cell row 3) ∧ p.auth = cell row 4 ∧ p.code = cell row 5
    ∧ p.table = cell row 6

theorem operations_between_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (authority : String)
    (source target : String × String) (boxes : Option (BoundingBox α) × Option (BoundingBox α)) (search : RegistrySearch)
    (grids : AlternativeGridNames) (l : Array (CoordinateOperation α))
    (h : operations_between.once r db authority source target boxes search grids = .ok l) :
    ∃ sql params rows, db.query sql params = .ok rows ∧ Read r db source target search grids rows l.toList := by
  unfold operations_between.once at h
  extract_lets sql forward into_target params nothing meets only seen0 operations0 inner outer sql1 params1 sql2 params2 sql3 at h
  have way : into_target = true ↔ Into search := by
    unfold Into
    cases search <;> simp [into_target]
  have tail : ∀ u v w, inner u v w = .ok l →
      ∃ sql params rows, db.query sql params = .ok rows ∧ Read r db source target search grids rows l.toList := by
    intro u v w h
    obtain ⟨rows, hq, h⟩ := LotC.bind_eq_ok h
    refine ⟨_, _, rows, hq, ?_⟩
    clear hq
    obtain ⟨parsed, hp, h⟩ := LotC.bind_eq_ok h
    have fp : ∀ p ∈ parsed, FromRow rows p := by
      refine LotC.array_inv_e _ _ _ _ (fun _ (s : Array (OperationRow α)) => ∀ p ∈ s, FromRow rows p) (fun s => ∀ p ∈ s, FromRow rows p)
        (fun p hp => absurd hp (Array.not_mem_empty p)) (fun _ h => h) ?_ hp
      intro i hi s t hs ht
      cases ht
      intro p hp
      rcases Array.mem_push.mp hp with hp | rfl
      · exact hs p hp
      · exact ⟨rows[i], Array.getElem_mem hi, rfl, rfl, rfl, rfl, rfl⟩
    clear hp
    extract_lets _ sorted listed superseded kept intersecting at h
    have fs : ∀ p ∈ kept, FromRow rows p := by
      intro p hp
      have := (Array.mem_filter.mp hp).1
      change p ∈ Rs.sortBy _ parsed at this
      unfold Rs.sortBy at this
      exact fp p (by simpa using this)
    obtain ⟨s, hs, h⟩ := LotC.bind_eq_ok h
    cases h
    clear_value kept intersecting meets only
    refine LotC.array_inv_e _ _ _ _ (fun _ (s : Array (String × String) × Array (CoordinateOperation α)) =>
        ∃ used : List (Array (Cell α)), (∀ row ∈ used, row ∈ rows) ∧ (used.map fun row => (cell row 4, cell row 5)).Nodup
          ∧ List.Forall₂ (Made r db source target search grids) used s.2.toList ∧ ∀ row ∈ used, (cell row 4, cell row 5) ∈ s.1)
      (fun s => Read r db source target search grids rows s.2.toList)
      ⟨[], by simp, by simp, List.Forall₂.nil, by simp⟩ (fun s ⟨u, a, b, c, _⟩ => ⟨u, a, b, c⟩) ?_ hs
    rintro i hi ⟨seen, operations⟩ t ⟨used, a, b, c, d⟩ ht
    obtain ⟨row, hrow, e1, e2, e3, e4, e5⟩ := fs _ (Array.getElem_mem hi)
    generalize kept[i] = p at ht e1 e2 e3 e4 e5
    dsimp only at a b c d ht
    split at ht
    · cases ht; exact ⟨used, a, b, c, d⟩
    have more : ∀ row' ∈ used, (cell row' 4, cell row' 5) ∈ Rs.setPut (some fun (a b : String × String) => (Rs.cmpS a.1 b.1).then (Rs.cmpS a.2 b.2)) seen (p.auth, p.code) :=
      fun row' h => (mem_put _ _ _ _).mpr (Or.inr (d row' h))
    split at ht
    · cases ht; exact ⟨used, a, b, c, more⟩
    · rename_i new
      have new : (cell row 4, cell row 5) ∉ used.map fun row => (cell row 4, cell row 5) := by
        intro m
        obtain ⟨row', hr, e⟩ := List.mem_map.mp m
        have := d row' hr
        rw [e, ← e3, ← e4] at this
        simp [this] at new
      obtain ⟨registered, reg, ht⟩ := LotC.bind_eq_ok ht
      rw [e3, e4, e5] at reg
      have made : ∀ o, o = (if (if into_target = true then decide (p.target.1 = target.1) && decide (p.target.2 = target.2)
          else decide (p.source.1 = source.1) && decide (p.source.2 = source.2)) = true then registered else registered.inverse) →
          Made r db source target search grids row o := by
        rintro o rfl
        have k : (if into_target = true then decide (p.target.1 = target.1) && decide (p.target.2 = target.2)
          else decide (p.source.1 = source.1) && decide (p.source.2 = source.2)) = true ↔
            (Into search ∧ (cell row 2, cell row 3) = target ∨ ¬ Into search ∧ (cell row 0, cell row 1) = source) := by
          rw [← way, e1, e2]
          by_cases w : into_target = true
          · simp [w, Prod.ext_iff]
          · simp [w, Prod.ext_iff]
        refine ⟨registered, reg, fun h => ?_, fun h => ?_⟩
        · rw [ite_eq_left (k.mpr h)]
        · rw [ite_eq_right (fun g => h (k.mp g))]
      have fin : ∀ o, Made r db source target search grids row o → ∃ used : List (Array (Cell α)), (∀ row ∈ used, row ∈ rows)
          ∧ (used.map fun row => (cell row 4, cell row 5)).Nodup
          ∧ List.Forall₂ (Made r db source target search grids) used (operations.push o).toList ∧ ∀ row ∈ used, (cell row 4, cell row 5) ∈
            Rs.setPut (some fun (a b : String × String) => (Rs.cmpS a.1 b.1).then (Rs.cmpS a.2 b.2)) seen (p.auth, p.code) := by
        intro o m
        refine ⟨used ++ [row], ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact a x hx
          · rw [List.mem_singleton.mp hx]; exact hrow
        · rw [List.map_append, List.nodup_append]
          refine ⟨b, by simp, ?_⟩
          intro x hx y hy e
          rw [List.map_singleton, List.mem_singleton] at hy
          exact new (by rw [← hy, ← e]; exact hx)
        · rw [Array.toList_push]
          exact List.rel_append c (List.Forall₂.cons m List.Forall₂.nil)
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact more x hx
          · rw [List.mem_singleton.mp hx, e3, e4]; exact (mem_put _ _ _ _).mpr (Or.inl rfl)
      by_cases q : (if into_target = true then decide (p.target.1 = target.1) && decide (p.target.2 = target.2)
          else decide (p.source.1 = source.1) && decide (p.source.2 = source.2)) = true
      · rw [ite_eq_left q] at ht
        cases ht
        exact fin _ (made _ (by rw [ite_eq_left q]))
      · rw [ite_eq_right q] at ht
        cases ht
        exact fin _ (made _ (by rw [ite_eq_right q]))
  have second : ∀ u v w, outer u v w = .ok l →
      ∃ sql params rows, db.query sql params = .ok rows ∧ Read r db source target search grids rows l.toList := by
    intro u v w h
    dsimp only [outer] at h
    split at h <;> exact tail () _ _ h
  split at h
  · exact second () _ _ h
  · split at h <;> exact second () _ _ h

/-! ## What is made of them -/

/-- The operations the registry gives between two CRSs, for any rows the database answers: one for each row used and in their order, never
two for the same authority and code. Each is the registered operation its row names, as it is when the row goes from the source (or, for a
search into the target alone, goes to the target), and its inverse when the row goes the other way. -/
theorem n1_operations_between (db : DatabaseContext α) (authority : String) (source target : String × String)
    (boxes : Option (BoundingBox α) × Option (BoundingBox α)) (search : RegistrySearch) (grids : AlternativeGridNames)
    (l : Array (CoordinateOperation α)) (h : operations_between db authority source target boxes search grids = .ok l) :
    ∃ sql params rows, db.query sql params = .ok rows
      ∧ Read (Gen.crs.ignf_definition.deep Rs.loopFuel) db source target search grids rows l.toList :=
  operations_between_once _ db authority source target boxes search grids l h

theorem sequence_ok {β ε : Type} (a : Array (Except ε β)) (l : Array β) (h : Rs.sequence a = .ok l) :
    List.Forall₂ (fun x y => x = .ok y) a.toList l.toList := by
  have go : ∀ (t : List (Except ε β)) (s l : Array β), t.foldl (fun (acc : Except ε (Array β)) x => do let acc ← acc; let x ← x; return acc.push x) (.ok s) = .ok l →
      ∃ m, l.toList = s.toList ++ m ∧ List.Forall₂ (fun x y => x = .ok y) t m := by
    intro t
    induction t with
    | nil => intro s l h; cases h; exact ⟨[], by simp, List.Forall₂.nil⟩
    | cons x t ih =>
      intro s l h
      rw [List.foldl_cons] at h
      cases x with
      | ok y =>
        obtain ⟨m, e, f⟩ := ih (s.push y) l h
        exact ⟨y :: m, by simp [e], List.Forall₂.cons rfl f⟩
      | error e =>
        exfalso
        have stuck : ∀ t : List (Except ε β), t.foldl (fun (acc : Except ε (Array β)) x => do let acc ← acc; let x ← x; return acc.push x) (.error e : Except ε (Array β)) = .error e := by
          intro t
          induction t with
          | nil => rfl
          | cons x t ih => exact ih
        have := (stuck t).symm.trans h
        cases this
  unfold Rs.sequence at h
  rw [← Array.foldl_toList] at h
  obtain ⟨m, e, f⟩ := go a.toList #[] l h
  simp only [List.nil_append] at e
  rw [e]; exact f

/-- One operation for each row the database answers, in order: the one of the authority and the code in it, under the PROJ grid names. -/
def Named (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (row : Array (Cell α)) (o : CoordinateOperation α) : Prop :=
  (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation (AuthorityFactory.create db (cell row 0)) (cell row 1) .Proj = .ok o

/-- The operations of a geoid model are exactly those its rows name, in order; one that cannot be built is an error, never left out. -/
theorem n1_geoid_model_operations (context : CoordinateOperationContext α) (name : String) (l : Array (CoordinateOperation α))
    (h : geoid_model_operations context name = .ok l) :
    ∃ rows, context.db.query "SELECT operation_auth_name, operation_code FROM geoid_model WHERE name = ?" #[name] = .ok rows
      ∧ List.Forall₂ (Named (Gen.crs.ignf_definition.deep Rs.loopFuel) context.db) rows.toList l.toList := by
  unfold geoid_model_operations at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h ⊢
  obtain ⟨rows, hq, h⟩ := LotC.bind_eq_ok h
  refine ⟨rows, hq, ?_⟩
  have := sequence_ok _ _ h
  rw [Array.toList_map, List.forall₂_map_left_iff] at this
  exact this

/-- The operations of a grid are exactly those its rows name, in order; one that cannot be built is an error, never left out. -/
theorem n1_grid_name_operations (context : CoordinateOperationContext α) (grid : String) (l : Array (CoordinateOperation α))
    (h : grid_name_operations context grid = .ok l) :
    ∃ rows, context.db.query "SELECT auth_name, code FROM grid_transformation WHERE grid_name = ? OR grid_name IN (SELECT original_grid_name FROM grid_alternatives WHERE proj_grid_name = ?) ORDER BY auth_name, code" #[grid, grid] = .ok rows
      ∧ List.Forall₂ (Named (Gen.crs.ignf_definition.deep Rs.loopFuel) context.db) rows.toList l.toList := by
  unfold grid_name_operations at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h ⊢
  obtain ⟨rows, hq, h⟩ := LotC.bind_eq_ok h
  refine ⟨rows, hq, ?_⟩
  have := sequence_ok _ _ h
  rw [Array.toList_map, List.forall₂_map_left_iff] at this
  exact this

/-- An operation made of one row of an answer of the database, in the direction asked for. -/
def FromRegistry (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (source target : String × String)
    (search : RegistrySearch) (grids : AlternativeGridNames) (o : CoordinateOperation α) : Prop :=
  ∃ sql params rows, db.query sql params = .ok rows ∧ ∃ row ∈ rows, Made r db source target search grids row o

theorem from_registry (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (authority : String)
    (source target : String × String) (boxes : Option (BoundingBox α) × Option (BoundingBox α)) (search : RegistrySearch)
    (grids : AlternativeGridNames) (l : Array (CoordinateOperation α))
    (h : operations_between.once r db authority source target boxes search grids = .ok l) :
    ∀ o ∈ l, FromRegistry r db source target search grids o := by
  obtain ⟨sql, params, rows, q, used, a, _, c⟩ := operations_between_once r db authority source target boxes search grids l h
  intro o ho
  have : ∃ row ∈ used, Made r db source target search grids row o := by
    obtain ⟨len, f⟩ := List.forall₂_iff_get.mp c
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr ho)
    have := f i (by omega) hi
    exact ⟨_, List.getElem_mem _, by rw [← e]; exact this⟩
  obtain ⟨row, hr, m⟩ := this
  exact ⟨sql, params, rows, q, row, a row hr, m⟩

/-- The grids of an operation are all at hand. -/
def GridsAtHand (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Prop :=
  ∃ g, o.grids_needed context.db context.grid_availability = .ok g ∧ g.all (fun grid => grid.info.available) = true

theorem available (context : CoordinateOperationContext α) (P : CoordinateOperation α → Prop) (a l : Array (CoordinateOperation α))
    (ha : ∀ o ∈ a, P o) (h : (if context.discards_missing_grids = true then retain_available_grids context a else .ok a) = .ok l) :
    ∀ o ∈ l, P o ∧ (context.discards_missing_grids = true → GridsAtHand context o) := by
  intro o ho
  split at h
  · have k := M2.retain_available_grids_ok context a l h
    exact ⟨ha o (Array.mem_toList_iff.mp (k.1.subset (Array.mem_toList_iff.mpr ho))), fun _ => k.2 o ho⟩
  · rename_i n
    cases h
    exact ⟨ha o ho, fun k => absurd k n⟩

/-- An operation the registry gives directly between two CRSs: made of one row of an answer of the database, turned the way asked for; when
the grids that are missing are not wanted, all of its grids are at hand. -/
def Direct (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (source target : String × String)
    (o : CoordinateOperation α) : Prop :=
  FromRegistry r context.db source target (match context.superseded with | .Discard => .Both | .Keep => .BothKeepingSuperseded)
      context.alternative_grid_names o
    ∧ (context.discards_missing_grids = true → GridsAtHand context o)

/-- Each operation the registry gives directly between two CRSs, over all the authorities tried, is made of one row the database answered,
turned the way asked for. When the grids that are missing are not wanted, its grids are all at hand. -/
theorem n1_direct_registry_operations (context : CoordinateOperationContext α) (source target : String × String)
    (boxes : Option (BoundingBox α) × Option (BoundingBox α)) (l : Array (CoordinateOperation α))
    (h : direct_registry_operations context source target boxes = .ok l) :
    ∀ o ∈ l, Direct (Gen.crs.ignf_definition.deep 999999) context source target o := by
  change direct_registry_operations.once (Gen.crs.ignf_definition.deep (999999 + 1)) context source target boxes = .ok l at h
  have rd := fun a b s l h => from_registry (Gen.crs.ignf_definition.deep (α := α) 999999) context.db a source target b s context.alternative_grid_names l h
  change ∀ a b s l, (Gen.crs.ignf_definition.deep (α := α) (999999 + 1) ()).part1.iso19111_factory_operations_between context.db a source target b s
    context.alternative_grid_names = .ok l → _ at rd
  generalize Gen.crs.ignf_definition.deep (α := α) (999999 + 1) = r at h rd
  generalize Gen.crs.ignf_definition.deep (α := α) 999999 = r' at rd ⊢
  unfold direct_registry_operations.once at h
  obtain ⟨authorities, _, h⟩ := LotC.bind_eq_ok h
  obtain ⟨s, hs, h⟩ := LotC.bind_eq_ok h
  let G := fun s : Option (Array (CoordinateOperation α)) × Array (CoordinateOperation α) =>
    (∀ o ∈ s.2, Direct r' context source target o) ∧ ∀ v, s.1 = some v → ∀ o ∈ v, Direct r' context source target o
  suffices k : G s by
    dsimp only at h
    split at h
    · next v e => cases h; exact k.2 _ e
    · cases h; exact fun o ho => absurd ho (Array.not_mem_empty o)
  refine LotC.array_inv_e _ _ _ _ (fun _ s => G s) G ⟨fun o ho => absurd ho (Array.not_mem_empty o), fun v e => absurd e (by simp)⟩ (fun _ h => h) ?_ hs
  rintro i hi ⟨early, found⟩ t ⟨good, before⟩ ht
  obtain ⟨operations, ho, ht⟩ := LotC.bind_eq_ok ht
  have read := rd _ _ _ _ ho
  have grow : ∀ new : Array (CoordinateOperation α), (∀ o ∈ new, Direct r' context source target o) →
      ∀ o ∈ found ++ new, Direct r' context source target o := by
    intro new hn o ho
    rcases Array.mem_append.mp ho with ho | ho
    · exact good o ho
    · exact hn o ho
  split at ht
  · rename_i d
    obtain ⟨kept, hk, ht⟩ := LotC.bind_eq_ok ht
    have := grow kept (available context _ operations kept read (by rw [ite_eq_left d]; exact hk))
    dsimp only at ht
    split at ht <;> (cases ht; first | exact ⟨this, fun v e => by cases e; exact this⟩ | exact ⟨this, fun v e => absurd e (by simp)⟩ | exact ⟨this, before⟩)
  · rename_i d
    have := grow operations (available context _ operations operations read (by rw [ite_eq_right d]))
    dsimp only at ht
    split at ht <;> (cases ht; first | exact ⟨this, fun v e => by cases e; exact this⟩ | exact ⟨this, fun v e => absurd e (by simp)⟩ | exact ⟨this, before⟩)

/-- An operation that arrives at (or, inverted, leaves) a CRS of the registry. -/
def Arrives (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (target : String × String)
    (o : CoordinateOperation α) : Prop :=
  FromRegistry r context.db ("", "") target (match context.superseded with | .Discard => .IntoTarget | .Keep => .IntoTargetKeepingSuperseded)
      context.alternative_grid_names o
    ∧ (context.discards_missing_grids = true → GridsAtHand context o)

theorem find_ops_once (r r' : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (target : Crs α)
    (extents : SortExtents α) (l : Array (CoordinateOperation α))
    (rd : ∀ a t b s l, (r ()).part1.iso19111_factory_operations_between context.db a ("", "") t b s context.alternative_grid_names = .ok l →
      ∀ o ∈ l, FromRegistry r' context.db ("", "") t s context.alternative_grid_names o)
    (h : find_ops_in_registry_direct_to.once r context target extents = .ok l) :
    l = #[] ∨ ∃ id : String × String, id.1 ≠ "" ∧ ∃ found, found ≠ #[] ∧ (∀ o ∈ found, Arrives r' context id o)
      ∧ l = ((r ()).part1.iso19111_factory_filter_and_sort found context extents).operations := by
  unfold find_ops_in_registry_direct_to.once at h
  extract_lets boxes ids nothing search inner more at h
  let Right := fun l : Array (CoordinateOperation α) => ∃ id : String × String, id.1 ≠ "" ∧ ∃ found, found ≠ #[]
      ∧ (∀ o ∈ found, Arrives r' context id o) ∧ l = ((r ()).part1.iso19111_factory_filter_and_sort found context extents).operations
  have tail : ∀ u ids, inner u ids = .ok l → l = #[] ∨ Right l := by
    intro u ids h
    obtain ⟨s, hs, h⟩ := LotC.bind_eq_ok h
    have good : ∀ l, s.1 = some l → Right l := by
      refine LotC.array_inv_e _ _ _ _ (fun _ (s : Option (Array (CoordinateOperation α)) × Unit) => ∀ l, s.1 = some l → Right l)
        (fun s => ∀ l, s.1 = some l → Right l) (fun l h => by cases h) (fun _ h => h) ?_ hs
      intro i hi s t hr ht
      generalize ids[i] = id at ht
      obtain ⟨auth, code⟩ := id
      dsimp only at ht
      split at ht
      · cases ht; intro l h; cases h
      rename_i nonempty
      obtain ⟨authorities, _, ht⟩ := LotC.bind_eq_ok ht
      obtain ⟨s2, hs2, ht⟩ := LotC.bind_eq_ok ht
      have inside : ∀ l, s2.1 = some l → Right l := by
        refine LotC.array_inv_e _ _ _ _ (fun _ (s : Option (Array (CoordinateOperation α)) × Array (CoordinateOperation α)) =>
            s.1 = none ∧ ∀ o ∈ s.2, Arrives r' context (auth, code) o)
          (fun s => ∀ l, s.1 = some l → Right l) ⟨rfl, fun o ho => absurd ho (Array.not_mem_empty o)⟩
          (fun s h l e => by rw [h.1] at e; cases e) ?_ hs2
        intro j hj s t hr ht
        obtain ⟨res, hres⟩ := s
        obtain ⟨e, hr⟩ := hr
        dsimp only at e hr ht
        obtain ⟨operations, ho, ht⟩ := LotC.bind_eq_ok ht
        have read := rd _ _ _ _ _ ho
        have grow : ∀ new : Array (CoordinateOperation α), (∀ o ∈ new, Arrives r' context (auth, code) o) →
            ∀ o ∈ hres ++ new, Arrives r' context (auth, code) o := by
          intro new hn o ho
          rcases Array.mem_append.mp ho with ho | ho
          · exact hr o ho
          · exact hn o ho
        have fin : ∀ new : Array (CoordinateOperation α), (∀ o ∈ new, Arrives r' context (auth, code) o) →
            (if authorities[j] = "PROJ" then pure (ForInStep.yield (none, hres ++ new))
              else if ¬ (hres ++ new).isEmpty = true then
                pure (ForInStep.done (some ((r ()).part1.iso19111_factory_filter_and_sort (hres ++ new) context extents).operations, hres ++ new))
              else pure (ForInStep.yield (none, hres ++ new)) : Except FactoryError _) = .ok t →
            (match (generalizing := false) t with
              | .done s => ∀ l, s.1 = some l → Right l
              | .yield s => s.1 = none ∧ ∀ o ∈ s.2, Arrives r' context (auth, code) o) := by
          intro new hn ht
          split at ht
          · cases ht; exact ⟨rfl, grow new hn⟩
          · split at ht
            · rename_i some'
              cases ht
              intro l e
              cases e
              exact ⟨(auth, code), by simpa using nonempty, _, by simpa using some', grow new hn, rfl⟩
            · cases ht; exact ⟨rfl, grow new hn⟩
        split at ht
        · rename_i d
          obtain ⟨kept, hk, ht⟩ := LotC.bind_eq_ok ht
          have := fin kept (available context _ operations kept read (by rw [ite_eq_left d]; exact hk)) ht
          cases t <;> exact this
        · rename_i d
          have := fin operations (available context _ operations operations read (by rw [ite_eq_right d])) ht
          cases t <;> exact this
      split at ht
      · rename_i l' e
        cases ht
        intro l h
        cases h
        exact inside _ e
      · cases ht; intro l h; cases h
    dsimp only at h
    split at h
    · rename_i l' e
      cases h
      exact Or.inr (good _ e)
    · cases h; exact Or.inl rfl
  split at h <;> exact tail () _ h

/-- The operations of the registry into a CRS: none, or, for one identifier with an authority, what the filter keeps of operations each made
of one row the database answered, turned so as to arrive at that CRS, with their grids at hand when the missing ones are not wanted. -/
theorem n1_find_ops_in_registry_direct_to (context : CoordinateOperationContext α) (target : Crs α) (extents : SortExtents α)
    (l : Array (CoordinateOperation α)) (h : find_ops_in_registry_direct_to context target extents = .ok l) :
    l = #[] ∨ ∃ id : String × String, id.1 ≠ "" ∧ ∃ found, found ≠ #[]
      ∧ (∀ o ∈ found, Arrives (Gen.crs.ignf_definition.deep 999999) context id o)
      ∧ l = (filter_and_sort.once (Gen.crs.ignf_definition.deep 999999) found context extents).operations :=
  find_ops_once (Gen.crs.ignf_definition.deep (999999 + 1)) (Gen.crs.ignf_definition.deep 999999) context target extents l
    (fun a t b s l h => from_registry (Gen.crs.ignf_definition.deep (α := α) 999999) context.db a ("", "") t b s context.alternative_grid_names l h) h

end ProjModel.N1Registry
