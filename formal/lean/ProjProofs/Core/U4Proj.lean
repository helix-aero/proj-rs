import ProjProofs.Reals
import ProjModel.Gen.bin.proj_cli.s17
import ProjModel.Gen.bin.proj_cli.monitor.s04

/-! # The parts of `proj` -/

namespace ProjModel

open Gen.bin.proj_cli

private theorem u4_proj_loop {β σ : Type} (f : β → σ → Id (ForInStep σ)) (g : σ → β → σ) (h : ∀ a s, f a s = ForInStep.yield (g s a)) (l : Array β) (s : σ) :
    forIn (m := Id) l s f = l.foldl g s := by
  simp only [← Array.foldl_toList, ← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, bind, h, List.foldl_cons]; exact ih _

/-! ## The axes of the CRS -/

/-- The value of one axis: its easting or its northing, with its sign. -/
def u4_slot (e n : ℝ) (s : Slot × ℝ) : ℝ := s.2 * match s.1 with | .East => e | .North => n

/-- The output of `proj` follows the axes of the CRS, and `-I` puts them back: with one easting and one northing whose signs are 1 or -1, reading
what was written gives the easting and the northing again. -/
theorem u4_proj_axes (a b : Slot) (s t e n : ℝ) (first : Bool) :
    let axes : CrsAxes ℝ := { slots := #[(a, s), (b, t)], northing_first := first }
    axes.in_crs_axes e n = (u4_slot e n (a, s), u4_slot e n (b, t)) ∧
    (a ≠ b → s ^ 2 = 1 → t ^ 2 = 1 → axes.in_east_north (axes.in_crs_axes e n).1 (axes.in_crs_axes e n).2 = (e, n)) := by
  intro axes
  have h : axes.in_crs_axes e n = (u4_slot e n (a, s), u4_slot e n (b, t)) := by
    cases a <;> cases b <;> simp [axes, CrsAxes.in_crs_axes, Id.run, u4_slot, Rs.idx] <;> rfl
  refine ⟨h, fun ne h1 h2 => ?_⟩
  rw [h]
  have k : ∀ x y : ℝ, axes.in_east_north x y = match (generalizing := false) a, b with
      | .East, .East => (t * y, 0.0) | .East, .North => (s * x, t * y) | .North, .East => (t * y, s * x) | .North, .North => (0.0, t * y) := by
    intro x y; clear h ne; cases a <;> cases b <;> simp [axes, CrsAxes.in_east_north, Id.run, pure] <;> rfl
  rw [k]
  cases a <;> cases b
  · exact absurd rfl ne
  · simp only [u4_slot]; exact Prod.ext (by linear_combination e * h1) (by linear_combination n * h2)
  · simp only [u4_slot]; exact Prod.ext (by linear_combination e * h2) (by linear_combination n * h1)
  · exact absurd rfl ne

variable {α : Type} [Num α]

/-- The axes of a projected CRS. With less than two axes they are east then north. Otherwise the northing is first when the first axis points north or south;
when both point the same way, their names decide. An order of the axes that is not known is east then north. -/
theorem u4_proj_axes_of (p : Gen.iso19111.model.ProjectedCRS α) :
    let axes := (p.coordinate_system' (α := α)).axes' (α := α)
    let vertical := fun a : Gen.iso19111.model.Axis α => a.direction' (α := α) = "north" ∨ a.direction' (α := α) = "south"
    let named := fun (a : Gen.iso19111.model.Axis α) (w : String) => ∃ t, Rs.getStr (a.name' (α := α)) 0 (Rs.slen w) = some t ∧ Rs.eqIgnoreCase t w = true
    (axes.size < 2 → CrsAxes.of p = CrsAxes.EAST_NORTH) ∧
    (∀ a b, 2 ≤ axes.size → axes[0]? = some a → axes[1]? = some b →
      ((CrsAxes.of p).northing_first = true ↔ if a.direction' (α := α) = b.direction' (α := α) ∧ vertical a then named a "northing" ∧ named b "easting" else vertical a) ∧
      (CrsAxes.of p).slots = match p.axis_order (α := α) with
        | none => #[(Slot.East, 1.0), (Slot.North, 1.0)]
        | some order => order.map fun k => (if k.natAbs = 1 then Slot.East else Slot.North, Num.ofInt k.sign)) := by
  intro axes vertical named
  constructor
  · intro h
    unfold CrsAxes.of
    have : ¬ 2 ≤ ((p.coordinate_system' (α := α)).axes' (α := α)).size := by simpa [axes] using h
    simp only [Id.run, pure, this, not_false_eq_true, ite_true]
  · intro a b h ha hb
    have hv : ∀ a : Gen.iso19111.model.Axis α, (match a.direction' (α := α) with | "north" | "south" => true | _ => false) = true ↔ vertical a := by
      intro a; simp only [vertical]; split <;> simp_all
    have hn : ∀ (a : Gen.iso19111.model.Axis α) (w : String), ((Option.map (fun start => Rs.eqIgnoreCase start w) (Rs.getStr (a.name' (α := α)) 0 (Rs.slen w))).getD false) = true ↔ named a w := by
      intro a w; simp only [named]; cases Rs.getStr (a.name' (α := α)) 0 (Rs.slen w) <;> simp
    have h0 : Rs.idx axes 0 = a := by simp [Rs.idx, Array.getD_eq_getD_getElem?, ha]
    have h1 : Rs.idx axes 1 = b := by simp [Rs.idx, Array.getD_eq_getD_getElem?, hb]
    unfold CrsAxes.of
    simp only [Id.run, pure, show ¬ ¬ 2 ≤ ((p.coordinate_system' (α := α)).axes' (α := α)).size from not_not.mpr h, ite_false]
    simp only [axes] at h0 h1
    simp only [h0, h1]
    constructor
    · by_cases hd : a.direction' (α := α) = b.direction' (α := α) ∧ vertical a
      · rw [ite_eq_left ⟨hd.1, (hv a).mpr hd.2⟩, ite_eq_left hd, Bool.and_eq_true, hn, hn]
      · rw [ite_eq_right (fun k => hd ⟨k.1, (hv a).mp k.2⟩), ite_eq_right hd]; exact hv a
    · cases p.axis_order (α := α) with
      | none => rfl
      | some order =>
        have e : ∀ k : Int, (Int.ofNat k.natAbs = 1) = (k.natAbs = 1) := fun k => by simp only [Int.ofNat_eq_natCast, Nat.cast_eq_one]
        simp only [Option.map_some, Option.getD_some, e]

/-! ## One point -/

/-- The forward projection of `proj`. A latitude beyond a pole is refused, but up to 1e-12 past the north pole it is the pole; a longitude beyond 10 radians is refused;
then the operation decides, and its easting and northing follow the axes of the CRS. -/
theorem u4_proj_project (job : Job α) (lon lat : α) :
    let past := Num.abs lat > Rs.fracPi2
    let close := lat > 0.0 ∧ lat - Rs.fracPi2 ≤ 1.0e-12
    job.project lon lat = if (past ∧ ¬ close) ∨ Num.abs lon > 10.0 then .error ()
      else match job.operation.forward { x := lon, y := if past then Rs.fracPi2 else lat, z := 0.0, t := 0.0 } with
        | .error _ => .error ()
        | .ok p => .ok (job.axes.in_crs_axes p.x p.y) := by
  intro past close
  unfold Job.project
  by_cases h1 : past <;> by_cases h2 : close <;> by_cases h3 : Num.abs lon > 10.0
  all_goals
    simp only [past] at h1
    simp only [close] at h2
    simp only [h1, h2, h3, past, close, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, true_and, and_true, not_true_eq_false, not_false_eq_true, or_true, or_false, false_or, true_or, false_and, and_false, and_self, ite_true, ite_false]
  all_goals
    first
    | rfl
    | (cases Gen.engine.Operation.forward (α := α) job.operation _ <;> rfl)

/-- The inverse projection of `proj`: the two numbers become an easting and a northing, and the operation gives a longitude and a latitude or refuses. -/
theorem u4_proj_unproject (job : Job α) (first second : α) : job.unproject first second =
    match job.operation.inverse { x := (job.axes.in_east_north first second).1, y := (job.axes.in_east_north first second).2, z := 0.0, t := 0.0 } with
    | .error _ => .error ()
    | .ok p => .ok (p.x, p.y) := by
  unfold Job.unproject
  simp only [bind, Except.bind, pure, Except.pure]
  cases Gen.engine.Operation.inverse (α := α) job.operation _ <;> rfl

/-- The six numbers of `-S` are given exactly when the operation gives its factors and all six are finite. The angular distortion is in degrees. -/
theorem u4_proj_factors (job : Job α) (lam phi : α) (v : Array α) : job.factors lam phi = .ok v ↔ ∃ f, job.operation.factors lam phi = .ok f ∧
    v = #[f.meridional_scale, f.parallel_scale, f.areal_scale, Rs.toDegrees f.angular_distortion, f.tissot_semimajor, f.tissot_semiminor] ∧ ∀ x ∈ v, Num.isFinite x = true := by
  unfold Job.factors
  simp only [bind, Except.bind, pure, Except.pure]
  cases Gen.engine.Operation.factors (α := α) job.operation lam phi with
  | error e => simp [Except.mapError]
  | ok f =>
    simp only [Except.mapError, Except.ok.injEq, exists_eq_left']
    split
    · next h =>
      rw [Array.all_eq_true'] at h
      constructor
      · intro k; cases k; exact ⟨rfl, h⟩
      · rintro ⟨rfl, -⟩; rfl
    · next h =>
      rw [Array.all_eq_true'] at h
      constructor
      · intro k; cases k
      · rintro ⟨rfl, k⟩; exact absurd k h

/-- `-m` takes `1/x`, `1:x` or a number; it is refused exactly when the factor is 0 or not finite. -/
theorem u4_proj_scale_argument (text : String) :
    let front := Rs.getStr text 0 2
    let x := if front = some "1/" ∨ front = some "1:" then (1.0 : α) / (Gen.dms.strtod (α := α) (Rs.slice (Rs.bytes text) 2 (Rs.bytes text).size)).1 else (Gen.dms.strtod (α := α) (Rs.bytes text)).1
    scale_argument text = if Num.eq x 0.0 ∨ Num.isFinite x = false then .error "invalid scale argument" else .ok x := by
  intro front x
  unfold scale_argument
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Bool.not_eq_true, x, front]
  split
  · next h => simp only [h, true_or, ite_true]; rfl
  · next h => simp only [h, or_true, ite_true]; rfl
  · next h1 h2 =>
    have h1 : ¬ Rs.getStr text 0 2 = some "1/" := h1
    have h2 : ¬ Rs.getStr text 0 2 = some "1:" := h2
    simp only [h1, h2, or_self, ite_false]

/-- The projection and the axes a CRS gives: a projected CRS, or the first part of a compound one. Every refusal: the database, a text that is not a CRS,
a CRS that is not projected, a projection without a PROJ string. -/
theorem u4_proj_projected_definition (text d : String) (a : CrsAxes α) :
    projected_definition text = .ok (d, a) ↔ ∃ db crs p, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧
      Gen.iso19111.json.create_from_user_input text db = .ok crs ∧
      (let r := Gen.iso19111.factory.CoordinateOperationContext.resolved_crs (α := α) (Gen.iso19111.factory.CoordinateOperationContext.create db "") crs
       r = .Projected p ∨ ∃ c, r = .Compound c ∧ Rs.getO (c.components' (α := α)) 0 = some (.Projected p)) ∧
      p.export_to_proj_string (α := α) = .ok d ∧ a = CrsAxes.of p := by
  unfold projected_definition
  simp only [bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases h1 : Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => simp [Except.mapError, Except.bind]
  | ok db =>
    cases h2 : Gen.iso19111.json.create_from_user_input text db with
    | error e => simp [Except.mapError, Except.bind, h2]
    | ok crs =>
      simp only [Except.mapError, Except.bind, h2]
      generalize hr : Gen.iso19111.factory.CoordinateOperationContext.resolved_crs (α := α) (Gen.iso19111.factory.CoordinateOperationContext.create db "") crs = r
      constructor
      · intro h
        split at h
        · next p => exact ⟨db, crs, p, rfl, h2, .inl hr, by
            cases he : p.export_to_proj_string (α := α) with
            | error e => simp only [he, reduceCtorEq] at h
            | ok t => simp only [he] at h; cases h; exact ⟨rfl, rfl⟩⟩
        · next c =>
          split at h
          · next p e => exact ⟨db, crs, p, rfl, h2, .inr ⟨c, hr, e⟩, by
            cases he : p.export_to_proj_string (α := α) with
            | error e => simp only [he, reduceCtorEq] at h
            | ok t => simp only [he] at h; cases h; exact ⟨rfl, rfl⟩⟩
          · cases h
        · cases h
      · rintro ⟨db', crs', p, e1, e2, e3, e4, rfl⟩
        cases e1
        rw [h2] at e2
        cases e2
        rw [hr] at e3
        rcases e3 with rfl | ⟨c, rfl, e⟩
        · simp only [e4]
        · simp only [e, e4]

/-- `proj` opens its projection: without a CRS nor a parameter it is refused; the parameters are used as they are, with east then north; `+break_cs2cs_recursion` is added after them.
The output of the forward projection is in degrees when the operation says so or for `o_proj=lat...` and `o_proj=long...`. -/
theorem u4_proj_open (o : Options α) :
    (o.crs = none → o.definition = "" → Job.open' o = .error "missing projection") ∧
    (∀ c m, o.crs = some c → projected_definition (α := α) c = .error m → Job.open' o = .error m) ∧
    ∀ d a, ((o.crs = none ∧ o.definition ≠ "" ∧ d = o.definition ∧ a = CrsAxes.EAST_NORTH) ∨ ∃ c, o.crs = some c ∧ projected_definition c = .ok (d, a)) →
      Job.open' o = match Gen.engine.Operation.create_projection_keeping_unknown (α := α) (d ++ " +break_cs2cs_recursion") with
        | .error e => .error ((Gen.engine.CreateError.fmt (α := α) e "").toOption.getD "")
        | .ok op => .ok { operation := op, axes := a, degrees_inverse := (Gen.engine.Operation.angular_input (α := α) op false), degrees_forward := (Gen.engine.Operation.angular_output (α := α) op false || Rs.contains d (Rs.pStr "o_proj=lat")) || Rs.contains d (Rs.pStr "o_proj=long") } := by
  refine ⟨fun h1 h2 => ?_, fun c m h1 h2 => ?_, fun d a h => ?_⟩
  · unfold Job.open'
    simp only [h1, h2, show ("" : String).isEmpty = true from rfl, ite_true]
    rfl
  · unfold Job.open'
    simp only [h1, h2]
    rfl
  · rcases h with ⟨h1, h2, rfl, rfl⟩ | ⟨c, h1, h2⟩
    · unfold Job.open'
      have h2' : o.definition.isEmpty = false := by simpa using h2
      simp only [h1, h2', Bool.false_eq_true, ite_false, bind, pure, Except.pure]
      cases Gen.engine.Operation.create_projection_keeping_unknown (α := α) (o.definition ++ " +break_cs2cs_recursion") <;> rfl
    · unfold Job.open'
      simp only [h1, h2, bind, Except.bind, pure, Except.pure]
      cases Gen.engine.Operation.create_projection_keeping_unknown (α := α) (d ++ " +break_cs2cs_recursion") <;> rfl

/-- The measure of a point. `-m` scales the input (inverse) or the output (forward). A coordinate that is not finite gives no value. The factors of `-S` are taken at the numbers that were read;
once they failed on a point, every later point writes stars. -/
theorem u4_proj_measure (u v : α) (o : Options α) (job : Job α) (seen : Bool) :
    let scaled := fun (k : Option α) (p : α × α) => match k with | some k => (p.1 * k, p.2 * k) | none => p
    let p := scaled o.prescale (u, v)
    let finite := Num.isFinite p.1 = true ∧ Num.isFinite p.2 = true
    let found := job.factors p.1 p.2
    let bad := seen || (decide finite && found.toOption.isNone)
    let r := measure u v o job seen
    r.1.value = (if finite then ((if o.inverse = true then job.unproject p.1 p.2 else job.project p.1 p.2).toOption.map (scaled o.postscale)) else none) ∧
    (o.factors = false → r.1.factors = none ∧ r.2 = seen) ∧
    (o.factors = true → r.2 = bad ∧ r.1.factors = some (match found with
      | .ok values => if finite ∧ bad = false then "\t<" ++ Rs.join (values.map fun x => (Gen.bin.dms.format_number "%g" x).getD "") " " ++ ">" else "\t<* * * * * *>"
      | .error _ => "\t<* * * * * *>")) := by
  intro scaled p finite found bad r
  simp only [finite, found, bad, r]
  unfold Gen.bin.proj_cli.measure
  simp only [Id.run, pure]
  cases hs : o.prescale
  all_goals
    simp only [p, scaled, hs]
    generalize job.factors _ _ = f
    generalize Num.isFinite (α := α) _ = fa
    generalize Num.isFinite (α := α) _ = fb
    generalize (if o.inverse = true then job.unproject _ _ else job.project _ _) = w
    cases fa <;> cases fb <;> cases hf : o.factors
    all_goals
      simp only [Bool.and_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, and_true, and_false, and_self, true_and, false_and, ite_true, ite_false, decide_true, decide_false, Bool.or_false, Bool.true_and, Bool.false_and,
        true_implies, false_implies, reduceCtorEq]
    all_goals
      first
      | done
      | rfl
      | (cases f <;> rfl)
      | (cases f <;> cases seen <;> cases w <;> cases o.postscale <;> first | exact ⟨rfl, rfl, rfl⟩)

/-! ## What is written -/

/-- The coordinates of a point: two numbers and a tab, in the order `-s` turns over. Inverse without a format: degrees, minutes and seconds. Otherwise a C format, `%.2f` when none is given,
on degrees when the operation gives an angle. -/
theorem u4_proj_coordinates_text (a b : α) (o : Options α) (job : Job α) :
    let deg := if (if o.inverse = true then job.degrees_inverse else job.degrees_forward) = true then (a * Gen.bin.dms.RAD_TO_DEG, b * Gen.bin.dms.RAD_TO_DEG) else (a, b)
    let number := fun f x => (Gen.bin.dms.format_number (α := α) f x).getD ""
    let texts := if o.inverse = true ∧ o.oform = none then (Gen.bin.dms.rtodms a o.dms ('E'.toNat : Int) ('W'.toNat : Int), Gen.bin.dms.rtodms b o.dms ('N'.toNat : Int) ('S'.toNat : Int))
      else (number (o.oform.getD "%.2f") deg.1, number (o.oform.getD "%.2f") deg.2)
    coordinates_text a b o job = if o.reversal.output = true then texts.2 ++ "\t" ++ texts.1 else texts.1 ++ "\t" ++ texts.2 := by
  intro deg number texts
  unfold coordinates_text joined
  cases h1 : o.inverse <;> cases h2 : o.oform <;> cases h3 : o.reversal.output <;> simp only [texts, deg, number, h1, h2, h3, Bool.false_eq_true, ite_true, ite_false, and_true, and_false, false_and, reduceCtorEq, Option.getD_some, Option.getD_none] <;> rfl

/-- The text of a point: its coordinates, or the text of `-e` for a point without a value; then its factors. In binary, 16 bytes: two infinities for a point without a value. -/
theorem u4_proj_outputs (m : Measure α) (o : Options α) (job : Job α) :
    text_out m o job = (match m.value with | some (a, b) => coordinates_text a b o job | none => o.error_text) ++ m.factors.getD "" ∧
    binary_out m = Gen.outside.number_bytes (m.value.getD (Num.infinity, Num.infinity)).1 ++ Gen.outside.number_bytes (m.value.getD (Num.infinity, Num.infinity)).2 ∧
    (o.tag' (α := α) = o.tag.getD ('#'.toNat : Int)) := by
  refine ⟨?_, rfl, rfl⟩
  unfold text_out
  simp only [Id.run, pure]
  cases m.factors <;> simp <;> rfl

/-- One line of `proj`: two numbers are read one after the other (plain numbers for the inverse, angles forward), `-r` turns them over, and the rest of the line is copied after
the result. `-E` writes first what was read, and a tab. In binary only the 16 bytes are written. -/
theorem u4_proj_record (line : Array Int) (o : Options α) (job : Job α) (seen : Bool) :
    let read := fun s : Int => (if o.inverse = true then Gen.dms.strtod (α := α) else Gen.bin.dms.dmstor) (Rs.slice line s (Int.ofNat line.size))
    let r1 := read 0
    let r2 := read (0 + r1.2)
    let stop := 0 + r1.2 + r2.2
    let m := if o.reversal.input = true then measure r2.1 r1.1 o job seen else measure r1.1 r2.1 o job seen
    record line o job seen = (if o.binary.output = true then binary_out m.1
      else (if o.echo = true then (Rs.slice line 0 stop).push 9 else #[]) ++ Rs.bytes (text_out m.1 o job) ++ Rs.slice line stop (Int.ofNat line.size), m.2) := by
  intro read r1 r2 stop m
  unfold record
  simp only [Id.run, pure]
  cases h1 : o.inverse <;> cases h2 : o.reversal.input <;> cases h3 : o.binary.output <;> cases h4 : o.echo <;>
    simp only [m, stop, r2, r1, read, h1, h2, h3, h4, Bool.false_eq_true, ite_true, ite_false, Array.empty_append]

/-! ## Lists -/

/-- One line of the list of `-l`: the name and the first line of the description, or the whole of it with `-lP`. -/
def u4_projection_line (detail : Detail) (e : Gen.listing.ProjectionEntry) : String :=
  e.id' ++ " : " ++ (if detail = .Full then e.description else (Rs.getO (Rs.split e.description (Rs.pChar '\n')) 0).getD "") ++ "\n"

/-- `proj -l` writes the table of projections in its order, one entry after the other, without `latlong`, `longlat` and `geocent`. -/
theorem u4_proj_projections (detail : Detail) : projections (α := α) detail =
    String.join (((Gen.listing.PROJECTIONS (α := α)).toList.filter fun e => !(["latlong", "longlat", "geocent"].contains e.id')).map (u4_projection_line detail)) := by
  unfold projections
  simp only [Id.run, pure, bind]
  generalize Gen.listing.PROJECTIONS (α := α) = table
  have key : ∀ (l : List Gen.listing.ProjectionEntry) (out : String), l.foldl (fun out e => if ["latlong", "longlat", "geocent"].contains e.id' = true then out else out ++ u4_projection_line detail e) out =
      out ++ String.join ((l.filter fun e => !(["latlong", "longlat", "geocent"].contains e.id')).map (u4_projection_line detail)) := by
    intro l
    induction l with
    | nil => intro out; apply String.toList_inj.mp; simp
    | cons e l ih =>
      intro out
      rw [List.foldl_cons, ih, List.filter_cons]
      cases ["latlong", "longlat", "geocent"].contains e.id' <;> (apply String.toList_inj.mp; simp)
  refine (u4_proj_loop _ (fun out e => if ["latlong", "longlat", "geocent"].contains e.id' = true then out else out ++ u4_projection_line detail e) ?_ table "").trans ?_
  · intro e out
    split
    · next k => simp [k]
    · next k => simp [k]
    · next k => simp [k]
    · next h1 h2 h3 =>
      have k : ¬ ["latlong", "longlat", "geocent"].contains e.id' = true := by simp; exact ⟨h1, h2, h3⟩
      rw [ite_eq_right k, ite_eq_right (by decide)]
      unfold u4_projection_line
      split
      · congr 1; apply String.toList_inj.mp; simp
      · congr 1; apply String.toList_inj.mp; simp
  · rw [← Array.foldl_toList, key]; apply String.toList_inj.mp; simp

/-- `proj -l=ID` writes the entry of the table with that name, the name on nine columns, and nothing for a name that is not in the table. -/
theorem u4_proj_projection (id : String) :
    ((∀ e ∈ Gen.listing.PROJECTIONS (α := α), e.id' ≠ id) → projection (α := α) id = "") ∧
    ((∃ e ∈ Gen.listing.PROJECTIONS (α := α), e.id' = id) → ∃ e ∈ Gen.listing.PROJECTIONS (α := α), e.id' = id ∧
      projection (α := α) id = Rs.padLeft 9 ' ' id ++ " : " ++ e.description ++ "\n") := by
  unfold projection
  generalize Gen.listing.PROJECTIONS (α := α) = table
  cases h : table.find? (fun e => decide (e.id' = id)) with
  | none =>
    have h := Array.find?_eq_none.mp h
    refine ⟨fun _ => rfl, ?_⟩
    rintro ⟨e, he, k⟩
    exact absurd (decide_eq_true k) (h e he)
  | some e =>
    have k : e.id' = id := by have := Array.find?_some h; simpa using this
    have m := Array.mem_of_find?_eq_some h
    refine ⟨fun q => absurd k (q e m), fun _ => ⟨e, m, k, ?_⟩⟩
    simp only [k]

local macro "u4_say" w:ident s:ident : tactic => `(tactic|
  (generalize hx : (Rs.bytes _ : Array Int) = b
   rcases $w $s _ with k | ⟨k, k2⟩
   · rw [hx] at k; simp only [k]
   · rw [hx] at k; simp only [k, k2]))

/-- The letter after `-l` picks the list, which goes to the standard output with status 0; another letter is refused with status 1 and nothing is written on the standard output. -/
theorem u4_proj_list_switch (program list : String) (out err : Gen.outside.Sink) :
    list_switch (α := α) program list out err = match Rs.getO (Rs.chars list) 0 with
      | none | some 'p' => (0, out.print (α := α) (projections (α := α) .Name), err)
      | some 'P' => (0, out.print (α := α) (projections (α := α) .Full), err)
      | some '=' => (0, out.print (α := α) (projection (α := α) (Rs.sliceStr list 1 (Rs.slen list))), err)
      | some 'e' => (0, out.print (α := α) (Gen.bin.lists.ellipsoids (α := α)), err)
      | some 'u' => (0, out.print (α := α) (Gen.bin.lists.units (α := α)), err)
      | some c => (1, out, err.print (α := α) (program ++ ": invalid list option: l" ++ String.singleton c ++ "\n")) := by
  have w : ∀ (s : Gen.outside.Sink) (t : String), (s.write_all (α := α) (Rs.bytes t) = .ok (s.print (α := α) t)) ∨
      (s.write_all (α := α) (Rs.bytes t) = .error (Gen.outside.IoError.new (α := α) Gen.outside.ErrorKind.PermissionDenied "Permission denied (os error 13)") ∧ s.print (α := α) t = s) := by
    rintro ⟨l, op⟩ t
    cases op
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  unfold list_switch
  simp only [Id.run, pure]
  split
  · next h => simp only [h]; u4_say w out
  · next h => simp only [h]; u4_say w out
  · next h => simp only [h]; u4_say w out
  · next h => simp only [h]; u4_say w out
  · next h => simp only [h]; u4_say w out
  · next h => simp only [h]; u4_say w out
  · next c h1 h2 h3 h4 h5 h =>
    rw [h]
    u4_say w err

/-! ## The monitor -/

section monitor
open Gen.bin.proj_cli.monitor

/-- One line of the parameter list. -/
def u4_list_line (l : List String) : String := "#" ++ String.join (l.map (" +" ++ ·))

private def u4_cost (l : List String) : Int := (l.map fun t => Rs.slen t + 1).sum

/-- The parameter list: every parameter once, in order, each one written as ` +text`, on lines that start with `#`. A line of two parameters or more
holds at most 72 columns, as `pr_list` counts them (a space and the text, the `+` left out). Without a parameter there is a `#` alone, without an end of line. -/
theorem u4_proj_push_list (out : String) (items : Array Gen.engine.ParamUse) : ∃ lines : List (List String),
    lines.flatten = items.toList.map (·.text) ∧
    push_list (α := α) out items = out ++ (if items = #[] then "#" else String.join (lines.map fun l => u4_list_line l ++ "\n")) ∧
    ∀ l ∈ lines, l.length ≤ 1 ∨ 1 + (l.map fun t => Rs.slen t + 1).sum ≤ 72 := by
  let step := fun (s : String × Int) (item : Gen.engine.ParamUse) =>
    if s.2 + (Rs.slen item.text + 1) > 72 then (s.1 ++ "\n#" ++ " +" ++ item.text, 2 + (Rs.slen item.text + 1)) else (s.1 ++ " +" ++ item.text, s.2 + (Rs.slen item.text + 1))
  have eq : push_list (α := α) out items = let r := items.toList.foldl step (out.push '#', 1); if r.2 > 1 then r.1.push '\n' else r.1 := by
    unfold push_list
    simp only [Id.run, pure, bind]
    rw [u4_proj_loop _ step (by intro a s; simp only [step]; split <;> rfl), ← Array.foldl_toList]
  have inv : ∀ (l : List Gen.engine.ParamUse) (s : String × Int) (seen : List String) (lines : List (List String)) (last : List String),
      (lines ++ [last]).flatten = seen → s.1 = out ++ String.join (lines.map fun l => u4_list_line l ++ "\n") ++ u4_list_line last →
      1 + u4_cost last ≤ s.2 → (1 < s.2 ↔ seen ≠ []) → 1 ≤ s.2 → (∀ l ∈ lines ++ [last], l.length ≤ 1 ∨ 1 + u4_cost l ≤ 72) →
      ∃ (lines : List (List String)) (last : List String), (lines ++ [last]).flatten = seen ++ l.map (·.text) ∧
        (l.foldl step s).1 = out ++ String.join (lines.map fun l => u4_list_line l ++ "\n") ++ u4_list_line last ∧
        (1 < (l.foldl step s).2 ↔ seen ++ l.map (·.text) ≠ []) ∧ (∀ l ∈ lines ++ [last], l.length ≤ 1 ∨ 1 + u4_cost l ≤ 72) := by
    intro l
    induction l with
    | nil => intro s seen lines last h1 h2 h3 h4 h5 h6; exact ⟨lines, last, by simpa using h1, h2, by simpa using h4, h6⟩
    | cons item l ih =>
      intro s seen lines last h1 h2 h3 h4 h5 h6
      have pos : 0 ≤ Rs.slen item.text := by unfold Rs.slen; omega
      have one : u4_cost [item.text] = Rs.slen item.text + 1 := by simp [u4_cost]
      rw [List.foldl_cons]
      have e : seen ++ (item :: l).map (·.text) = (seen ++ [item.text]) ++ l.map (·.text) := by simp
      rw [e]
      by_cases k : s.2 + (Rs.slen item.text + 1) > 72
      · have hs : step s item = (s.1 ++ "\n#" ++ " +" ++ item.text, 2 + (Rs.slen item.text + 1)) := by simp only [step, k, ite_true]
        rw [hs]
        refine ih _ _ (lines ++ [last]) [item.text] (by rw [← h1]; simp) ?_ (by rw [one]; simp only; omega) ⟨fun _ => by simp, fun _ => by simp only; omega⟩ (by simp only; omega) ?_
        · simp only [h2]; apply String.toList_inj.mp; simp [u4_list_line]
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact h6 x hx
          · rw [List.mem_singleton.mp hx]; exact .inl (by simp)
      · have hs : step s item = (s.1 ++ " +" ++ item.text, s.2 + (Rs.slen item.text + 1)) := by simp only [step, k, ite_false]
        have cost : u4_cost (last ++ [item.text]) = u4_cost last + (Rs.slen item.text + 1) := by simp [u4_cost]
        rw [hs]
        refine ih _ _ lines (last ++ [item.text]) (by rw [← h1]; simp) ?_ (by rw [cost]; simp only; omega) ⟨fun _ => by simp, fun _ => by simp only; omega⟩ (by simp only; omega) ?_
        · simp only [h2]; apply String.toList_inj.mp; simp [u4_list_line]
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact h6 x (List.mem_append_left _ hx)
          · rw [List.mem_singleton.mp hx, cost]; exact .inr (by omega)
  obtain ⟨lines, last, k1, k2, k3, k4⟩ := inv items.toList (out.push '#', 1) [] [] [] (by simp) (by apply String.toList_inj.mp; simp [u4_list_line]) (by simp [u4_cost]) (by simp) (by simp)
    (by intro x hx; exact .inl (by simp at hx; simp [hx]))
  refine ⟨lines ++ [last], by simpa using k1, ?_, k4⟩
  rw [eq]
  by_cases em : items = #[]
  · subst em; simp only [List.foldl_nil, ite_true]; apply String.toList_inj.mp; simp
  · have ne : [] ++ items.toList.map (·.text) ≠ [] := by simpa using em
    simp only [k3.mpr ne, gt_iff_lt, ite_true, em, ite_false, k2]
    apply String.toList_inj.mp; simp

/-- The monitor's list: the description of the projection, each of its lines after a `#`, then the parameters that were read, then, when there are any, those that were not. -/
theorem u4_proj_parameter_list (job : Job α) :
    let ps := job.operation.parameters' (α := α)
    let name := (ps.findSome? fun p => Rs.stripPrefix p.text (Rs.pStr "proj=")).getD ""
    let text := ((Gen.listing.PROJECTIONS (α := α)).find? fun e => decide (e.id' = name)).elim "" (·.description)
    let head := "#" ++ String.join (text.toList.map fun c => if c = '\n' then "\n#" else String.singleton c) ++ "\n"
    let read := push_list (α := α) head (ps.filter (·.used))
    parameter_list job = if ∃ p ∈ ps, p.used = false then push_list (α := α) (read ++ "#--- following specified but NOT used\n") (ps.filter fun p => !p.used) else read := by
  intro ps name text head read
  have loop : ∀ t : String, (forIn (m := Id) (Rs.chars t) "#" fun ch s => if ch = '\n' then ForInStep.yield ((s.push ch).push '#') else ForInStep.yield (s.push ch)) =
      "#" ++ String.join (t.toList.map fun c => if c = '\n' then "\n#" else String.singleton c) := by
    intro t
    rw [u4_proj_loop _ (fun (s : String) c => s ++ if c = '\n' then "\n#" else String.singleton c), ← Array.foldl_toList]
    · have : ∀ (l : List Char) (s : String), l.foldl (fun s c => s ++ if c = '\n' then "\n#" else String.singleton c) s = s ++ String.join (l.map fun c => if c = '\n' then "\n#" else String.singleton c) := by
        intro l
        induction l with
        | nil => intro s; apply String.toList_inj.mp; simp
        | cons c l ih => intro s; rw [List.foldl_cons, ih]; apply String.toList_inj.mp; simp
      exact this _ _
    · intro c s
      split
      · next h => subst h; congr 1; apply String.toList_inj.mp; simp
      · congr 1
  have ht : (Option.map (fun entry : Gen.listing.ProjectionEntry => entry.description) ((Gen.listing.PROJECTIONS (α := α)).find? fun e => decide (e.id' = name))).getD "" = text := by
    simp only [text]; cases (Gen.listing.PROJECTIONS (α := α)).find? (fun e => decide (e.id' = name)) <;> rfl
  have hh : String.push ("#" ++ String.join (text.toList.map fun c => if c = '\n' then "\n#" else String.singleton c)) '\n' = head := by
    apply String.toList_inj.mp; simp [head]
  unfold parameter_list
  simp only [Id.run, pure, bind]
  simp only [ps, name] at ht
  rw [ht, loop, hh]
  have ha : (job.operation.parameters' (α := α)).any (fun p => !p.used) = true ↔ ∃ p ∈ ps, p.used = false := by
    rw [Array.any_eq_true']; simp only [ps, Bool.not_eq_true']
  by_cases k : ∃ p ∈ ps, p.used = false
  · rw [ite_eq_left k, ite_eq_left (ha.mpr k)]
  · rw [ite_eq_right k, ite_eq_right (fun q => k (ha.mp q))]

/-- The figure of `-V`: the radius of a sphere, or the semi-major axis, the reciprocal of the flattening and the squared eccentricity. The axis is in the format of `-f`, else `%.3f`. -/
theorem u4_proj_figure (job : Job α) (o : Options α) (a es : α) (h : job.operation.distance_ellipsoid (α := α) = (a, es)) :
    figure job o = if Num.eq es 0.0 then "#Final Earth figure: sphere\n#  Radius: " ++ fmt (o.oform.getD "%.3f") a ++ "\n"
      else "#Final Earth figure: ellipsoid\n#  Major axis (a): " ++ fmt (o.oform.getD "%.3f") a ++ "\n#  1/flattening: " ++ fmt "%.6f" (1.0 / (1.0 - Num.sqrt (1.0 - es))) ++
        "\n#  squared eccentricity: " ++ fmt "%.12f" es ++ "\n" := by
  unfold figure
  simp only [Id.run, pure, h]

/-- The two numbers of a line of `-V`, one after the other, and the bytes after the second; a number in a format, nothing for a bad one. -/
theorem u4_proj_read_pair (text : Array Int) (read : Array Int → α × Int) (f : String) (x : α) :
    let r1 := read text
    let r2 := read (Rs.slice text r1.2 text.size)
    read_pair text read = (r1.1, r2.1, Rs.slice text (r1.2 + r2.2) text.size) ∧ fmt f x = (Gen.bin.dms.format_number f x).getD "" := ⟨rfl, rfl⟩

/-- The block of a point. It is missing exactly when the factors cannot be computed. The easting is written before the northing unless the CRS has its northing first.
Each scale comes with its error in percent, each angle in degrees. -/
theorem u4_proj_block (lam phi x y : α) (job : Job α) (o : Options α) :
    (block lam phi x y job o = none ↔ ∃ e, job.operation.factors (α := α) lam phi = .error e) ∧
    ∀ f, job.operation.factors (α := α) lam phi = .ok f → let number := o.oform.getD (if o.inverse = true then "%.3f" else "%.2f")
      block lam phi x y job o = some ("Longitude: " ++ (Gen.bin.dms.rtodms lam o.dms ('E'.toNat : Int) ('W'.toNat : Int)) ++ " [ " ++ (fmt "%.11g" (lam * Gen.bin.dms.RAD_TO_DEG)) ++ 
        " ]\nLatitude:  " ++ (Gen.bin.dms.rtodms phi o.dms ('N'.toNat : Int) ('S'.toNat : Int)) ++ " [ " ++ (fmt "%.11g" (phi * Gen.bin.dms.RAD_TO_DEG)) ++ 
        " ]\n" ++ (if job.axes.northing_first = true then "Northing (y):  " else "Easting (x):   ") ++ (fmt number x) ++ "\n" ++ (if job.axes.northing_first = true then "Easting (x):   " else "Northing (y):  ") ++ (fmt number y) ++ "\nMeridian scale (h) : " ++ (fmt "%.8f" f.meridional_scale) ++ "  ( " ++ (fmt "%.4g" ((f.meridional_scale - (1.0 : α)) * (100.0 : α))) ++ 
        " % error )\nParallel scale (k) : " ++ (fmt "%.8f" f.parallel_scale) ++ "  ( " ++ (fmt "%.4g" ((f.parallel_scale - (1.0 : α)) * (100.0 : α))) ++ 
        " % error )\nAreal scale (s):     " ++ (fmt "%.8f" f.areal_scale) ++ "  ( " ++ (fmt "%.4g" ((f.areal_scale - (1.0 : α)) * (100.0 : α))) ++ 
        " % error )\nAngular distortion (w): " ++ (fmt "%.3f" (f.angular_distortion * Gen.bin.dms.RAD_TO_DEG)) ++ "\nMeridian/Parallel angle: " ++ (fmt "%.5f" (f.meridian_parallel_angle * Gen.bin.dms.RAD_TO_DEG)) ++ 
        "\nConvergence : " ++ (Gen.bin.dms.rtodms f.meridian_convergence o.dms (0 : Int) (0 : Int)) ++ " [ " ++ (fmt "%.8f" (f.meridian_convergence * Gen.bin.dms.RAD_TO_DEG)) ++ 
        " ]\nMax-min (Tissot axis a-b) scale error: " ++ (fmt "%.5f" f.tissot_semimajor) ++ " " ++ (fmt "%.5f" f.tissot_semiminor) ++ "\n\n") := by
  unfold block
  cases h : job.operation.factors (α := α) lam phi with
  | error e => simp [Except.toOption]
  | ok f =>
    refine ⟨by simp [Except.toOption], ?_⟩
    rintro f' k
    cases k
    cases job.axes.northing_first <;> rfl

end monitor

end ProjModel
