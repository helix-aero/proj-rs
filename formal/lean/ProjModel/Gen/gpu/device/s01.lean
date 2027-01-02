-- Written by formal/extract from src/gpu/device.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.gpu.program
import ProjModel.Gen.gpu.shader.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.gpu.device.Slot where
  room : Gen.gpu.device.Room
  params : (Array Int)
  instructions : (Array Int)
  input : (Array Int)
  output : (Array Int)
  count : (Array Int)
  read : (Option (Array Int))
  status_read : (Array Int)
  pipeline : Gen.outside.Pipeline
  remap : (Option (Option String))
  scratch : (Array Int)
  loaded : Gen.gpu.device.Loaded
deriving Inhabited, Repr, DecidableEq

structure Gen.gpu.device.GpuContext where
  link : Gen.gpu.device.Link
  pipeline : Gen.outside.Pipeline
  options : Gen.gpu.device.GpuOptions
  chunk_points : Int
  adapter : String
  backend : String
  pool : (Array Gen.gpu.device.Slot)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gpu.device.GpuContext.adapter_name {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : String :=
  self.adapter

@[nospecialize] def Gen.gpu.device.GpuContext.backend' {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : String :=
  self.backend

@[nospecialize] def Gen.gpu.device.GpuContext.chunk_points' {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : Int :=
  self.chunk_points

@[nospecialize] def Gen.gpu.device.GpuContext.precision {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : Gen.gpu.device.Precision :=
  self.link.precision

@[nospecialize] def Gen.gpu.device.GpuContext.transfer {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : Gen.gpu.device.Transfer :=
  self.link.transfer

@[nospecialize] def Gen.gpu.device.Link.failed {α : Type} [Num α] (self : Gen.gpu.device.Link) (before : Int) (step : String) (at' : Int) : (Except String Unit) :=
  (let (count, last) := (Gen.outside.gpu_reports (α := α)) step at'; if count > before then (.error last) else (.ok ()))

@[nospecialize] def Gen.gpu.device.Link.failures {α : Type} [Num α] (self : Gen.gpu.device.Link) (step : String) (at' : Int) : Int :=
  ((Gen.outside.gpu_reports (α := α)) step at').1

structure Gen.gpu.device.Flight where
  slot : Gen.gpu.device.Slot
  submission : Int
  data : (Option String)
  flag : (Option String)
  size : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gpu.device.Link.wait {α : Type} [Num α] (self : Gen.gpu.device.Link) (submission : (Option Int)) : (Except String Unit) := do
  let some submission'1 := submission
    | return ()
  match (Gen.outside.gpu_waited (α := α)) submission'1 with
  | some error =>
    throw error
  | none =>
    return ()

@[nospecialize] def Gen.gpu.device.Flight.receive {α : Type} [Num α] (self : Gen.gpu.device.Flight) (link : Gen.gpu.device.Link) (before : Int) : (Except String (Gen.gpu.device.Slot × (Option (Array Int)))) := do
  let t'1 ← Gen.gpu.device.Link.wait (α := α) link (some self.submission)
  let t'2 ← Gen.gpu.device.Link.failed (α := α) link before "a block" self.submission
  let t'3 ← (Gen.gpu.device.mapped (α := α)) self.data
  let t'4 ← (Gen.gpu.device.mapped (α := α)) self.flag
  let slot := self.slot
  match (Gen.outside.gpu_viewed (α := α)) slot.status_read with
  | some error =>
    throw error
  | _ =>
    pure ()
  let flagged := decide ((Rs.slice slot.status_read (0 : Int) (4 : Int)) ≠ #[(0 : Int), (0 : Int), (0 : Int), (0 : Int)])
  if flagged = true then
    return (slot, none)
  let source := match slot.read with | some read => read | none => slot.output
  let view := Rs.slice source (0 : Int) self.size
  match (Gen.outside.gpu_viewed (α := α)) view with
  | some error =>
    throw error
  | _ =>
    pure ()
  return (slot, some view)

@[nospecialize] def Gen.gpu.device.Slot.load {α : Type} [Num α] (self : Gen.gpu.device.Slot) (link : Gen.gpu.device.Link) (program : (Gen.gpu.program.Encoded α)) : Gen.gpu.device.Slot := Id.run do
  let mut self := self
  let mut constants : (Array Int) := #[]
  for value in program.constants do
    match link.precision with
    | Gen.gpu.device.Precision.Float64 =>
      constants := constants ++ ((Gen.outside.number_bytes (α := α)) value)
    | Gen.gpu.device.Precision.DoubleFloat =>
      let (hi, lo) := (Gen.gpu.shader.split (α := α)) value
      constants := constants ++ ((Gen.outside.single_bytes (α := α)) hi)
      constants := constants ++ ((Gen.outside.single_bytes (α := α)) lo)
  if self.loaded.constants ≠ constants then
    self := ({ self with params := (Gen.outside.uploaded (α := α)) self.params constants } : Gen.gpu.device.Slot)
    self := ({ self with loaded := ({ self.loaded with constants := constants } : Gen.gpu.device.Loaded) } : Gen.gpu.device.Slot)
  if self.loaded.instructions ≠ program.instructions then
    let mut words : (Array Int) := #[]
    for instruction in program.instructions do
      words := words ++ ((Gen.outside.word_bytes (α := α)) instruction)
    self := ({ self with instructions := (Gen.outside.uploaded (α := α)) self.instructions words } : Gen.gpu.device.Slot)
    self := ({ self with loaded := ({ self.loaded with instructions := program.instructions } : Gen.gpu.device.Loaded) } : Gen.gpu.device.Slot)
  return self

@[nospecialize] def Gen.gpu.device.Slot.new {α : Type} [Num α] (link : Gen.gpu.device.Link) (pipeline : Gen.outside.Pipeline) (room : Gen.gpu.device.Room) (at' : Int) : (Except String Gen.gpu.device.Slot) := do
  let before := Gen.gpu.device.Link.failures (α := α) link "before a slot" at'
  let bytes := room.points * (Gen.gpu.device.POINT (α := α) : Int)
  let direct := decide (link.transfer = Gen.gpu.device.Transfer.Mapped)
  let params := (Gen.gpu.device.buffer (α := α)) room.params
  let instructions := (Gen.gpu.device.buffer (α := α)) room.program
  let input := (Gen.gpu.device.buffer (α := α)) bytes
  let output := (Gen.gpu.device.buffer (α := α)) bytes
  let count := (Gen.gpu.device.buffer (α := α)) (16 : Int)
  let read := if direct = true then none else (some ((Gen.gpu.device.buffer (α := α)) bytes))
  let status_read := (Gen.gpu.device.buffer (α := α)) (16 : Int)
  let t'1 ← Gen.gpu.device.Link.failed (α := α) link before "a slot" at'
  return ({ room := room, params := params, instructions := instructions, input := input, output := output, count := count, read := read, status_read := status_read, pipeline := pipeline, remap := none, scratch := #[], loaded := ({ constants := #[], instructions := #[], header := #[(0 : Int), (0 : Int), (0 : Int), (0 : Int)] } : Gen.gpu.device.Loaded) } : Gen.gpu.device.Slot)

@[nospecialize] def Gen.gpu.device.map {α : Type} [Num α] (buffer : (Array Int)) (mode : String) (bytes : Int) : (Option String) :=
  (Gen.outside.gpu_mapped (α := α)) (Rs.slice buffer (0 : Int) bytes) mode

@[nospecialize] def Gen.gpu.device.Slot.dispatch {α : Type} [Num α] (self : Gen.gpu.device.Slot) (link : Gen.gpu.device.Link) (instructions : Int) (count : Int) (repeats : Int) : (Except String (Int × Gen.gpu.device.Slot)) := do
  let mut self := self
  let t'1 ← Except.mapError (fun (_ : Unit) => "out of range integral type conversion attempted") (if 0 ≤ count ∧ count ≤ (2 ^ 32 - 1) then Except.ok count else Except.error ())
  let points := t'1
  let header := #[points, ((2 ^ 32 - 1) : Int), instructions, (0 : Int)]
  if self.loaded.header ≠ header then
    self := ({ self with count := (Gen.outside.uploaded (α := α)) self.count ((Gen.outside.word_bytes (α := α)) header) } : Gen.gpu.device.Slot)
    self := ({ self with loaded := ({ self.loaded with header := header } : Gen.gpu.device.Loaded) } : Gen.gpu.device.Slot)
  let t'2 ← Except.mapError (fun (_ : Unit) => "out of range integral type conversion attempted") (if 0 ≤ (Int.tdiv (count + (Gen.gpu.device.GROUP (α := α) : Int) - 1) (Gen.gpu.device.GROUP (α := α) : Int)) ∧ (Int.tdiv (count + (Gen.gpu.device.GROUP (α := α) : Int) - 1) (Gen.gpu.device.GROUP (α := α) : Int)) ≤ (2 ^ 32 - 1) then Except.ok (Int.tdiv (count + (Gen.gpu.device.GROUP (α := α) : Int) - 1) (Gen.gpu.device.GROUP (α := α) : Int)) else Except.error ())
  let t'3 ← Rs.okOr ((Gen.outside.gpu_submitted (α := α)) self.input self.count) "the device refused the dispatch"
  let submission := t'3
  let (output, status) := (Gen.outside.gpu_computed (α := α)) self.pipeline.shader self.pipeline.entry self.params self.instructions self.input self.count repeats
  self := ({ self with output := (Gen.outside.sized (α := α)) output (Int.ofNat self.output.size) } : Gen.gpu.device.Slot)
  self := ({ self with status_read := (Gen.outside.sized (α := α)) status (16 : Int) } : Gen.gpu.device.Slot)
  if self.read.isSome = true then
    self := ({ self with read := some self.output } : Gen.gpu.device.Slot)
  if link.transfer = Gen.gpu.device.Transfer.Mapped then
    let whole := self.room.points * (Gen.gpu.device.POINT (α := α) : Int)
    self := ({ self with remap := some ((Gen.gpu.device.map (α := α)) self.input "write" whole) } : Gen.gpu.device.Slot)
  return (submission, self)

@[nospecialize] def Gen.gpu.device.encode {α : Type} [Num α] (precision : Gen.gpu.device.Precision) (p'1 : (Array α)) : (Array Int) := Id.run do
  let a := Rs.idx p'1 0
  let b := Rs.idx p'1 1
  match precision with
  | Gen.gpu.device.Precision.Float64 =>
    let mut bytes := (Gen.outside.number_bytes (α := α)) a
    bytes := bytes ++ ((Gen.outside.number_bytes (α := α)) b)
    return bytes
  | Gen.gpu.device.Precision.DoubleFloat =>
    let (a'3, b'4) := ((Gen.gpu.shader.split (α := α)) a, (Gen.gpu.shader.split (α := α)) b)
    let mut bytes : (Array Int) := #[]
    for part in #[a'3.1, a'3.2, b'4.1, b'4.2] do
      bytes := bytes ++ ((Gen.outside.single_bytes (α := α)) part)
    return bytes

@[nospecialize] def Gen.gpu.device.fill {α : Type} [Num α] (link : Gen.gpu.device.Link) (bytes : (Array Int)) (source : (Int → (Array α))) (count : Int) : (Array Int) := Id.run do
  let mut bytes := bytes
  let mut out : (Array Int) := #[]
  for i in Rs.rangeI (0 : Int) count do
    out := out ++ ((Gen.gpu.device.encode (α := α)) link.precision (source i))
  bytes := out
  return bytes

@[nospecialize] def Gen.gpu.device.Slot.write {α : Type} [Num α] (self : Gen.gpu.device.Slot) (link : Gen.gpu.device.Link) (source : (Int → (Array α))) (count : Int) : (Except String Gen.gpu.device.Slot) := do
  let mut self := self
  let size := count * (Gen.gpu.device.POINT (α := α) : Int)
  let t'2 := Gen.gpu.device.fill (α := α) link self.scratch source count
  self := ({ self with scratch := t'2 } : Gen.gpu.device.Slot)
  if link.transfer = Gen.gpu.device.Transfer.Mapped then
    let t'3 := self.remap
    self := ({ self with remap := none } : Gen.gpu.device.Slot)
    match t'3 with
    | some answer =>
      match (Gen.outside.gpu_polled (α := α)) self.input with
      | some error =>
        throw error
      | _ =>
        pure ()
      let t'5 ← (Gen.gpu.device.mapped (α := α)) answer
    | _ =>
      pure ()
    match (Gen.outside.gpu_viewed (α := α)) self.input with
    | some error =>
      throw error
    | _ =>
      pure ()
  else
    if size = (0 : Int) then
      throw "an empty block"
    if ¬ (((Gen.outside.gpu_uploads (α := α)) size) = true) then
      throw "the device refused the upload"
  self := ({ self with input := (Gen.outside.uploaded (α := α)) self.input self.scratch } : Gen.gpu.device.Slot)
  return self

@[nospecialize] def Gen.gpu.device.Slot.send {α : Type} [Num α] (self : Gen.gpu.device.Slot) (link : Gen.gpu.device.Link) (instructions : Int) (source : (Int → (Array α))) (count : Int) : (Except String Gen.gpu.device.Flight) := do
  let mut self := self
  let t'2 ← Gen.gpu.device.Slot.write (α := α) self link source count
  self := t'2
  let (t'3, t'4) ← Gen.gpu.device.Slot.dispatch (α := α) self link instructions count (1 : Int)
  self := t'4
  let submission := t'3
  let size := count * (Gen.gpu.device.POINT (α := α) : Int)
  let data := match self.read with | some read => (Gen.gpu.device.map (α := α)) read "read" size | none => (Gen.gpu.device.map (α := α)) self.output "read" size
  let flag := (Gen.gpu.device.map (α := α)) self.status_read "read" (16 : Int)
  return ({ slot := self, submission := submission, data := data, flag := flag, size := size } : Gen.gpu.device.Flight)

@[nospecialize] def Gen.gpu.device.double_float_exact {α : Type} [Num α] (link : Gen.gpu.device.Link) (canary : Gen.outside.Pipeline) (at' : Int) : (Except String Bool) := do
  let program := ({ instructions := #[#[((2 ^ 32 - 1) : Int), (0 : Int), (0 : Int), (0 : Int)]], constants := #[(0.0 : α)] } : (Gen.gpu.program.Encoded α))
  let before := Gen.gpu.device.Link.failures (α := α) link "before the self-check" at'
  let t'1 ← (Gen.gpu.device.Slot.new (α := α)) link canary ((Gen.gpu.device.Room.of (α := α)) program (2 : Int)) at'
  let mut slot := t'1
  let t'3 := Gen.gpu.device.Slot.load (α := α) slot link program
  slot := t'3
  let tiny := Num.powi (2.0 : α) (-30 : Int)
  let step := (1.0 : α) + (Num.powi (2.0 : α) (-12 : Int))
  let t'4 ← Gen.gpu.device.Slot.send (α := α) slot link (1 : Int) (fun (_ : Int) => #[(1.0 : α) + tiny, step]) (1 : Int)
  let flight := t'4
  let t'5 ← Gen.gpu.device.Flight.receive (α := α) flight link before
  let (_, got) := t'5
  let want := #[(1.0 : α) + tiny, ((1.0 : α) + (Num.powi (2.0 : α) (-11 : Int))) + (Num.powi (2.0 : α) (-24 : Int))]
  let some bytes := got
    | return false
  if (Int.ofNat bytes.size) < (Gen.gpu.device.POINT (α := α) : Int) then
    return false
  let point := (Gen.gpu.device.decode (α := α)) link.precision (Rs.slice bytes (0 : Int) (Gen.gpu.device.POINT (α := α) : Int))
  return (decide (Num.eq (Rs.idx point (0 : Int)) (Rs.idx want (0 : Int)))) && (decide (Num.eq (Rs.idx point (1 : Int)) (Rs.idx want (1 : Int))))

@[nospecialize] def Gen.gpu.device.GpuContext.options' {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : Gen.gpu.device.GpuOptions :=
  self.options

@[nospecialize] def Gen.gpu.device.GpuContext.pool' {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : (Array Gen.gpu.device.Slot) :=
  self.pool

structure Gen.gpu.device.Session where
  context : Gen.gpu.device.GpuContext
  before : Int
  instructions : Int
  capacity : Int
  free : (Array Gen.gpu.device.Slot)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gpu.device.GpuContext.session {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) (program : (Gen.gpu.program.Encoded α)) (capacity : Int) (slots : Int) : (Except String Gen.gpu.device.Session) := do
  let capacity'1 := Rs.imax (1 : Int) (Rs.imin capacity self.chunk_points)
  let need := (Gen.gpu.device.Room.of (α := α)) program capacity'1
  let before := Gen.gpu.device.Link.failures (α := α) self.link "before a session" (0 : Int)
  let mut kept := Gen.gpu.device.GpuContext.pool' (α := α) self
  let mut taken : (Array Gen.gpu.device.Slot) := #[]
  for _ in [0:Rs.loopFuel] do
    if ¬ ((Int.ofNat taken.size) < slots) then break
    let mut t'2 : Gen.gpu.device.Slot := default
    match (kept.findIdx? (fun (slot : Gen.gpu.device.Slot) => Gen.gpu.device.Room.holds (α := α) slot.room need)).map Int.ofNat with
    | some at' =>
      let t'3 := at'
      let t'4 := Rs.idx kept t'3
      kept := (Rs.setIdx kept t'3 (Rs.idx kept (Int.ofNat kept.size - 1))).pop
      t'2 := t'4
    | none =>
      let t'5 ← (Gen.gpu.device.Slot.new (α := α)) self.link self.pipeline need (Int.ofNat taken.size)
      t'2 := t'5
    let mut slot := t'2
    let t'7 := Gen.gpu.device.Slot.load (α := α) slot self.link program
    slot := t'7
    taken := taken.push slot
  let mut context := self
  context := ({ context with pool := #[] } : Gen.gpu.device.GpuContext)
  let t'8 ← Except.mapError (fun (_ : Unit) => "out of range integral type conversion attempted") (if 0 ≤ (Int.ofNat program.instructions.size) ∧ (Int.ofNat program.instructions.size) ≤ (2 ^ 32 - 1) then Except.ok (Int.ofNat program.instructions.size) else Except.error ())
  return ({ context := context, before := before, instructions := t'8, capacity := capacity'1, free := taken } : Gen.gpu.device.Session)

@[nospecialize] def Gen.gpu.device.GpuContext.threads {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : Int :=
  self.link.threads

@[nospecialize] def Gen.gpu.device.Session.capacity' {α : Type} [Num α] (self : Gen.gpu.device.Session) : Int :=
  self.capacity

@[nospecialize] def Gen.gpu.device.Session.has_room {α : Type} [Num α] (self : Gen.gpu.device.Session) : Bool :=
  !self.free.isEmpty

@[nospecialize] def Gen.gpu.device.Session.precision {α : Type} [Num α] (self : Gen.gpu.device.Session) : Gen.gpu.device.Precision :=
  self.context.link.precision

@[nospecialize] def Gen.gpu.device.Session.receive {α : Type} [Num α] (self : Gen.gpu.device.Session) (flight : Gen.gpu.device.Flight) : (Except String ((Gen.gpu.device.Block × (Array Int)) × Gen.gpu.device.Session)) := do
  let mut self := self
  let t'1 ← Gen.gpu.device.Flight.receive (α := α) flight self.context.link self.before
  let (slot, done) := t'1
  self := ({ self with free := self.free.push slot } : Gen.gpu.device.Session)
  return (match done with | some bytes => (Gen.gpu.device.Block.Done, bytes) | none => (Gen.gpu.device.Block.Flagged, #[]), self)

@[nospecialize] def Gen.gpu.device.Session.send {α : Type} [Num α] (self : Gen.gpu.device.Session) (source : (Int → (Array α))) (count : Int) : (Except String (Gen.gpu.device.Flight × Gen.gpu.device.Session)) := do
  let mut self := self
  if count > self.capacity then
    throw "block larger than the session"
  let t'1 := self.free.back?
  self := ({ self with free := self.free.pop } : Gen.gpu.device.Session)
  let some slot := t'1
    | throw "no free slot"
  let t'3 ← Gen.gpu.device.Slot.send (α := α) slot self.context.link self.instructions source count
  return (t'3, self)

@[nospecialize] def Gen.gpu.device.Session.time_dispatches {α : Type} [Num α] (self : Gen.gpu.device.Session) (points : (Array (Array α))) (repeats : Int) : (Except String (α × Gen.gpu.device.Session)) := do
  let mut self := self
  if (Int.ofNat points.size) > self.capacity then
    throw "block larger than the session"
  let link := self.context.link
  let t'1 := self.free.back?
  self := ({ self with free := self.free.pop } : Gen.gpu.device.Session)
  let some slot := t'1
    | throw "no free slot"
  let mut slot'3 := slot
  let t'5 ← Gen.gpu.device.Slot.write (α := α) slot'3 link (fun (i : Int) => Rs.idx points i) (Int.ofNat points.size)
  slot'3 := t'5
  let (t'6, t'7) ← Gen.gpu.device.Slot.dispatch (α := α) slot'3 link self.instructions (Int.ofNat points.size) repeats
  slot'3 := t'7
  let submission := t'6
  let t'8 ← Gen.gpu.device.Link.wait (α := α) link (some submission)
  let seconds := (Num.ofInt ((Gen.outside.elapsed (α := α)) (1 : Int)) : α) / (1000.0 : α)
  let t'9 ← Gen.gpu.device.Link.failed (α := α) link self.before "a block" submission
  self := ({ self with free := self.free.push slot'3 } : Gen.gpu.device.Session)
  return (seconds, self)

@[nospecialize] def Gen.gpu.device.GpuContext.fmt {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("GpuContext { adapter: " ++ (Rs.quoted self.adapter) ++ ", backend: " ++ (Rs.quoted self.backend) ++ ", precision: " ++ (match self.link.precision with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ ", transfer: " ++ (match self.link.transfer with | Gen.gpu.device.Transfer.Mapped => "Mapped" | Gen.gpu.device.Transfer.Staged => "Staged") ++ ", chunk_points: " ++ (toString self.chunk_points) ++ ", .. }")
  .ok ()
  return f

@[nospecialize] def Gen.gpu.device.Slot.bytes {α : Type} [Num α] (self : Gen.gpu.device.Slot) : Int :=
  (let copies := if self.read.isSome = true then (3 : Int) else (2 : Int); ((((self.room.points * (Gen.gpu.device.POINT (α := α) : Int)) * copies) + self.room.params) + self.room.program) + (Int.ofNat self.scratch.size))

@[nospecialize] def Gen.gpu.device.GpuContext.held_bytes {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : Int :=
  Rs.sumI ((Gen.gpu.device.GpuContext.pool' (α := α) self).map (Gen.gpu.device.Slot.bytes (α := α)))

@[nospecialize] def Gen.gpu.device.GpuContext.release_buffers {α : Type} [Num α] (self : Gen.gpu.device.GpuContext) : Gen.gpu.device.GpuContext := Id.run do
  let mut self := self
  self := ({ self with pool := #[] } : Gen.gpu.device.GpuContext)
  return self

@[nospecialize] def Gen.gpu.device.Session.drop {α : Type} [Num α] (self : Gen.gpu.device.Session) : ((Array Gen.gpu.device.Slot) × Gen.gpu.device.Session) := Id.run do
  let mut self := self
  let mut pool := Gen.gpu.device.GpuContext.pool' (α := α) self.context
  pool := pool ++ self.free
  pool := Rs.sortBy (fun (a : Gen.gpu.device.Slot) (b : Gen.gpu.device.Slot) => Rs.cmpI b.room.points a.room.points) pool
  pool := Rs.slice pool 0 (Gen.gpu.device.IN_FLIGHT (α := α) : Int)
  return (pool, self)

end ProjModel
