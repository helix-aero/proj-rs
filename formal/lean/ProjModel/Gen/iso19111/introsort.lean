-- Written by formal/extract from src/iso19111/introsort.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.introsort.Sorter where
  order : (Array Int)
  less : (Int → Int → Bool)
deriving Inhabited

@[nospecialize] def Gen.iso19111.introsort.Sorter.lt {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (left : Int) (right : Int) : Bool :=
  self.less (Rs.idx self.order left) (Rs.idx self.order right)

@[nospecialize] def Gen.iso19111.introsort.Sorter.unguarded_linear_insert {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (index : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  let mut index := index
  for _ in [0:Rs.loopFuel] do
    if ¬ ((Gen.iso19111.introsort.Sorter.lt (α := α) self index (index - (1 : Int))) = true) then break
    self := ({ self with order := Rs.setIdx (Rs.setIdx self.order index (Rs.idx self.order (index - (1 : Int)))) (index - (1 : Int)) (Rs.idx self.order index) } : Gen.iso19111.introsort.Sorter)
    index := index - (1 : Int)
  return self

@[nospecialize] def Gen.iso19111.introsort.Sorter.insertion_sort {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  for index in Rs.rangeI (first + (1 : Int)) last do
    if (Gen.iso19111.introsort.Sorter.lt (α := α) self index first) = true then
      let moved := Rs.idx self.order index
      let mut at' := index
      for _ in [0:Rs.loopFuel] do
        if ¬ (at' > first) then break
        self := ({ self with order := Rs.setIdx self.order at' (Rs.idx self.order (at' - (1 : Int))) } : Gen.iso19111.introsort.Sorter)
        at' := at' - (1 : Int)
      self := ({ self with order := Rs.setIdx self.order first moved } : Gen.iso19111.introsort.Sorter)
    else
      let t'2 := Gen.iso19111.introsort.Sorter.unguarded_linear_insert (α := α) self index
      self := t'2
  return self

@[nospecialize] def Gen.iso19111.introsort.THRESHOLD {α : Type} [Num α] : Int :=
  (16 : Int)

@[nospecialize] def Gen.iso19111.introsort.Sorter.final_insertion_sort {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (last : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  if last > (Gen.iso19111.introsort.THRESHOLD (α := α) : Int) then
    let t'2 := Gen.iso19111.introsort.Sorter.insertion_sort (α := α) self (0 : Int) (Gen.iso19111.introsort.THRESHOLD (α := α) : Int)
    self := t'2
    for index in Rs.rangeI (Gen.iso19111.introsort.THRESHOLD (α := α) : Int) last do
      let t'4 := Gen.iso19111.introsort.Sorter.unguarded_linear_insert (α := α) self index
      self := t'4
  else
    let t'6 := Gen.iso19111.introsort.Sorter.insertion_sort (α := α) self (0 : Int) last
    self := t'6
  return self

@[nospecialize] def Gen.iso19111.introsort.Sorter.adjust_heap {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (first : Int) (hole : Int) (len : Int) (value : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  let top := hole
  let mut hole'1 := hole
  let mut child := hole'1
  for _ in [0:Rs.loopFuel] do
    if ¬ (child < (Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (len - (1 : Int)))) (2 : Int))) then break
    child := (2 : Int) * (child + (1 : Int))
    if (Gen.iso19111.introsort.Sorter.lt (α := α) self (first + child) ((first + child) - (1 : Int))) = true then
      child := child - (1 : Int)
    self := ({ self with order := Rs.setIdx self.order (first + hole'1) (Rs.idx self.order (first + child)) } : Gen.iso19111.introsort.Sorter)
    hole'1 := child
  if ((decide (Int.emod len (2 : Int) = 0)) = true) ∧ (child = (Int.tdiv (len - (2 : Int)) (2 : Int))) then
    child := (2 : Int) * (child + (1 : Int))
    self := ({ self with order := Rs.setIdx self.order (first + hole'1) (Rs.idx self.order ((first + child) - (1 : Int))) } : Gen.iso19111.introsort.Sorter)
    hole'1 := child - (1 : Int)
  let mut parent := Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (hole'1 - (1 : Int)))) (2 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ ((hole'1 > top) ∧ ((self.less (Rs.idx self.order (first + parent)) value) = true)) then break
    self := ({ self with order := Rs.setIdx self.order (first + hole'1) (Rs.idx self.order (first + parent)) } : Gen.iso19111.introsort.Sorter)
    hole'1 := parent
    parent := Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (hole'1 - (1 : Int)))) (2 : Int)
  self := ({ self with order := Rs.setIdx self.order (first + hole'1) value } : Gen.iso19111.introsort.Sorter)
  return self

@[nospecialize] def Gen.iso19111.introsort.Sorter.make_heap {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  let len := last - first
  if len < (2 : Int) then
    return self
  let mut parent := Int.tdiv (len - (2 : Int)) (2 : Int)
  for _ in [0:Rs.loopFuel] do
    let value := Rs.idx self.order (first + parent)
    let t'2 := Gen.iso19111.introsort.Sorter.adjust_heap (α := α) self first parent len value
    self := t'2
    if parent = (0 : Int) then
      return self
    parent := parent - (1 : Int)
  return self

@[nospecialize] def Gen.iso19111.introsort.Sorter.partial_sort {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.introsort.Sorter.make_heap (α := α) self first last
  self := t'2
  let mut end' := last
  for _ in [0:Rs.loopFuel] do
    if ¬ ((end' - first) > (1 : Int)) then break
    end' := end' - (1 : Int)
    let value := Rs.idx self.order end'
    self := ({ self with order := Rs.setIdx self.order end' (Rs.idx self.order first) } : Gen.iso19111.introsort.Sorter)
    let t'4 := Gen.iso19111.introsort.Sorter.adjust_heap (α := α) self first (0 : Int) (end' - first) value
    self := t'4
  return self

@[nospecialize] def Gen.iso19111.introsort.Sorter.move_median_to_first {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (result : Int) (a : Int) (b : Int) (c : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  if (Gen.iso19111.introsort.Sorter.lt (α := α) self a b) = true then
    if (Gen.iso19111.introsort.Sorter.lt (α := α) self b c) = true then
      self := ({ self with order := Rs.setIdx (Rs.setIdx self.order result (Rs.idx self.order b)) b (Rs.idx self.order result) } : Gen.iso19111.introsort.Sorter)
    else
      if (Gen.iso19111.introsort.Sorter.lt (α := α) self a c) = true then
        self := ({ self with order := Rs.setIdx (Rs.setIdx self.order result (Rs.idx self.order c)) c (Rs.idx self.order result) } : Gen.iso19111.introsort.Sorter)
      else
        self := ({ self with order := Rs.setIdx (Rs.setIdx self.order result (Rs.idx self.order a)) a (Rs.idx self.order result) } : Gen.iso19111.introsort.Sorter)
  else
    if (Gen.iso19111.introsort.Sorter.lt (α := α) self a c) = true then
      self := ({ self with order := Rs.setIdx (Rs.setIdx self.order result (Rs.idx self.order a)) a (Rs.idx self.order result) } : Gen.iso19111.introsort.Sorter)
    else
      if (Gen.iso19111.introsort.Sorter.lt (α := α) self b c) = true then
        self := ({ self with order := Rs.setIdx (Rs.setIdx self.order result (Rs.idx self.order c)) c (Rs.idx self.order result) } : Gen.iso19111.introsort.Sorter)
      else
        self := ({ self with order := Rs.setIdx (Rs.setIdx self.order result (Rs.idx self.order b)) b (Rs.idx self.order result) } : Gen.iso19111.introsort.Sorter)
  return self

@[nospecialize] def Gen.iso19111.introsort.Sorter.unguarded_partition {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) (pivot : Int) : (Int × Gen.iso19111.introsort.Sorter) := Id.run do
  let mut self := self
  let mut first := first
  let mut last := last
  for _ in [0:Rs.loopFuel] do
    for _ in [0:Rs.loopFuel] do
      if ¬ ((Gen.iso19111.introsort.Sorter.lt (α := α) self first pivot) = true) then break
      first := first + (1 : Int)
    last := last - (1 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ ((Gen.iso19111.introsort.Sorter.lt (α := α) self pivot last) = true) then break
      last := last - (1 : Int)
    if first ≥ last then
      return (first, self)
    self := ({ self with order := Rs.setIdx (Rs.setIdx self.order first (Rs.idx self.order last)) last (Rs.idx self.order first) } : Gen.iso19111.introsort.Sorter)
    first := first + (1 : Int)
  return default

@[nospecialize] def Gen.iso19111.introsort.Sorter.unguarded_partition_pivot {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) : (Int × Gen.iso19111.introsort.Sorter) := Id.run do
  let mut self := self
  let mid := first + (Int.tdiv (last - first) (2 : Int))
  let t'2 := Gen.iso19111.introsort.Sorter.move_median_to_first (α := α) self first (first + (1 : Int)) mid (last - (1 : Int))
  self := t'2
  let (t'3, t'4) := Gen.iso19111.introsort.Sorter.unguarded_partition (α := α) self (first + (1 : Int)) last first
  self := t'4
  return (t'3, self)

@[nospecialize] def Gen.iso19111.introsort.Sorter.introsort_loop.once {α : Type} [Num α] (rec' : ∀ (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) (depth : Int), Gen.iso19111.introsort.Sorter) (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) (depth : Int) : Gen.iso19111.introsort.Sorter := Id.run do
  let mut self := self
  let mut last := last
  let mut depth := depth
  for _ in [0:Rs.loopFuel] do
    if ¬ ((last - first) > (Gen.iso19111.introsort.THRESHOLD (α := α) : Int)) then break
    if depth = (0 : Int) then
      let t'2 := Gen.iso19111.introsort.Sorter.partial_sort (α := α) self first last
      self := t'2
      return self
    depth := depth - (1 : Int)
    let (t'3, t'4) := Gen.iso19111.introsort.Sorter.unguarded_partition_pivot (α := α) self first last
    self := t'4
    let cut := t'3
    let t'6 := rec' self cut last depth
    self := t'6
    last := cut
  return self

@[nospecialize] def Gen.iso19111.introsort.Sorter.introsort_loop.deep {α : Type} [Num α] (n : Nat) : ∀ (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) (depth : Int), Gen.iso19111.introsort.Sorter :=
  match n with
  | 0 => fun self first last depth => default
  | n + 1 => fun self first last depth => Gen.iso19111.introsort.Sorter.introsort_loop.once (α := α) (Gen.iso19111.introsort.Sorter.introsort_loop.deep (α := α) n) self first last depth

@[nospecialize] def Gen.iso19111.introsort.Sorter.introsort_loop {α : Type} [Num α] (self : Gen.iso19111.introsort.Sorter) (first : Int) (last : Int) (depth : Int) : Gen.iso19111.introsort.Sorter :=
  Gen.iso19111.introsort.Sorter.introsort_loop.once (α := α) (Gen.iso19111.introsort.Sorter.introsort_loop.deep (α := α) Rs.loopFuel) self first last depth

@[nospecialize] def Gen.iso19111.introsort.sorted_indices {α : Type} [Num α] (len : Int) (less : (Int → Int → Bool)) : (Array Int) := Id.run do
  let mut order := Rs.rangeI (0 : Int) len
  if len > (1 : Int) then
    let mut log := (0 : Int)
    let mut rest := len
    for _ in [0:Rs.loopFuel] do
      if ¬ (rest > (1 : Int)) then break
      rest := Int.tdiv rest (2 : Int)
      log := log + (1 : Int)
    let mut sorter := ({ order := order, less := less } : Gen.iso19111.introsort.Sorter)
    let t'2 := Gen.iso19111.introsort.Sorter.introsort_loop (α := α) sorter (0 : Int) len ((2 : Int) * log)
    sorter := t'2
    let t'4 := Gen.iso19111.introsort.Sorter.final_insertion_sort (α := α) sorter len
    sorter := t'4
    order := sorter.order
  return order

end ProjModel
