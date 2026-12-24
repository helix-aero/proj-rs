-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.network_chunks.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network.Callbacks (α : Type) where
  imp : (Gen.network.NetworkCallbacks α)
  chunks : Gen.network_chunks.ChunkCache
deriving Inhabited

def Gen.network.Callbacks.imp' {α : Type} [Num α] (self : (Gen.network.Callbacks α)) : (Gen.network.NetworkCallbacks α) :=
  self.imp

def Gen.network.Callbacks.new {α : Type} [Num α] (imp : (Gen.network.NetworkCallbacks α)) : (Gen.network.Callbacks α) :=
  ({ imp := imp, chunks := (default : Gen.network_chunks.ChunkCache) } : (Gen.network.Callbacks α))

def Gen.network.builtin_callbacks {α : Type} [Num α] : (Gen.network.Callbacks α) :=
  (Gen.network.Callbacks.new (α := α)) (Gen.network.NoNetwork.toNetworkCallbacks (α := α) Gen.network.NoNetwork.mk)

def Gen.network.look_up_before_open {α : Type} [Num α] (name : String) (look_up : (String → Unit)) : Unit := Id.run do
  if (((Gen.network.is_http (α := α)) name) = true) ∨ (((Gen.network.is_explicit_path (α := α)) name) = true) then
    return ()
  let renamed := if (Rs.contains name (Rs.pStr ".tif")) = true then none else ((Gen.network.proj_grid_filename (α := α)) name)
  let renamed'1 := renamed.getD name
  return ()

def Gen.network.Callbacks.fmt {α : Type} [Num α] (self : (Gen.network.Callbacks α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "Callbacks"
  .ok ()
  return f

end ProjModel
