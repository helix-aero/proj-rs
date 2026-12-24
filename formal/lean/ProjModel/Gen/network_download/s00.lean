-- Written by formal/extract from src/network_download.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.network_download.FULL_FILE_CHUNK_SIZE {α : Type} [Num α] : Int :=
  (1024 : Int) * (1024 : Int)

def Gen.network_download.TEMPORARY_COUNT {α : Type} [Num α] : Int :=
  (0 : Int)

def Gen.network_download.chunk_size {α : Type} [Num α] : Int :=
  ((((Gen.outside.var (α := α)) "PROJ_FULL_FILE_CHUNK_SIZE").toOption.bind (fun (value : String) => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim value)).toOption)).filter (fun (size : Int) => decide (size > (0 : Int)))).getD (Gen.network_download.FULL_FILE_CHUNK_SIZE (α := α) : Int)

def Gen.network_download.fraction {α : Type} [Num α] (written : Int) (total : Int) : α :=
  (Num.ofInt written : α) / (Num.ofInt total : α)

def Gen.network_download.usize_of {α : Type} [Num α] (value : Int) : Int :=
  (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

end ProjModel
