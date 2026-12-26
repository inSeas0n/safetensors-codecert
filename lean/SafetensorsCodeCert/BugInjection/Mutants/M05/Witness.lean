import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Mutant M05 Witness: Drop `e < s` Inverted-Offset Check (`safetensors/src/tensor.rs:664`)

Mirrors `patches/M05.diff`: dropping `|| e < s` from `if s != start || e < s` permits an
inverted span `[8, 4)` (`start = 8 > stop = 4`) to pass the offset gate and reach `e - s`,
triggering an arithmetic-underflow panic (or wrapping subtraction in release builds).
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M05

open ConstellationCore.CertComb
open SafetensorsCodeCert.Spec

/-- Clean offset-ordering gate matching `if s != start || e < s` in `Metadata::validate`. -/
def checkSpanOffsetsOrderAux (cur : Nat) : List TensorDesc → Bool
  | [] => true
  | t :: rest =>
    if decide (t.span.start = cur) && decide (t.span.start ≤ t.span.stop) then
      checkSpanOffsetsOrderAux t.span.stop rest
    else
      false

def checkSpanOffsetsOrder (tensors : List TensorDesc) : Bool :=
  checkSpanOffsetsOrderAux 0 tensors

/-- Reverted offset gate dropping `|| e < s` (`patches/M05.diff`). -/
def buggySpanOffsetsOrderAux (cur : Nat) : List TensorDesc → Bool
  | [] => true
  | t :: rest =>
    if decide (t.span.start = cur) then
      buggySpanOffsetsOrderAux t.span.stop rest
    else
      false

def buggySpanOffsetsOrder (tensors : List TensorDesc) : Bool :=
  buggySpanOffsetsOrderAux 0 tensors

/-- Safety property: every tensor accepted by the offset gate is monotone (`start <= stop`). -/
def allSpansMonotone (tensors : List TensorDesc) : Bool :=
  checkAll (fun t => decide (t.span.start ≤ t.span.stop)) tensors

def m05CleanSafe (tensors : List TensorDesc) : Bool :=
  !(checkSpanOffsetsOrder tensors) || allSpansMonotone tensors

def m05BuggySafe (tensors : List TensorDesc) : Bool :=
  !(buggySpanOffsetsOrder tensors) || allSpansMonotone tensors

/-- Concrete inverted-offset witness: `t1 = [0, 8)` followed by `t2 = [8, 4)` (`start = 8 > stop = 4`),
passing `s == start` (`8 == 8`) while underflowing `e - s` (`4 - 8`). -/
def witnessM05 : List TensorDesc :=
  [ { nameId := 1, dtype := .U8, shape := [8], span := { start := 0, stop := 8 } },
    { nameId := 2, dtype := .U8, shape := [4], span := { start := 8, stop := 4 } } ]

theorem witnessM05_clean_rejects : checkSpanOffsetsOrder witnessM05 = false := by decide
theorem witnessM05_buggy_accepts : buggySpanOffsetsOrder witnessM05 = true := by decide
theorem witnessM05_clean_safe : m05CleanSafe witnessM05 = true := by decide
theorem witnessM05_buggy_unsafe : m05BuggySafe witnessM05 = false := by decide

end SafetensorsCodeCert.BugInjection.Mutants.M05
