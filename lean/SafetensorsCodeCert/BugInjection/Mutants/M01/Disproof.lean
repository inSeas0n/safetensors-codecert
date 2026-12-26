import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.BugInjection.Mutants.M01.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M01.NonVacuity

/-!
# Mutant M01 Formal Disproof (`WITNESS_M01_HEADER_DOS_BYPASS`)

Constructively refutes universal header-cap safety of the M01-reverted validator via
`ConstellationCore.BugCert.disproof_forall_bool`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M01

open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec

/-- Primary M01 disproof: dropping `MAX_HEADER_SIZE` breaks universal DoS-cap safety. -/
theorem buggy_not_safe : ¬ (∀ hdr : CheckpointHeader, m01BuggySafe hdr = true) :=
  disproof_forall_bool m01BuggySafe witnessM01 witnessM01_buggy_unsafe

/-- Direct Prop-level disproof against `HeaderFramingSafe`. -/
theorem buggy_violates_header_cap :
    ¬ (∀ hdr : CheckpointHeader,
        buggyValidateCheckpoint hdr = true → hdr.headerLen ≤ MAX_HEADER_SIZE) := by
  intro hall
  have hle : witnessM01.headerLen ≤ MAX_HEADER_SIZE := hall witnessM01 witnessM01_buggy_accepts
  have hgt : MAX_HEADER_SIZE < witnessM01.headerLen := by decide
  exact Nat.not_le.mpr hgt hle

end SafetensorsCodeCert.BugInjection.Mutants.M01
