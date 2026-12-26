import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Proofs.Compositional
import SafetensorsCodeCert.BugInjection.Mutants.M04.Witness

/-!
# Mutant M04 Non-Vacuity Separation (`WITNESS_M04_TRAILING_PAYLOAD_BYPASS`)

Proves universal zero-trailing-bytes safety `∀ hdr, m04CleanSafe hdr = true` and strict
separation `m04CleanSafe ≠ m04BuggySafe` via `ConstellationCore.BugCert`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M04

open ConstellationCore
open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.Compositional

private theorem listSum_eq_ofNat_natSpanSum (tensors : List TensorDesc) :
    FinSum.listSum ((tensors.map (fun t => t.span)).map (fun s => Int.ofNat (s.stop - s.start))) =
      Int.ofNat (natSpanSum tensors) := by
  induction tensors with
  | nil => exact FinSum.listSum_nil
  | cons hd tl ih =>
    have hCons : FinSum.listSum
        (((hd :: tl).map (fun t => t.span)).map (fun s => Int.ofNat (s.stop - s.start))) =
        Int.ofNat (hd.span.stop - hd.span.start) +
        FinSum.listSum ((tl.map (fun t => t.span)).map (fun s => Int.ofNat (s.stop - s.start))) :=
      FinSum.listSum_cons _ _
    rw [hCons, ih]
    rfl

/-- Universal clean safety: unmodified `validateCheckpoint` forbids trailing smuggled bytes. -/
theorem clean_always_safe (hdr : CheckpointHeader) : m04CleanSafe hdr = true := by
  unfold m04CleanSafe
  cases hv : validateCheckpoint hdr with
  | false => rfl
  | true =>
    have hc := (safetensors_header_valid_crown hdr hv).1
    have hle : HEADER_LEN_PREFIX + hdr.headerLen ≤ hdr.bufLen := hc.1.2.2.1.2.2
    have hcov : FinSum.listSum
        ((hdr.tensors.map (fun t => t.span)).map (fun s => Int.ofNat (s.stop - s.start))) =
        Int.ofNat (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)) := hc.2.2.2.1
    rw [listSum_eq_ofNat_natSpanSum hdr.tensors] at hcov
    have hnat : natSpanSum hdr.tensors = hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen) :=
      Int.ofNat.inj hcov
    have heq : natSpanSum hdr.tensors + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen := by
      rw [hnat, Nat.add_assoc, Nat.sub_add_cancel hle]
    rw [decide_eq_true heq]
    rfl

/-- Non-vacuity separation: clean and M04-reverted safety evaluators strictly differ. -/
theorem nonvacuous_separation : m04CleanSafe ≠ m04BuggySafe :=
  clean_ne_buggy_of_bool_witness m04CleanSafe m04BuggySafe witnessM04
    witnessM04_clean_safe witnessM04_buggy_unsafe

/-- Validator separation: `validateCheckpoint ≠ buggyValidateCheckpoint`. -/
theorem validator_separation : validateCheckpoint ≠ buggyValidateCheckpoint :=
  nonvacuous_separates validateCheckpoint buggyValidateCheckpoint witnessM04 (by
    intro heq
    rw [witnessM04_clean_rejects, witnessM04_buggy_accepts] at heq
    exact Bool.noConfusion heq)

end SafetensorsCodeCert.BugInjection.Mutants.M04
