import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.BugInjection.Mutants.M01.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M01.NonVacuity
import SafetensorsCodeCert.BugInjection.Mutants.M01.Disproof
import SafetensorsCodeCert.BugInjection.Mutants.M02.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M02.NonVacuity
import SafetensorsCodeCert.BugInjection.Mutants.M02.Disproof
import SafetensorsCodeCert.BugInjection.Mutants.M03.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M03.NonVacuity
import SafetensorsCodeCert.BugInjection.Mutants.M03.Disproof
import SafetensorsCodeCert.BugInjection.Mutants.M04.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M04.NonVacuity
import SafetensorsCodeCert.BugInjection.Mutants.M04.Disproof
import SafetensorsCodeCert.BugInjection.Mutants.M05.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M05.NonVacuity
import SafetensorsCodeCert.BugInjection.Mutants.M05.Disproof

/-!
# Aggregate BugInjection Mutant Disproofs (`M01`–`M05`)

Re-exports all 5 `BugInjection/Mutants/M01..M05/` witnesses, non-vacuity separations,
and formal disproofs, computes live `ConstellationCore.BugCert.ClauseResult` /
`SlotSummary` records against the live clean and mutant evaluators, and proves the
aggregate 5/5 disproof theorem `all_five_mutants_disproved`.
-/

namespace SafetensorsCodeCert.BugInjection

open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec

/-- Convert a live boolean witness check into a `ConstellationCore.BugCert.ClauseResult`. -/
def liveClause (ok : Bool) (failCode : Nat) : ClauseResult :=
  if ok then ClauseResult.pass else ClauseResult.fail failCode

/-- Live-computed `BugCert.SlotSummary` clauses across all 5 mutant witnesses (`M01`–`M05`):
each mutant must satisfy clean safety (`true`) AND trigger mutant failure (`false`). -/
def liveMutantClauses : List ClauseResult :=
  [ liveClause (Mutants.M01.m01CleanSafe Mutants.M01.witnessM01 &&
                !(Mutants.M01.m01BuggySafe Mutants.M01.witnessM01)) 1,
    liveClause (Mutants.M02.m02CleanSafe Mutants.M02.witnessM02 &&
                !(Mutants.M02.m02BuggySafe Mutants.M02.witnessM02)) 2,
    liveClause (Mutants.M03.m03CleanSafe Mutants.M03.witnessM03 &&
                !(Mutants.M03.m03BuggySafe Mutants.M03.witnessM03)) 3,
    liveClause (Mutants.M04.m04CleanSafe Mutants.M04.witnessM04 &&
                !(Mutants.M04.m04BuggySafe Mutants.M04.witnessM04)) 4,
    liveClause (Mutants.M05.m05CleanSafe Mutants.M05.witnessM05 &&
                !(Mutants.M05.m05BuggySafe Mutants.M05.witnessM05)) 5 ]

/-- Live-computed `SlotSummary` certifying all 5 mutants dynamically via `BugCert.allClausesPass`. -/
def safetensorsMutantSlot : SlotSummary :=
  { slotId := 1, clauses := liveMutantClauses }

/-- All 5 live-computed mutant witness clauses pass (`allClausesPass_iff`). -/
theorem liveMutantClauses_all_pass :
    allClausesPass liveMutantClauses = true ∧
    (∀ c, c ∈ liveMutantClauses → c = ClauseResult.pass) :=
  ⟨by decide, (allClausesPass_iff liveMutantClauses).mp (by decide)⟩

/-- Aggregate 5/5 formal disproof and non-vacuity separation theorem across `M01`–`M05`. -/
theorem all_five_mutants_disproved :
    (¬ ∀ hdr, Mutants.M01.m01BuggySafe hdr = true) ∧
    (¬ ∀ hdr, Mutants.M02.m02BuggySafe hdr = true) ∧
    (¬ ∀ hdr, Mutants.M03.m03BuggySafe hdr = true) ∧
    (¬ ∀ hdr, Mutants.M04.m04BuggySafe hdr = true) ∧
    (¬ ∀ ts,  Mutants.M05.m05BuggySafe ts = true) ∧
    Mutants.M01.m01CleanSafe ≠ Mutants.M01.m01BuggySafe ∧
    Mutants.M02.m02CleanSafe ≠ Mutants.M02.m02BuggySafe ∧
    Mutants.M03.m03CleanSafe ≠ Mutants.M03.m03BuggySafe ∧
    Mutants.M04.m04CleanSafe ≠ Mutants.M04.m04BuggySafe ∧
    Mutants.M05.m05CleanSafe ≠ Mutants.M05.m05BuggySafe :=
  ⟨Mutants.M01.buggy_not_safe,
   Mutants.M02.buggy_not_safe,
   Mutants.M03.buggy_not_safe,
   Mutants.M04.buggy_not_safe,
   Mutants.M05.buggy_not_safe,
   Mutants.M01.nonvacuous_separation,
   Mutants.M02.nonvacuous_separation,
   Mutants.M03.nonvacuous_separation,
   Mutants.M04.nonvacuous_separation,
   Mutants.M05.nonvacuous_separation⟩

end SafetensorsCodeCert.BugInjection
