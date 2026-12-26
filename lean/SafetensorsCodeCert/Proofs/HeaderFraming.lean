import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Pillar 1: Header Framing & Exact Buffer Partition (`SafeTensors::read_metadata`)

Proves `N <= MAX_HEADER_SIZE`, overflow-free framing `8 + N <= bufLen` via
`ConstellationCore.ByteSec.sliceInBounds_iff`, exact header/data partition via
`ByteSec.prefix_suffix_partition_safe`, and safe tensor subwindow slicing via
`ByteSec.subwindow_safe`. Strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`).
-/

namespace SafetensorsCodeCert.Proofs.HeaderFraming

open ConstellationCore
open ConstellationCore.CertComb
open SafetensorsCodeCert.Spec

/-- P1 Soundness: executable `checkHeaderFraming` certifies `HeaderFramingSafe`. -/
theorem checkHeaderFraming_sound (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (h : checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true) :
    HeaderFramingSafe headerLen bufLen utf8Valid jsonValid := by
  unfold checkHeaderFraming at h
  have h1 := bool_and_left h
  have hJson : jsonValid = true := bool_and_right h
  have h2 := bool_and_left h1
  have hUtf8 : utf8Valid = true := bool_and_right h1
  have h3 := bool_and_left h2
  have hSlice : ByteSec.sliceInBounds HEADER_LEN_PREFIX headerLen bufLen = true :=
    bool_and_right h2
  have hBuf : HEADER_LEN_PREFIX ≤ bufLen := of_decide_eq_true (bool_and_left h3)
  have hCap : headerLen ≤ MAX_HEADER_SIZE := of_decide_eq_true (bool_and_right h3)
  have hWin : ByteSec.noOverflowWindow HEADER_LEN_PREFIX headerLen bufLen :=
    (ByteSec.sliceInBounds_iff HEADER_LEN_PREFIX headerLen bufLen).mp hSlice
  exact ⟨hBuf, hCap, hWin, hUtf8, hJson⟩

/-- P1 Completeness / Liveness: any input satisfying `HeaderFramingSafe` passes `checkHeaderFraming`. -/
theorem checkHeaderFraming_complete (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (h : HeaderFramingSafe headerLen bufLen utf8Valid jsonValid) :
    checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true := by
  rcases h with ⟨hBuf, hCap, hWin, hUtf8, hJson⟩
  unfold checkHeaderFraming
  have hSlice : ByteSec.sliceInBounds HEADER_LEN_PREFIX headerLen bufLen = true :=
    (ByteSec.sliceInBounds_iff HEADER_LEN_PREFIX headerLen bufLen).mpr hWin
  rw [decide_eq_true hBuf, decide_eq_true hCap, hSlice, hUtf8, hJson]
  rfl

/-- P1 Exact Equivalence: `checkHeaderFraming = true ↔ HeaderFramingSafe`. -/
theorem checkHeaderFraming_iff (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool) :
    checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true ↔
      HeaderFramingSafe headerLen bufLen utf8Valid jsonValid :=
  ⟨checkHeaderFraming_sound headerLen bufLen utf8Valid jsonValid,
   checkHeaderFraming_complete headerLen bufLen utf8Valid jsonValid⟩

/-- P1 Exact Buffer Partition via `ByteSec.prefix_suffix_partition_safe`:
a valid header splits `[0, bufLen)` into in-bounds header prefix `[0, 8 + N)`
and in-bounds tensor data suffix `[8 + N, bufLen)` of exact length `bufLen - (8 + N)`. -/
theorem header_data_partition_safe (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (h : checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true) :
    ByteSec.sliceInBounds 0 (HEADER_LEN_PREFIX + headerLen) bufLen = true ∧
    ByteSec.sliceInBounds (HEADER_LEN_PREFIX + headerLen)
      (bufLen - (HEADER_LEN_PREFIX + headerLen)) bufLen = true ∧
    (HEADER_LEN_PREFIX + headerLen) + (bufLen - (HEADER_LEN_PREFIX + headerLen)) = bufLen := by
  have hs := checkHeaderFraming_sound headerLen bufLen utf8Valid jsonValid h
  have hle : HEADER_LEN_PREFIX + headerLen ≤ bufLen := hs.2.2.1.2.2
  have hfull : ByteSec.sliceInBounds 0 bufLen bufLen = true :=
    decide_eq_true (by rw [Nat.zero_add]; exact Nat.le_refl bufLen)
  have hpart := ByteSec.prefix_suffix_partition_safe 0 bufLen bufLen
    (HEADER_LEN_PREFIX + headerLen) hfull hle
  have h0 : 0 + (HEADER_LEN_PREFIX + headerLen) = HEADER_LEN_PREFIX + headerLen :=
    Nat.zero_add (HEADER_LEN_PREFIX + headerLen)
  have hpre : ByteSec.sliceInBounds 0 (HEADER_LEN_PREFIX + headerLen) bufLen = true := hpart.1
  have hsuf : ByteSec.sliceInBounds (HEADER_LEN_PREFIX + headerLen)
      (bufLen - (HEADER_LEN_PREFIX + headerLen)) bufLen = true := by
    rw [h0] at hpart
    exact hpart.2
  exact ⟨hpre, hsuf, Nat.add_sub_of_le hle⟩

/-- P1 Subwindow Lift via `ByteSec.subwindow_safe`: any tensor span `[s, e)` inside
`dataLen = bufLen - (8 + N)` maps to an in-bounds window of the full file buffer. -/
theorem tensor_slice_in_full_buffer (headerLen bufLen s e : Nat) (utf8Valid jsonValid : Bool)
    (h : checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true)
    (hle : s ≤ e) (hbound : e ≤ bufLen - (HEADER_LEN_PREFIX + headerLen)) :
    ByteSec.sliceInBounds (HEADER_LEN_PREFIX + headerLen + s) (e - s) bufLen = true := by
  have hpart := header_data_partition_safe headerLen bufLen utf8Valid jsonValid h
  have hsub : ByteSec.sliceInBounds s (e - s) (bufLen - (HEADER_LEN_PREFIX + headerLen)) = true := by
    unfold ByteSec.sliceInBounds
    rw [Nat.add_sub_of_le hle]
    exact decide_eq_true hbound
  exact ByteSec.subwindow_safe (HEADER_LEN_PREFIX + headerLen)
    (bufLen - (HEADER_LEN_PREFIX + headerLen)) bufLen s (e - s) hpart.2.1 hsub

/-- P1 Rejection: any header length exceeding `MAX_HEADER_SIZE` (100 MB) is rejected. -/
theorem reject_header_too_large (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (hgt : MAX_HEADER_SIZE < headerLen) :
    checkHeaderFraming headerLen bufLen utf8Valid jsonValid = false := by
  unfold checkHeaderFraming
  have hnot : ¬ (headerLen ≤ MAX_HEADER_SIZE) := Nat.not_le.mpr hgt
  rw [decide_eq_false hnot]
  cases decide (HEADER_LEN_PREFIX ≤ bufLen) <;> rfl

/-- P1 Rejection: any truncated buffer (`bufLen < 8 + headerLen`) is rejected. -/
theorem reject_truncated_buffer (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (hlt : bufLen < HEADER_LEN_PREFIX + headerLen) :
    checkHeaderFraming headerLen bufLen utf8Valid jsonValid = false := by
  unfold checkHeaderFraming ByteSec.sliceInBounds
  have hnot : ¬ (HEADER_LEN_PREFIX + headerLen ≤ bufLen) := Nat.not_le.mpr hlt
  rw [decide_eq_false hnot]
  cases decide (HEADER_LEN_PREFIX ≤ bufLen) <;>
  cases decide (headerLen ≤ MAX_HEADER_SIZE) <;> rfl

/-- P1 Rejection: invalid UTF-8 header bytes are rejected. -/
theorem reject_invalid_utf8 (headerLen bufLen : Nat) (jsonValid : Bool) :
    checkHeaderFraming headerLen bufLen false jsonValid = false := by
  unfold checkHeaderFraming
  cases decide (HEADER_LEN_PREFIX ≤ bufLen) <;>
  cases decide (headerLen ≤ MAX_HEADER_SIZE) <;>
  cases ByteSec.sliceInBounds HEADER_LEN_PREFIX headerLen bufLen <;> rfl

end SafetensorsCodeCert.Proofs.HeaderFraming
