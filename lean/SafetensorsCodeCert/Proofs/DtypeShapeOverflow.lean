import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Pillar 3: Dtype, Shape `checked_mul` Overflow Immunity & Sub-Byte Divisibility

Proves exact `Nat` checked-multiplication overflow immunity (`nat_mul_le_of_le_div`),
arbitrary-rank shape product bounds, exact byte-length correspondence
`nelements(shape) * dtypeBitsize(d) = 8 * (stop - start)`, sub-byte `F4` / `F6`
divisibility characterizations via `ConstellationCore.MemLayout.blockDivisible`, and
impossibility of 64-bit wraparound forgery (`[2^32, 2^32]`). Strictly `<= {propext}`.
-/

namespace SafetensorsCodeCert.Proofs.DtypeShapeOverflow

open ConstellationCore
open ConstellationCore.CertComb
open SafetensorsCodeCert.Spec

/-- P3a Soundness of 64-bit `checkedMul64` via zero-choice `MemLayout.nat_mul_le_of_le_div`. -/
theorem checkedMul64_sound (a b p : Nat) (h : checkedMul64 a b = some p) :
    p = a * b ∧ a * b ≤ USIZE_MAX_64 := by
  cases b with
  | zero =>
    unfold checkedMul64 at h
    injection h with hp
    rw [Nat.mul_zero]
    exact ⟨hp.symm, Nat.zero_le USIZE_MAX_64⟩
  | succ b' =>
    unfold checkedMul64 at h
    cases hdec : decide (a ≤ USIZE_MAX_64 / (b' + 1)) with
    | false =>
      change (if decide (a ≤ USIZE_MAX_64 / (b' + 1)) = true then some (a * (b' + 1)) else none) = some p at h
      rw [hdec] at h
      change none = some p at h
      cases h
    | true =>
      change (if decide (a ≤ USIZE_MAX_64 / (b' + 1)) = true then some (a * (b' + 1)) else none) = some p at h
      rw [hdec] at h
      injection h with hp
      have hle : a ≤ USIZE_MAX_64 / (b' + 1) := of_decide_eq_true hdec
      exact ⟨hp.symm, MemLayout.nat_mul_le_of_le_div hle⟩

/-- Helper: `checkCheckedShapeProductAux` computes exact unbounded product within `USIZE_MAX_64`. -/
theorem checkCheckedShapeProductAux_sound (shape : List Nat) :
    ∀ acc p,
      acc ≤ USIZE_MAX_64 →
      checkCheckedShapeProductAux acc shape = some p →
      p = acc * shapeProduct shape ∧ acc * shapeProduct shape ≤ USIZE_MAX_64 := by
  induction shape with
  | nil =>
    intro acc p hacc h
    injection h with hp
    show p = acc * 1 ∧ acc * 1 ≤ USIZE_MAX_64
    rw [Nat.mul_one]
    exact ⟨hp.symm, hacc⟩
  | cons d ds ih =>
    intro acc p _ h
    cases hm : checkedMul64 acc d with
    | none =>
      change (match checkedMul64 acc d with
              | none => none
              | some acc' => checkCheckedShapeProductAux acc' ds) = some p at h
      rw [hm] at h
      change none = some p at h
      cases h
    | some acc' =>
      change (match checkedMul64 acc d with
              | none => none
              | some acc' => checkCheckedShapeProductAux acc' ds) = some p at h
      rw [hm] at h
      have hmul := checkedMul64_sound acc d acc' hm
      have hacc'Le : acc' ≤ USIZE_MAX_64 := by rw [hmul.1]; exact hmul.2
      have hrec := ih acc' p hacc'Le h
      have hassoc : acc' * shapeProduct ds = acc * (d * shapeProduct ds) := by
        rw [hmul.1, Nat.mul_assoc]
      show p = acc * (d * shapeProduct ds) ∧ acc * (d * shapeProduct ds) ≤ USIZE_MAX_64
      rw [← hassoc]
      exact hrec

/-- P3b Soundness of arbitrary-rank shape product check (`try_fold(1, checked_mul)`). -/
theorem checkCheckedShapeProduct_sound (shape : List Nat) (p : Nat)
    (h : checkCheckedShapeProduct shape = some p) :
    p = shapeProduct shape ∧ shapeProduct shape ≤ USIZE_MAX_64 := by
  have h1 : 1 ≤ USIZE_MAX_64 := by decide
  have hs := checkCheckedShapeProductAux_sound shape 1 p h1 h
  rw [Nat.one_mul] at hs
  exact hs

/-- P3c Soundness of `checkTensorDtypeShape`: certifies full `DtypeShapeByteExact` invariant. -/
theorem checkTensorDtypeShape_sound (t : TensorDesc) (h : checkTensorDtypeShape t = true) :
    DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start) := by
  unfold checkTensorDtypeShape at h
  cases hp : checkCheckedShapeProduct t.shape with
  | none =>
    rw [hp] at h
    exact Bool.noConfusion h
  | some nelems =>
    rw [hp] at h
    dsimp only at h
    cases hb : checkedMul64 nelems (dtypeBitsize t.dtype) with
    | none =>
      rw [hb] at h
      exact Bool.noConfusion h
    | some nbits =>
      rw [hb] at h
      dsimp only at h
      have hprod := checkCheckedShapeProduct_sound t.shape nelems hp
      have hbits := checkedMul64_sound nelems (dtypeBitsize t.dtype) nbits hb
      have hDivBool : MemLayout.blockDivisible nbits 8 = true := bool_and_left h
      have hSpanEq : t.span.stop - t.span.start = nbits / 8 :=
        of_decide_eq_true (bool_and_right h)
      have hDivSound := MemLayout.blockDivisible_sound nbits 8 hDivBool
      have hRecon := MemLayout.blockDivisible_reconstruct nbits 8 hDivBool
      have hNbitsEq : nbits = shapeProduct t.shape * dtypeBitsize t.dtype := by
        rw [hbits.1, hprod.1]
      have hNbitsLe : shapeProduct t.shape * dtypeBitsize t.dtype ≤ USIZE_MAX_64 := by
        rw [← hprod.1]
        exact hbits.2
      have hMod : (shapeProduct t.shape * dtypeBitsize t.dtype) % 8 = 0 := by
        rw [← hNbitsEq]
        exact hDivSound.2
      have hExact : shapeProduct t.shape * dtypeBitsize t.dtype = 8 * (t.span.stop - t.span.start) := by
        rw [← hNbitsEq, hSpanEq, Nat.mul_comm]
        exact hRecon.symm
      exact ⟨hprod.2, hNbitsLe, hMod, hExact⟩

/-- P3d Sub-byte `F4` (4-bit MXFP4) divisibility iff even element count (`n % 2 = 0`). -/
theorem f4_divisibility_iff (n : Nat) :
    (n * dtypeBitsize .F4) % 8 = 0 ↔ n % 2 = 0 := by
  have h2pos : 0 < 2 := by decide
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hlt : n % 2 < 2 := Nat.mod_lt n h2pos
  have hmul : n * 4 = (n % 2) * 4 + (n / 2) * 8 := by
    calc
      n * 4 = (2 * (n / 2) + n % 2) * 4 := congrArg (· * 4) hdm.symm
      _ = (2 * (n / 2)) * 4 + (n % 2) * 4 := Nat.add_mul _ _ 4
      _ = (n / 2) * (2 * 4) + (n % 2) * 4 := by
        rw [Nat.mul_comm 2 (n / 2), Nat.mul_assoc]
      _ = (n % 2) * 4 + (n / 2) * 8 := Nat.add_comm _ _
  have hmod : (n * 4) % 8 = ((n % 2) * 4) % 8 := by
    rw [hmul, Nat.add_mul_mod_self_right]
  show (n * 4) % 8 = 0 ↔ n % 2 = 0
  rw [hmod]
  cases hr : n % 2 with
  | zero =>
    constructor <;> intro _ <;> rfl
  | succ r' =>
    cases r' with
    | zero =>
      constructor
      · intro h0
        exact Nat.noConfusion h0
      · intro h0
        exact Nat.noConfusion h0
    | succ r'' =>
      rw [hr] at hlt
      exact False.elim (Nat.not_le.mpr hlt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r''))))

/-- P3e Sub-byte `F6` (6-bit MXFP6) divisibility iff multiple-of-4 element count (`n % 4 = 0`). -/
theorem f6_e2m3_divisibility_iff (n : Nat) :
    (n * dtypeBitsize .F6_E2M3) % 8 = 0 ↔ n % 4 = 0 := by
  have h4pos : 0 < 4 := by decide
  have hdm : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hlt : n % 4 < 4 := Nat.mod_lt n h4pos
  have hmul : n * 6 = (n % 4) * 6 + ((n / 4) * 3) * 8 := by
    calc
      n * 6 = (4 * (n / 4) + n % 4) * 6 := congrArg (· * 6) hdm.symm
      _ = (4 * (n / 4)) * 6 + (n % 4) * 6 := Nat.add_mul _ _ 6
      _ = (n / 4) * (4 * 6) + (n % 4) * 6 := by
        rw [Nat.mul_comm 4 (n / 4), Nat.mul_assoc]
      _ = ((n / 4) * 3) * 8 + (n % 4) * 6 := by
        rw [show (4 * 6 : Nat) = 3 * 8 from rfl, ← Nat.mul_assoc]
      _ = (n % 4) * 6 + ((n / 4) * 3) * 8 := Nat.add_comm _ _
  have hmod : (n * 6) % 8 = ((n % 4) * 6) % 8 := by
    rw [hmul, Nat.add_mul_mod_self_right]
  show (n * 6) % 8 = 0 ↔ n % 4 = 0
  rw [hmod]
  cases hr : n % 4 with
  | zero =>
    constructor <;> intro _ <;> rfl
  | succ r1 =>
    cases r1 with
    | zero =>
      constructor <;> intro h0 <;> exact Nat.noConfusion h0
    | succ r2 =>
      cases r2 with
      | zero =>
        constructor <;> intro h0 <;> exact Nat.noConfusion h0
      | succ r3 =>
        cases r3 with
        | zero =>
          constructor <;> intro h0 <;> exact Nat.noConfusion h0
        | succ r4 =>
          rw [hr] at hlt
          exact False.elim
            (Nat.not_le.mpr hlt
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r4))))))

/-- P3f Every byte-width or wider `Dtype` (`bitsize >= 8`) is unconditionally byte-aligned. -/
theorem byte_dtype_always_aligned (d : Dtype) (h : 8 ≤ dtypeBitsize d) (n : Nat) :
    (n * dtypeBitsize d) % 8 = 0 := by
  cases d with
  | F4 => exact False.elim (Nat.not_le.mpr (by decide : 4 < 8) h)
  | F6_E2M3 => exact False.elim (Nat.not_le.mpr (by decide : 6 < 8) h)
  | F6_E3M2 => exact False.elim (Nat.not_le.mpr (by decide : 6 < 8) h)
  | BOOL | U8 | I8 | F8_E5M2 | F8_E4M3 | F8_E8M0 | F8_E4M3FNUZ | F8_E5M2FNUZ =>
    exact Nat.mul_mod_left n 8
  | I16 | U16 | F16 | BF16 =>
    show (n * (2 * 8)) % 8 = 0
    rw [← Nat.mul_assoc]
    exact Nat.mul_mod_left (n * 2) 8
  | I32 | U32 | F32 =>
    show (n * (4 * 8)) % 8 = 0
    rw [← Nat.mul_assoc]
    exact Nat.mul_mod_left (n * 4) 8
  | C64 | F64 | I64 | U64 =>
    show (n * (8 * 8)) % 8 = 0
    rw [← Nat.mul_assoc]
    exact Nat.mul_mod_left (n * 8) 8

/-- P3g Explicit 64-bit wraparound rejection: `[2^32, 2^32]` overflows `checkedMul64`
and is rejected by `checkCheckedShapeProduct`, whereas wrapping multiplication collapses to `0`. -/
theorem reject_u64_wraparound_shape :
    checkCheckedShapeProduct [4294967296, 4294967296] = none ∧
    wrappingMul64 4294967296 4294967296 = 0 := by
  constructor <;> decide

/-- P3h Bridge to `ConstellationCore.MemLayout.nat_mul_le_of_le_div`:
four-dimensional shapes whose progressive division guards pass never overflow `USIZE_MAX_64`. -/
theorem shape4d_checked_product_fits (d0 d1 d2 d3 : Nat)
    (h0 : d0 ≤ USIZE_MAX_64)
    (h1 : 1 < d1 → d0 ≤ USIZE_MAX_64 / d1)
    (h2 : 1 < d2 → d0 * d1 ≤ USIZE_MAX_64 / d2)
    (h3 : 1 < d3 → d0 * d1 * d2 ≤ USIZE_MAX_64 / d3) :
    d0 * d1 * d2 * d3 ≤ USIZE_MAX_64 := by
  have p1 : d0 * d1 ≤ USIZE_MAX_64 := by
    cases d1 with
    | zero => rw [Nat.mul_zero]; exact Nat.zero_le _
    | succ k =>
      cases k with
      | zero => rw [Nat.mul_one]; exact h0
      | succ k' => exact MemLayout.nat_mul_le_of_le_div (h1 (Nat.succ_lt_succ (Nat.zero_lt_succ k')))
  have p2 : d0 * d1 * d2 ≤ USIZE_MAX_64 := by
    cases d2 with
    | zero => rw [Nat.mul_zero]; exact Nat.zero_le _
    | succ k =>
      cases k with
      | zero => rw [Nat.mul_one]; exact p1
      | succ k' => exact MemLayout.nat_mul_le_of_le_div (h2 (Nat.succ_lt_succ (Nat.zero_lt_succ k')))
  cases d3 with
  | zero => rw [Nat.mul_zero]; exact Nat.zero_le _
  | succ k =>
    cases k with
    | zero => rw [Nat.mul_one]; exact p2
    | succ k' => exact MemLayout.nat_mul_le_of_le_div (h3 (Nat.succ_lt_succ (Nat.zero_lt_succ k')))

end SafetensorsCodeCert.Proofs.DtypeShapeOverflow
