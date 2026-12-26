import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.Types
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Golden Vector Schema & 144 Certified Accept/Reject Vectors (`0` `Classical.choice`)

Defines typed `VectorCat` dispatch (`0` `String.beq`), 144 deterministic golden vectors
(64 accept covering all 22 `v0.8.0` dtypes, multi-tensor, sub-byte `F4`/`F6`, scalars,
empty tensors, alignment, and `__metadata__`; 80 reject covering every failure class in
`P1`–`P5` and `M01`–`M05`), and chunked zero-axiom parity proofs via
`ConstellationCore.BugCert.allParityMatch`.
-/

namespace SafetensorsCodeCert.Spec

open ConstellationCore
open ConstellationCore.BugCert

/-- Typed golden-vector category tag (avoids `String.beq` in proofs). -/
inductive VectorCat where
  | acceptDtypeAll22
  | acceptMultiTensor
  | acceptScalarEmpty
  | rejectHeaderTooLarge
  | rejectTruncatedHeader
  | rejectInvalidUtf8Json
  | rejectOverlapSpan
  | rejectGapSpan
  | rejectInvertedSpan
  | rejectTrailingPayload
  | rejectTruncatedData
  | rejectShapeOverflow
  | rejectSubbyteMisaligned
  | rejectSpanSizeMismatch
  | rejectScalarEmptyMismatch
  | rejectDuplicateKeyMeta
  deriving DecidableEq, Repr

def vectorCatName : VectorCat → String
  | .acceptDtypeAll22 => "accept_dtype_all22"
  | .acceptMultiTensor => "accept_multi_tensor"
  | .acceptScalarEmpty => "accept_scalar_empty"
  | .rejectHeaderTooLarge => "reject_header_too_large"
  | .rejectTruncatedHeader => "reject_truncated_header"
  | .rejectInvalidUtf8Json => "reject_invalid_utf8_json"
  | .rejectOverlapSpan => "reject_overlap_span"
  | .rejectGapSpan => "reject_gap_span"
  | .rejectInvertedSpan => "reject_inverted_span"
  | .rejectTrailingPayload => "reject_trailing_payload"
  | .rejectTruncatedData => "reject_truncated_data"
  | .rejectShapeOverflow => "reject_shape_overflow"
  | .rejectSubbyteMisaligned => "reject_subbyte_misaligned"
  | .rejectSpanSizeMismatch => "reject_span_size_mismatch"
  | .rejectScalarEmptyMismatch => "reject_scalar_empty_mismatch"
  | .rejectDuplicateKeyMeta => "reject_duplicate_key_meta"

/-- Single executable golden vector shared between Lean and the `#![forbid(unsafe_code)]` Rust harness. -/
structure StGoldenVector where
  id : String
  cat : VectorCat
  expectedAccept : Bool
  expectedError : String
  headerOverride : Nat
  extraBytes : Nat
  truncBytes : Nat
  rawBufOverride : Nat
  utf8Valid : Bool
  jsonValid : Bool
  hasMeta : Bool
  unpadded : Bool
  specialJson : String
  tensors : List TensorDesc
  deriving DecidableEq, Repr

/-- Maximum `stop` offset across a tensor list (or `0` when empty). -/
def maxSpanStop : List TensorDesc → Nat
  | [] => 0
  | t :: rest =>
    let r := maxSpanStop rest
    let m := if t.span.start ≤ t.span.stop then t.span.stop else t.span.start
    if m ≤ r then r else m

/-- Convert a `StGoldenVector` into its formal `CheckpointHeader` envelope. -/
def vectorToCheckpoint (v : StGoldenVector) : CheckpointHeader :=
  let dataLen := maxSpanStop v.tensors
  let headerLen := if v.headerOverride = 0 then 128 else v.headerOverride
  let nominalLen := HEADER_LEN_PREFIX + headerLen + dataLen
  let bufLen :=
    if v.rawBufOverride = 99 then 0
    else if 0 < v.rawBufOverride then v.rawBufOverride
    else nominalLen + v.extraBytes - v.truncBytes
  { bufLen := bufLen
    rawHeaderLen := headerLen
    headerLen := headerLen
    utf8Valid := v.utf8Valid
    jsonValid := v.jsonValid
    hasMeta := v.hasMeta
    tensors := v.tensors }

/-- Evaluate a golden vector through the Tier-2 executable model `validateCheckpoint`. -/
def evalGoldenVector (v : StGoldenVector) : Bool :=
  validateCheckpoint (vectorToCheckpoint v)

/-- Convert a `StGoldenVector` into a `ConstellationCore.BugCert.ParityRow`. -/
def toParityRow (v : StGoldenVector) : ParityRow :=
  { rowId := 0
    leanAccept := evalGoldenVector v
    implAccept := v.expectedAccept }

private def mkOk (id : String) (cat : VectorCat) (ts : List TensorDesc)
    (hasMeta : Bool := false) (unpadded : Bool := false) (specialJson : String := "") : StGoldenVector :=
  { id := id, cat := cat, expectedAccept := true, expectedError := "OK",
    headerOverride := 0, extraBytes := 0, truncBytes := 0, rawBufOverride := 0,
    utf8Valid := true, jsonValid := true, hasMeta := hasMeta, unpadded := unpadded,
    specialJson := specialJson, tensors := ts }

private def mkErr (id : String) (cat : VectorCat) (err : String) (ts : List TensorDesc)
    (headerOverride : Nat := 0) (extraBytes : Nat := 0) (truncBytes : Nat := 0)
    (rawBufOverride : Nat := 0) (utf8Valid : Bool := true) (jsonValid : Bool := true)
    (hasMeta : Bool := false) (specialJson : String := "") : StGoldenVector :=
  { id := id, cat := cat, expectedAccept := false, expectedError := err,
    headerOverride := headerOverride, extraBytes := extraBytes, truncBytes := truncBytes,
    rawBufOverride := rawBufOverride, utf8Valid := utf8Valid, jsonValid := jsonValid,
    hasMeta := hasMeta, unpadded := false, specialJson := specialJson, tensors := ts }

private def mkT (nid : Nat) (dt : Dtype) (sh : List Nat) (s e : Nat) : TensorDesc :=
  { nameId := nid, dtype := dt, shape := sh, span := { start := s, stop := e } }

/-- Chunk 1 (22 accept vectors): every single one of the 22 `v0.8.0` `Dtype` variants. -/
def chunk1AcceptDtypes : List StGoldenVector :=
  [ mkOk "V001" .acceptDtypeAll22 [mkT 1 .BOOL [4] 0 4],
    mkOk "V002" .acceptDtypeAll22 [mkT 1 .F4 [2, 2] 0 2],
    mkOk "V003" .acceptDtypeAll22 [mkT 1 .F6_E2M3 [4] 0 3],
    mkOk "V004" .acceptDtypeAll22 [mkT 1 .F6_E3M2 [2, 2] 0 3],
    mkOk "V005" .acceptDtypeAll22 [mkT 1 .U8 [8] 0 8],
    mkOk "V006" .acceptDtypeAll22 [mkT 1 .I8 [5] 0 5],
    mkOk "V007" .acceptDtypeAll22 [mkT 1 .F8_E5M2 [6] 0 6],
    mkOk "V008" .acceptDtypeAll22 [mkT 1 .F8_E4M3 [6] 0 6],
    mkOk "V009" .acceptDtypeAll22 [mkT 1 .F8_E8M0 [4] 0 4],
    mkOk "V010" .acceptDtypeAll22 [mkT 1 .F8_E4M3FNUZ [4] 0 4],
    mkOk "V011" .acceptDtypeAll22 [mkT 1 .F8_E5M2FNUZ [4] 0 4],
    mkOk "V012" .acceptDtypeAll22 [mkT 1 .I16 [3] 0 6],
    mkOk "V013" .acceptDtypeAll22 [mkT 1 .U16 [4] 0 8],
    mkOk "V014" .acceptDtypeAll22 [mkT 1 .F16 [2, 3] 0 12],
    mkOk "V015" .acceptDtypeAll22 [mkT 1 .BF16 [2, 2] 0 8],
    mkOk "V016" .acceptDtypeAll22 [mkT 1 .I32 [2, 2] 0 16],
    mkOk "V017" .acceptDtypeAll22 [mkT 1 .U32 [3] 0 12],
    mkOk "V018" .acceptDtypeAll22 [mkT 1 .F32 [1, 2, 3] 0 24],
    mkOk "V019" .acceptDtypeAll22 [mkT 1 .C64 [2] 0 16],
    mkOk "V020" .acceptDtypeAll22 [mkT 1 .F64 [2, 2] 0 32],
    mkOk "V021" .acceptDtypeAll22 [mkT 1 .I64 [3] 0 24],
    mkOk "V022" .acceptDtypeAll22 [mkT 1 .U64 [2] 0 16] ]

/-- Chunk 2 (22 accept vectors): multi-tensor, 4D shapes, sub-byte multi-dim, `__metadata__`, unpadded. -/
def chunk2AcceptMulti : List StGoldenVector :=
  [ mkOk "V023" .acceptMultiTensor [mkT 1 .F32 [2, 2] 0 16, mkT 2 .I32 [4] 16 32],
    mkOk "V024" .acceptMultiTensor [mkT 1 .F64 [2] 0 16, mkT 2 .F16 [4] 16 24, mkT 3 .U8 [3] 24 27],
    mkOk "V025" .acceptMultiTensor [mkT 1 .F32 [2, 2] 0 16, mkT 2 .F4 [1, 2] 16 17, mkT 3 .I64 [] 17 25, mkT 4 .U8 [0, 4] 25 25] true,
    mkOk "V026" .acceptMultiTensor [mkT 1 .F32 [1, 2, 2, 2] 0 32],
    mkOk "V027" .acceptMultiTensor [mkT 1 .BF16 [2, 2, 2, 2] 0 32] true,
    mkOk "V028" .acceptMultiTensor [mkT 1 .F4 [1, 2] 0 1],
    mkOk "V029" .acceptMultiTensor [mkT 1 .F4 [2, 3] 0 3],
    mkOk "V030" .acceptMultiTensor [mkT 1 .F4 [4, 4] 0 8],
    mkOk "V031" .acceptMultiTensor [mkT 1 .F6_E2M3 [2, 4] 0 6],
    mkOk "V032" .acceptMultiTensor [mkT 1 .F6_E3M2 [4, 3] 0 9],
    mkOk "V033" .acceptMultiTensor [mkT 1 .F4 [2] 0 1, mkT 2 .F6_E2M3 [4] 1 4, mkT 3 .F8_E4M3 [2] 4 6],
    mkOk "V034" .acceptMultiTensor [mkT 1 .I32 [2, 2] 0 16] false true,
    mkOk "V035" .acceptMultiTensor [mkT 1 .U8 [7] 0 7] true true,
    mkOk "V036" .acceptMultiTensor [mkT 1 .F32 [4] 0 16, mkT 2 .U8 [4] 16 20] false false "reverse_json_order",
    mkOk "V037" .acceptMultiTensor [mkT 1 .U64 [1] 0 8, mkT 2 .F32 [2] 8 16, mkT 3 .U16 [2] 16 20] true false "reverse_json_order",
    mkOk "V038" .acceptMultiTensor [mkT 1 .BOOL [1] 0 1, mkT 2 .BOOL [2] 1 3, mkT 3 .BOOL [3] 3 6],
    mkOk "V039" .acceptMultiTensor [mkT 1 .C64 [1, 1] 0 8, mkT 2 .F64 [1, 1] 8 16],
    mkOk "V040" .acceptMultiTensor [mkT 1 .I8 [2, 3, 4] 0 24],
    mkOk "V041" .acceptMultiTensor [mkT 1 .U16 [5] 0 10, mkT 2 .I16 [5] 10 20] true,
    mkOk "V042" .acceptMultiTensor [mkT 1 .F8_E5M2 [8] 0 8, mkT 2 .F8_E8M0 [8] 8 16],
    mkOk "V043" .acceptMultiTensor [mkT 1 .F32 [1] 0 4, mkT 2 .F32 [1] 4 8, mkT 3 .F32 [1] 8 12, mkT 4 .F32 [1] 12 16],
    mkOk "V044" .acceptMultiTensor [mkT 1 .U8 [1, 1, 1, 1, 1] 0 1] true ]

/-- Chunk 3 (20 accept vectors): empty files, scalar `shape = []`, zero-element empty shapes. -/
def chunk3AcceptScalarEmpty : List StGoldenVector :=
  [ mkOk "V045" .acceptScalarEmpty [],
    mkOk "V046" .acceptScalarEmpty [] true,
    mkOk "V047" .acceptScalarEmpty [] false true,
    mkOk "V048" .acceptScalarEmpty [mkT 1 .BOOL [] 0 1],
    mkOk "V049" .acceptScalarEmpty [mkT 1 .U8 [] 0 1],
    mkOk "V050" .acceptScalarEmpty [mkT 1 .I8 [] 0 1],
    mkOk "V051" .acceptScalarEmpty [mkT 1 .F16 [] 0 2],
    mkOk "V052" .acceptScalarEmpty [mkT 1 .BF16 [] 0 2],
    mkOk "V053" .acceptScalarEmpty [mkT 1 .I32 [] 0 4],
    mkOk "V054" .acceptScalarEmpty [mkT 1 .F32 [] 0 4],
    mkOk "V055" .acceptScalarEmpty [mkT 1 .F64 [] 0 8],
    mkOk "V056" .acceptScalarEmpty [mkT 1 .I64 [] 0 8],
    mkOk "V057" .acceptScalarEmpty [mkT 1 .C64 [] 0 8],
    mkOk "V058" .acceptScalarEmpty [mkT 1 .U8 [0] 0 0],
    mkOk "V059" .acceptScalarEmpty [mkT 1 .F32 [0, 4] 0 0],
    mkOk "V060" .acceptScalarEmpty [mkT 1 .I64 [3, 0, 5] 0 0],
    mkOk "V061" .acceptScalarEmpty [mkT 1 .F4 [0] 0 0],
    mkOk "V062" .acceptScalarEmpty [mkT 1 .F6_E2M3 [0, 3] 0 0],
    mkOk "V063" .acceptScalarEmpty [mkT 1 .U8 [0] 0 0, mkT 2 .U8 [0] 0 0, mkT 3 .F32 [2] 0 8],
    mkOk "V064" .acceptScalarEmpty [mkT 1 .F32 [2] 0 8, mkT 2 .F32 [0] 8 8, mkT 3 .I16 [] 8 10] true ]

/-- Chunk 4 (20 reject vectors): Pillar 1 framing cap, truncated header, invalid UTF-8/JSON. -/
def chunk4RejectP1 : List StGoldenVector :=
  [ mkErr "V065" .rejectHeaderTooLarge "HeaderTooLarge" [] (headerOverride := 100000001),
    mkErr "V066" .rejectHeaderTooLarge "HeaderTooLarge" [] (headerOverride := 100000008),
    mkErr "V067" .rejectHeaderTooLarge "HeaderTooLarge" [] (headerOverride := 200000000),
    mkErr "V068" .rejectHeaderTooLarge "HeaderTooLarge" [] (headerOverride := 18446744073709551615),
    mkErr "V069" .rejectTruncatedHeader "HeaderTooSmall" [] (rawBufOverride := 99),
    mkErr "V070" .rejectTruncatedHeader "HeaderTooSmall" [] (rawBufOverride := 1),
    mkErr "V071" .rejectTruncatedHeader "HeaderTooSmall" [] (rawBufOverride := 4),
    mkErr "V072" .rejectTruncatedHeader "HeaderTooSmall" [] (rawBufOverride := 7),
    mkErr "V073" .rejectTruncatedHeader "InvalidHeaderLength" [] (headerOverride := 256) (truncBytes := 128),
    mkErr "V074" .rejectTruncatedHeader "InvalidHeaderLength" [] (headerOverride := 64) (truncBytes := 1),
    mkErr "V075" .rejectTruncatedHeader "InvalidHeaderLength" [] (headerOverride := 1024) (truncBytes := 1000),
    mkErr "V076" .rejectInvalidUtf8Json "InvalidHeader" [] (utf8Valid := false) (specialJson := "bad_utf8_ff"),
    mkErr "V077" .rejectInvalidUtf8Json "InvalidHeader" [] (utf8Valid := false) (specialJson := "bad_utf8_cont"),
    mkErr "V078" .rejectInvalidUtf8Json "InvalidHeader" [] (utf8Valid := false) (specialJson := "bad_utf8_overlong"),
    mkErr "V079" .rejectInvalidUtf8Json "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "empty_header_zero"),
    mkErr "V080" .rejectInvalidUtf8Json "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "trunc_json"),
    mkErr "V081" .rejectInvalidUtf8Json "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "json_array"),
    mkErr "V082" .rejectInvalidUtf8Json "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "json_null"),
    mkErr "V083" .rejectInvalidUtf8Json "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "bad_dtype"),
    mkErr "V084" .rejectInvalidUtf8Json "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "dup_meta") ]

/-- Chunk 5 (20 reject vectors): Pillar 2 overlap, gaps, inverted spans, trailing smuggling, truncation. -/
def chunk5RejectP2 : List StGoldenVector :=
  [ mkErr "V085" .rejectOverlapSpan "InvalidOffset" [mkT 1 .U8 [8] 0 8, mkT 2 .U8 [8] 4 12],
    mkErr "V086" .rejectOverlapSpan "InvalidOffset" [mkT 1 .U8 [4] 0 4, mkT 2 .U8 [4] 0 4],
    mkErr "V087" .rejectOverlapSpan "InvalidOffset" [mkT 1 .F32 [4] 0 16, mkT 2 .F32 [4] 8 24],
    mkErr "V088" .rejectOverlapSpan "InvalidOffset" [mkT 1 .U8 [16] 0 16, mkT 2 .U8 [4] 4 8],
    mkErr "V089" .rejectOverlapSpan "InvalidOffset" [mkT 1 .U8 [4] 0 4, mkT 2 .U8 [8] 4 12, mkT 3 .U8 [4] 10 14],
    mkErr "V090" .rejectGapSpan "InvalidOffset" [mkT 1 .U8 [4] 0 4, mkT 2 .U8 [4] 8 12],
    mkErr "V091" .rejectGapSpan "InvalidOffset" [mkT 1 .U8 [4] 4 8],
    mkErr "V092" .rejectGapSpan "InvalidOffset" [mkT 1 .U8 [4] 0 4, mkT 2 .U8 [4] 5 9],
    mkErr "V093" .rejectGapSpan "InvalidOffset" [mkT 1 .F32 [1] 0 4, mkT 2 .F32 [1] 4 8, mkT 3 .F32 [1] 12 16],
    mkErr "V094" .rejectInvertedSpan "InvalidOffset" [mkT 1 .U8 [4] 8 4],
    mkErr "V095" .rejectInvertedSpan "InvalidOffset" [mkT 1 .U8 [8] 0 8, mkT 2 .U8 [4] 8 4],
    mkErr "V096" .rejectInvertedSpan "InvalidOffset" [mkT 1 .U8 [4] 0 4, mkT 2 .U8 [2] 4 2],
    mkErr "V097" .rejectInvertedSpan "InvalidOffset" [mkT 1 .U8 [1] 4 3],
    mkErr "V098" .rejectTrailingPayload "MetadataIncompleteBuffer" [mkT 1 .U8 [4] 0 4] (extraBytes := 1),
    mkErr "V099" .rejectTrailingPayload "MetadataIncompleteBuffer" [mkT 1 .U8 [4] 0 4] (extraBytes := 8),
    mkErr "V100" .rejectTrailingPayload "MetadataIncompleteBuffer" [mkT 1 .F32 [2] 0 8] (extraBytes := 64),
    mkErr "V101" .rejectTrailingPayload "MetadataIncompleteBuffer" [] (extraBytes := 1),
    mkErr "V102" .rejectTrailingPayload "MetadataIncompleteBuffer" [mkT 1 .F4 [2] 0 1] (extraBytes := 4),
    mkErr "V103" .rejectTruncatedData "MetadataIncompleteBuffer" [mkT 1 .U8 [8] 0 8] (truncBytes := 1),
    mkErr "V104" .rejectTruncatedData "MetadataIncompleteBuffer" [mkT 1 .F32 [2, 2] 0 16] (truncBytes := 4) ]

/-- Chunk 6 (20 reject vectors): Pillar 3 `usize` overflow, sub-byte misalignment, span mismatch. -/
def chunk6RejectP3 : List StGoldenVector :=
  [ mkErr "V105" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .U8 [4294967296, 4294967296] 0 0],
    mkErr "V106" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .U8 [4294967296, 4294967296, 1] 0 0],
    mkErr "V107" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .U8 [9223372036854775808, 2] 0 0],
    mkErr "V108" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .U8 [4611686018427387904, 4] 0 0],
    mkErr "V109" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .U8 [8589934592, 2147483648] 0 0],
    mkErr "V110" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .U8 [18446744073709551615, 2] 0 0],
    mkErr "V111" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .U8 [2305843009213693952, 1] 0 0],
    mkErr "V112" .rejectShapeOverflow "ValidationOverflow" [mkT 1 .F64 [288230376151711744, 1] 0 0],
    mkErr "V113" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F4 [1] 0 1],
    mkErr "V114" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F4 [3] 0 2],
    mkErr "V115" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F4 [1, 3] 0 2],
    mkErr "V116" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F4 [3, 5] 0 8],
    mkErr "V117" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F6_E2M3 [1] 0 1],
    mkErr "V118" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F6_E2M3 [2] 0 2],
    mkErr "V119" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F6_E2M3 [3] 0 3],
    mkErr "V120" .rejectSubbyteMisaligned "MisalignedSlice" [mkT 1 .F6_E3M2 [5] 0 4],
    mkErr "V121" .rejectSpanSizeMismatch "TensorInvalidInfo" [mkT 1 .F32 [2, 2] 0 12],
    mkErr "V122" .rejectSpanSizeMismatch "TensorInvalidInfo" [mkT 1 .F32 [2, 2] 0 20],
    mkErr "V123" .rejectSpanSizeMismatch "TensorInvalidInfo" [mkT 1 .U8 [4] 0 3],
    mkErr "V124" .rejectSpanSizeMismatch "TensorInvalidInfo" [mkT 1 .I64 [2] 0 8] ]

/-- Chunk 7 (20 reject vectors): Pillar 4 scalar/empty mismatches, sub-byte scalars, duplicate keys/meta. -/
def chunk7RejectP4 : List StGoldenVector :=
  [ mkErr "V125" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .F32 [] 0 0],
    mkErr "V126" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .F32 [] 0 2],
    mkErr "V127" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .F32 [] 0 8],
    mkErr "V128" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .U8 [] 0 0],
    mkErr "V129" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .U8 [] 0 2],
    mkErr "V130" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .I64 [] 0 4],
    mkErr "V131" .rejectScalarEmptyMismatch "MisalignedSlice" [mkT 1 .F4 [] 0 1],
    mkErr "V132" .rejectScalarEmptyMismatch "MisalignedSlice" [mkT 1 .F6_E2M3 [] 0 1],
    mkErr "V133" .rejectScalarEmptyMismatch "MisalignedSlice" [mkT 1 .F6_E3M2 [] 0 1],
    mkErr "V134" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .U8 [0] 0 1],
    mkErr "V135" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .F32 [0, 4] 0 4],
    mkErr "V136" .rejectScalarEmptyMismatch "TensorInvalidInfo" [mkT 1 .I64 [2, 0, 3] 0 8],
    mkErr "V137" .rejectDuplicateKeyMeta "InvalidOffset" [mkT 1 .U8 [4] 0 4, mkT 1 .U8 [4] 4 8] (specialJson := "dup_key_gap"),
    mkErr "V138" .rejectDuplicateKeyMeta "InvalidOffset" [mkT 1 .F32 [2] 0 8, mkT 1 .F32 [2] 8 16] (specialJson := "dup_key_gap"),
    mkErr "V139" .rejectDuplicateKeyMeta "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "bad_meta_int"),
    mkErr "V140" .rejectDuplicateKeyMeta "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "bad_meta_array"),
    mkErr "V141" .rejectDuplicateKeyMeta "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "neg_offset"),
    mkErr "V142" .rejectDuplicateKeyMeta "InvalidHeaderDeserialization" [] (jsonValid := false) (specialJson := "neg_shape"),
    mkErr "V143" .rejectSpanSizeMismatch "TensorInvalidInfo" [mkT 1 .F4 [2, 2] 0 3],
    mkErr "V144" .rejectSpanSizeMismatch "TensorInvalidInfo" [mkT 1 .F6_E2M3 [4] 0 4] ]

/-- Full 144-vector golden corpus (`64` accept + `80` reject). -/
def allGoldenVectors : List StGoldenVector :=
  chunk1AcceptDtypes ++ chunk2AcceptMulti ++ chunk3AcceptScalarEmpty ++
  chunk4RejectP1 ++ chunk5RejectP2 ++ chunk6RejectP3 ++ chunk7RejectP4

private theorem len_c1 : chunk1AcceptDtypes.length = 22 := rfl
private theorem len_c2 : chunk2AcceptMulti.length = 22 := rfl
private theorem len_c3 : chunk3AcceptScalarEmpty.length = 20 := rfl
private theorem len_c4 : chunk4RejectP1.length = 20 := rfl
private theorem len_c5 : chunk5RejectP2.length = 20 := rfl
private theorem len_c6 : chunk6RejectP3.length = 20 := rfl
private theorem len_c7 : chunk7RejectP4.length = 20 := rfl

private theorem parity_c1 : allParityMatch (chunk1AcceptDtypes.map toParityRow) = true := by decide
private theorem parity_c2 : allParityMatch (chunk2AcceptMulti.map toParityRow) = true := by decide
private theorem parity_c3 : allParityMatch (chunk3AcceptScalarEmpty.map toParityRow) = true := by decide
private theorem parity_c4 : allParityMatch (chunk4RejectP1.map toParityRow) = true := by decide
private theorem parity_c5 : allParityMatch (chunk5RejectP2.map toParityRow) = true := by decide
private theorem parity_c6 : allParityMatch (chunk6RejectP3.map toParityRow) = true := by decide
private theorem parity_c7 : allParityMatch (chunk7RejectP4.map toParityRow) = true := by decide

private theorem allParityMatch_append (xs ys : List ParityRow)
    (hx : allParityMatch xs = true) (hy : allParityMatch ys = true) :
    allParityMatch (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons a tl ih =>
    have ha : parityRowOk a = true := CertComb.bool_and_left hx
    have htl : allParityMatch tl = true := CertComb.bool_and_right hx
    show (parityRowOk a && allParityMatch (tl ++ ys)) = true
    rw [ha, ih htl]
    rfl

/-- Certified total vector count (`144 >= 128`). -/
theorem allGoldenVectors_length : allGoldenVectors.length = 144 := by
  unfold allGoldenVectors
  rw [List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, List.length_append,
      len_c1, len_c2, len_c3, len_c4, len_c5, len_c6, len_c7]

/-- Certified `144/144` Lean-vs-expected parity via chunked zero-axiom `BugCert.allParityMatch`. -/
theorem allGoldenVectors_parity_certified :
    allParityMatch (allGoldenVectors.map toParityRow) = true := by
  unfold allGoldenVectors
  rw [List.map_append, List.map_append, List.map_append,
      List.map_append, List.map_append, List.map_append]
  exact allParityMatch_append _ _
    (allParityMatch_append _ _
      (allParityMatch_append _ _
        (allParityMatch_append _ _
          (allParityMatch_append _ _
            (allParityMatch_append _ _ parity_c1 parity_c2)
            parity_c3)
          parity_c4)
        parity_c5)
      parity_c6)
    parity_c7

end SafetensorsCodeCert.Spec
