import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.Types
import SafetensorsCodeCert.Spec.VectorSchema

/-!
# Executable Golden Vector Emitter (`EmitGoldenVectors.lean`)

Emits the 144 certified accept+reject golden vectors as canonical LF-terminated JSON
using `ConstellationCore.WireJson`. Supports `--stdout` (for CI `diff -u` parity) or
writing to a target path (`--out <path>`).
-/

open ConstellationCore.WireJson
open SafetensorsCodeCert.Spec

private def encodeTensor (t : TensorDesc) : String :=
  jObj [
    jField "name_id" (jNat t.nameId),
    jField "dtype" (jStr (dtypeName t.dtype)),
    jField "shape" (jNatList t.shape),
    jField "start" (jNat t.span.start),
    jField "stop" (jNat t.span.stop)
  ]

private def encodeVector (v : StGoldenVector) : String :=
  jObj [
    jField "id" (jStr v.id),
    jField "category" (jStr (vectorCatName v.cat)),
    jField "expected_accept" (jBool v.expectedAccept),
    jField "lean_accept" (jBool (evalGoldenVector v)),
    jField "expected_error" (jStr v.expectedError),
    jField "header_override" (jNat v.headerOverride),
    jField "extra_bytes" (jNat v.extraBytes),
    jField "trunc_bytes" (jNat v.truncBytes),
    jField "raw_buf_override" (jNat v.rawBufOverride),
    jField "utf8_valid" (jBool v.utf8Valid),
    jField "json_valid" (jBool v.jsonValid),
    jField "has_meta" (jBool v.hasMeta),
    jField "unpadded" (jBool v.unpadded),
    jField "special_json" (jStr v.specialJson),
    jField "tensors" (jArr (v.tensors.map encodeTensor))
  ]

private def countAccept : List StGoldenVector → Nat
  | [] => 0
  | v :: rest => (if v.expectedAccept then 1 else 0) + countAccept rest

private def renderStGoldenVectorsJson : String :=
  let total := allGoldenVectors.length
  let nAccept := countAccept allGoldenVectors
  let nReject := total - nAccept
  let rows := allGoldenVectors.map encodeVector
  jObj [
    jField "schema_version" (jStr "safetensors-golden-vectors-v1"),
    jField "upstream_repo" (jStr "https://github.com/huggingface/safetensors"),
    jField "upstream_tag" (jStr "v0.8.0"),
    jField "upstream_commit" (jStr "a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6"),
    jField "total_vectors" (jNat total),
    jField "accept_vectors" (jNat nAccept),
    jField "reject_vectors" (jNat nReject),
    jField "vectors" (jArr rows)
  ] ++ "\n"

def main (args : List String) : IO Unit := do
  let out := renderStGoldenVectorsJson
  match args with
  | ["--stdout"] => IO.print out
  | ["--out", path] => IO.FS.writeFile path out
  | [] => IO.print out
  | _ =>
    IO.eprintln "Usage: emit_golden_vectors [--stdout | --out <path>]"
    IO.Process.exit 2
