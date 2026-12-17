import EntangleCert

/-!
# EntangleCert v1.0.0 — Deterministic Golden Vector Emitter (`EmitGoldenVectors.lean`)

Run sequentially via:
  `lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean`
Writes LF-normalized:
- `../artifacts/golden_vectors.json`
- `../artifacts/golden_vectors.json.sha256`
-/

def main : IO Unit := do
  let kat := EntangleCert.GoldenVectors.sha256String "abc"
  let expectedKat := "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  if kat != expectedKat then
    throw <| IO.userError s!"SHA-256 KAT mismatch: got {kat}, expected {expectedKat}"
  let artDir : System.FilePath := "../artifacts"
  IO.FS.createDirAll artDir
  let jsonStr := EntangleCert.GoldenVectors.renderGoldenVectorsJson
  let digest := EntangleCert.GoldenVectors.sha256String jsonStr
  let jsonPath := artDir / "golden_vectors.json"
  let shaPath := artDir / "golden_vectors.json.sha256"
  IO.FS.writeBinFile jsonPath jsonStr.toUTF8
  let shaLine := digest ++ "  golden_vectors.json\n"
  IO.FS.writeBinFile shaPath shaLine.toUTF8
  IO.println s!"emitted {EntangleCert.GoldenVectors.goldenVectors.length} golden vectors"
  IO.println s!"sha256={digest}"
