# W2-Lean-Verify · ec-dlog-lean-v1 · Independent Kernel Verification
**Verdict: `EXPORT_VERIFIED_SOURCE_PARTIAL`**

## Independently executed
1. Downloaded `ec-dlog-lean-proof.zip` from GitHub release `ec-dlog-lean-v1`. SHA-256 `37213e50…a3b357f` matches `SHA256SUMS.txt`. Exit 0.
2. Archive integrity: all 4 entries in `archives.sha256` OK. Mode = `linked`.
3. Decompressed exports match kit's `linked-exports.sha256` byte-for-byte: `statement.ndjson`=`a0a9ca9b…f8ef79`, `solve.ndjson`=`9ec8e4e7…ebdf9`.
4. `inspect_export.py`: exact prefix 169,758,701 bytes; Lean 4.30.0-rc2 (githash `3dc1a088…bd7cc`), format 3.1.0. **81,097 declarations** (thm: 61,392, def: 15,689, types: 1,242, ctors: 1,466, recs: 1,244, quot: 4, opaque: 57, axiom: 3). **Axioms: `propext`, `Classical.choice`, `Quot.sound` only.** Direct binding confirmed: `Links.search`→`elliptic_discrete_logarithm`, `Links.single`→`single_tape`.
5. **Nanoda** (sha `8241c5e6…e5a8`): "Checked 81097 declarations with no errors". Exit 0, 92.5s, peak RSS 665 MiB.
6. **con-leche** (sha `a6380d68…b193`): "accepted 78383 declarations (--verified)". Exit 0, 317.2s, peak RSS 952 MiB.
7. **leanchecker** (sha `2b2ff088…8798`): "Lean default kernel accepts the solution". Exit 0, 123.2s, peak RSS 1,063 MiB.
All three independent kernels accept the full 678,749,903-byte proof export.

## NOT independently executed
- **Source build** (`check.py`): not attempted. Needs Lean 4.30.0-rc2 (absent), Mathlib@5450b53 oleans (several GB), 508-module compile (~2–6 h at `--jobs 2`). Exceeds session budget.
- **`#eval` witnesses** (F₂/F₃/F₅/F₂₅/F₂₇ discrete logs in `Examples.lean`/`SlowExamples.lean`/`PrimaryExamples.lean`): compile-time only, not in export. Not run.
- **`--fresh`/`--replay`** leanchecker passes: not run.
- **`GaussTape.lean`** standalone: not separately compiled; its declarations are inside the 81,097 checked via the `ECSolve.Verification` dependency closure.

## Safety
- `elan default` unchanged: `stable`→v4.37.1 before and after (settings.toml diff: identical).
- All checkers wrapped in `host_resource_guard.py --pool lean --min-mem-gib 8`.
- Artifacts confined to `scratch/wave2_hexagon_lean_verify/`. Original kit untouched.
- Scripts audited line-by-line: no `rm -rf`, no `curl|bash`, no sudo, no out-of-tree writes.
Full forensic log: `REPORT.md` (SHA-256 `f780bd302e1f1f3dd78c06bda7e09d31fe91d68d463b744952c16e7b1def979f`).
