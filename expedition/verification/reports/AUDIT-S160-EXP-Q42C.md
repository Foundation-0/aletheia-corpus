# External & Deterministic Audit — `Track S160` (`EXP-Q42c` Reciprocity Gate)

- **Target Track:** `track-s160-wave21-exact-operators/q42c_reciprocity_gate`
- **Artifacts Audited:** `10` tracked deliverables (`REPORT_S160_Q42C.md`, `verify_s160_q42c_reciprocity_gate.py`, `test_s160_q42c_r5.py`, `s160_q42c_reciprocity_certificate.json`, `lean/ReciprocityGate.lean`, `lean/ReciprocityGate/Basic.lean`, `lean/AxiomAudit.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`)
- **Snapshot Integrity:** `10/10` clean files in read-only `/dev/shm` staging matched working tree (`0` `.lake`, `0` `__pycache__`).
- **Disjoint External Provenance:** Mistral Vibe `mistral-large-4-0` (`vibe 3.1.4`, strict read-only `--enabled-tools read_file`, all `10` files read in full; initial timeout recovered via `--resume` `RC=0`, `5,943 B`).
- **Final Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 4`)

---

## 1. Disjoint External Audit Summary (`mistral-large-4-0`)

- **Mathematics & Lean 4 Parity (`9` theorems):** Verified all `9` theorems (`lean/ReciprocityGate/Basic.lean:20,29,51,67,80,85,92,97,110`), matching `AxiomAudit.lean:3-11` (`9` `#print axioms`), `lean_loc = 136`, `packages = []`, and exact rational witness (`indep = 1/50`, half-correlated `joint = 3/50`, full collusion `1/10`, collation factor `5/1`).
- **Independent Seeded Benchmark Replication:** External collaborator re-implemented Mersenne Twister (`random.Random(16042)`) independently from first principles and reproduced `planted_scores`, `null_scores`, `null_edge_counts`, `wins = 400`, `ties = 0` -> `AUROC = 1/1`, `FPR = 0/1`, `TPR = 1/1` identically to `s160_q42c_reciprocity_certificate.json`.
- **Certificate & Hashing Parity:** Canonical certificate bytes (`2,614 B`) hash to `527d2c31...360c6c` (`--check --json`), and compact payload digest matches `payload_sha256` (`698769dc...277f8c`).
- **Fail-Closed Graph, I/O, JSON, & Escape Scanner:** Confirmed fail-closed graph gates (`SELF_REVIEW_FORBIDDEN`, `UNKNOWN_REVIEWER/AUTHOR`, `NON_DISJOINT_LANE`, `DUPLICATE_EDGE`, `RECIPROCITY_2CYCLE_DETECTED`), `O_DIRECTORY | O_NOFOLLOW` dir open, `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + `1 MiB` streaming read, symlink-ancestor check, UTF-8/BOM/CR/LF guards, `MAX_DEPTH = 32`, `MAX_INT_DIGITS = 256`, `RecursionError -> RC=2`, and pure-Q AST (`0 BoolOp`, `0 Assert`, `0` float literals).

### Non-Blocking Notes (`LOW 4`)
1. `REPORT_S160_Q42C.md:32-34`: Prose phrasing `"exact factor identity"` is algebraic commutativity; the actual factor bound rests on the inequality and `5/1` witness.
2. `verify_s160_q42c_reciprocity_gate.py:27-32`: `_FORBIDDEN_LEAN_RE` omits `partial` / `noncomputable` (none exist in the package; defense-in-depth note).
3. `verify_s160_q42c_reciprocity_gate.py:266-277`: Null graphs drop self-loops/duplicates at realization time, accurately described in `REPORT_S160_Q42C.md:63-66` as stub matching.
4. `REPORT_S160_Q42C.md:80-88`: Live build/mutation claims fall outside static read-only audit scope and are independently verified in Section 2.

---

## 2. Deterministic, Lean 4, & Mutation Verification

| Check | Result | Details |
|---|---|---|
| `aletheia audit-check` | **`PASS`** | `--lean-audit --allow-project-import ReciprocityGate --strict-ancestors --safety-scan --strict-unseeded`: `10` files, `2/2` R4, `3` Lean, `0` findings |
| `3x -I` `--check --json` | **`PASS`** | `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical (`527d2c31...360c6c`) |
| `3x -I -B` `test_s160_q42c_r5.py` | **`15/15 OK ×3`** | `0.812s`, `0.800s`, `0.678s` (`0` skips) |
| `--live-lean` (`Lean 4.36.0`) | **`RC=0`** | Pure-`Init` build + `AxiomAudit` clean (`lean/.lake` removed after build check) |
| `aletheia mutate` (default guards) | **`110/110 (100.0%)`** | `0` survived (`verify_s160_q42c_reciprocity_gate.py`) |
| `aletheia mutate` (`--guards require_ok`) | **`110/110 (100.0%)`** | `0` survived (`verify_s160_q42c_reciprocity_gate.py`) |
| Whole-file `ast.BoolOp` flip count | **`0 / 0`** | `0` `BoolOp` nodes in verifier source |
