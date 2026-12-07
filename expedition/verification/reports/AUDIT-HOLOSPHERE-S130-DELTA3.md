# External & Deterministic Delta-3 Audit — `holosphere` S130 `LoopCDStrang` (`#4124`)

- **Timestamp (UTC):** `2026-11-26T20:22:30Z`
- **Target Repo & Commit:** `publish/holosphere-s130-loopcd-strang` (`a48548cfbcc96dabb2258412f39a02abb9df100d`, `parent = origin/main @ 06d9113d815a3a8055acd87c9ceee09be6c330f0`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `12` changed files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `hermes v0.23.4` (read-only archive snapshot, `48` lines — disjoint from Delta-2 `claude 2.1.332`): **`PASS`** (`HIGH 0 · MED 0 · LOW 3` non-blocking notes)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `aletheia audit-check`, `3× -I` CLI & R5 parity, `--live-lean`, dual `aletheia mutate`, `26`-site AST `BoolOp` sweep, and live boundary probes
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 3` non-blocking notes)

---

## 1. Audited Artifact SHA-256 Manifest (`12` Changed Files)

| File | SHA-256 |
|---|---|
| `lean/loopcd_strang/AxiomAudit.lean` | `43775e2730b1c7d8c464c45ad79461367a3971a662fa93e557fe7b86f2232d6e` |
| `lean/loopcd_strang/LoopCDStrang.lean` | `cd067e930862bf628fe88aad30bbbffb00bf0375c0c9f34034c0c55e70b07006` |
| `lean/loopcd_strang/LoopCDStrang/IntPoly.lean` | `4d1a7c54f188baef931e0f3863672bf6dd5034813b0f970de634776a4a4b5603` |
| `lean/loopcd_strang/LoopCDStrang/QuatStrang.lean` | `664b38394a6ef7822959c518249bb578a919117461976a6efcbc20314f7b5505` |
| `lean/loopcd_strang/LoopCDStrang/SphereChord.lean` | `8b71fad44937bbf4dfc226a7c8ad7363e470548addc5a6ec5fa0e2291a1b9f2f` |
| `lean/loopcd_strang/README.md` | `670c149ebab5f402601053e6d8f47cebae206e1e7055ad884af7195057d271bb` |
| `lean/loopcd_strang/lake-manifest.json` | `f664f84ffe4b7ee66a9e116d7c6a1d62d55d429830c8432501a439bdbc36c511` |
| `lean/loopcd_strang/lakefile.toml` | `aae789c28d8021d751bf40bfb3fd72d9e82bf793218cf03b2f53cf83a0f83a67` |
| `lean/loopcd_strang/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/loopcd_strang/loopcd_strang_certificate.json` | `e93c8e731658b692ff7b4f4de0887365c096811ea5822deaa1e38baceca53be5` |
| `lean/loopcd_strang/verify_loopcd_strang.py` | `4155045db5d2365afd707418031cc888caa9c557897dce2b19b29a0eb3c43ecd` |
| `tests/test_loopcd_strang_r5.py` | `510d647c6f1c611c6baef3e2b0fd122e334a044212b18bcda4841d053086d26f` |

*(Unchanged workspace files also verified bit-identical between repo working tree and read-only archive snapshot, including `.github/workflows/ci.yml` `5c06393c...`, `.github/workflows/pages.yml` `5804553c...`.)*

---

## 2. Deterministic, Mutation, & Live Probe Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability & Snapshot Parity | `git merge-tree --write-tree origin/main HEAD` + SHA-256 check | **`RC=0`**, all tracked files match read-only archive |
| Hygiene & Lean Audit | `aletheia audit-check lean/loopcd_strang --lean-audit --allow-project-import LoopCDStrang --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** (`5/5` Lean files, `0` findings, `1/1` R4, `0` leaks, `0` safety findings); root `.` (`98` files, `2/2` R4) & `tests/` (`1/1` R4) **`PASS`** |
| `3× -I` CLI Parity | `lean/loopcd_strang/verify_loopcd_strang.py --check` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Bit-identical stdout SHA-256 `1c99309f0c3313490181cc61199288410b0463de9f7b94cad041b726004e2135` (`RC=0` ×3) |
| `3× -I` R5 Test Suite | `python3 {-I -B, -I -O -B, -I -B -W error} tests/test_loopcd_strang_r5.py` | **`6 / 6 OK`** ×3 (`5.591s – 6.413s`, `0` skipped) |
| Live Lean 4 Verification | `python3 -I -B lean/loopcd_strang/verify_loopcd_strang.py --live-lean` | **`PASS`** (`thm3_acute_ball_floors: 100`, `thm4_commutative_collapse: 30`) |
| Dual Mutation (`default`) | `aletheia mutate lean/loopcd_strang/verify_loopcd_strang.py --max-mutants 0` | **`184 / 184 KILLED` (`100.0%`)**, `0` survived, `null_mutant=passed`, `truncated=False` |
| Dual Mutation (`--guards require_ok`) | `aletheia mutate ... --guards require_ok --max-mutants 0` | **`184 / 184 KILLED` (`100.0%`)**, `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` Sweep | `ast.And` <-> `ast.Or` across `verify_loopcd_strang.py` (`26` sites) | **`26 / 26 KILLED` (`100.0%`)** (`25` nonzero exit + `1` timeout kill at `:824` where `And->Or` alters comment scanning, confirmed isolated) |
| Live Boundary & Tamper Probes | Isolated temp copies of read-only snapshot | `sym_cert.json` -> `RC=2 SYMLINK_FORBIDDEN`; `cert.fifo` -> `RC=2 NON_REGULAR_FILE`; `400d` JSON w/ `PYTHONINTMAXSTRDIGITS=0` -> `RC=2 CERT_INT_TOO_LARGE`; `#eval 1 + 1` in `LoopCDStrang.lean --json` -> `RC=2 LEAN_STATIC_ESCAPE`; `#eval 1 + 1` in `AxiomAudit.lean --check` -> `RC=2 SOURCE_SHA256_MISMATCH`; extra `LeanEscTest.lean` -> `RC=2 LEAN_FILE_SET_FAIL` |

---

## 3. Disjoint External Collaborator Review (`hermes v0.23.4`, `PASS`)

All three Delta-2 blocking items were independently confirmed closed:

1. **HIGH #1 (`_FORBIDDEN_LEAN_CODE_RE` Lean Trust-Escape Guard):** Closed (`verify_loopcd_strang.py:164-187, :840-861, :1358-1377`). Uses `#[ \t]*(?!print[ \t]+axioms\b)[A-Za-z_]` plus explicit `elab_rules`, `term_elab`, `command_elab`, `tactic_elab`, `declare_syntax_cat`, `syntax_cat`, `run_tac`, `simproc`, `dsimproc`, `@\[`, `attribute`, and `IO.`/`System.` rules on comment/string-stripped sources; allows `LoopCDStrang.*` imports only; confirmed live with `#eval 1 + 1 -> RC=2 LEAN_STATIC_ESCAPE`.
2. **HIGH #2 (`O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, Ancestor Symlinks, `2 MiB` Cap):** Closed (`verify_loopcd_strang.py:30, :216-267, :1152-1167, :1426-1554`). Leaf/ancestor symlink rejection (`Path(__file__).absolute()`), `O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, and chunked `MAX_FILE_BYTES = 2_097_152` cap applied consistently across reads and writes; structured `RC=2` error exits verified live.
3. **MED #3 (`verify_pure_q_ast`, Pre-Parse JSON/TOML/UTF-8, Timeout, Doc/Cert Parity):** Closed (`verify_loopcd_strang.py:275-280, :330-485, :599-604, :715-754, :1026-1040, :1221-1345`). `verify_pure_q_ast` rejects `Div`/`FloorDiv`/`Mod` (`0` `%` operators, divisibility via `math.gcd`), tracks proven `Fraction` variable provenance, binds `38` theorems (`3` zero-axiom, `29` `propext`, `6` `propext+Quot.sound`) across `AxiomAudit.lean`, `README.md`, and certificate (`LOC 1905`).

**Non-Blocking Notes (`3 LOW`):**
- **L1:** `ci.yml:27-34` executes `tests/run_all.py` (which runs `test_loopcd_strang_r5.py` offline/tamper tests), whereas `.github/workflows/ci.yml` invokes `--check --live-lean` directly only on the 51-theorem verifier (`ci.yml:42-95`).
- **L2:** Certificate `source_files_sha256` binds the 8 Lean package/README/manifest files (`verify_loopcd_strang.py:1447`); self-integrity of `verify_loopcd_strang.py` is gated by AST audit + committed R5 controls.
- **L3:** Separate `_assert_no_symlink_ancestors` (`:216-220`) and `os.open(..., O_NOFOLLOW)` (`:231/:262`) checks cannot prevent post-check ancestor directory swap in pure userspace; mitigated by content SHA-256 verification against the pinned certificate.
