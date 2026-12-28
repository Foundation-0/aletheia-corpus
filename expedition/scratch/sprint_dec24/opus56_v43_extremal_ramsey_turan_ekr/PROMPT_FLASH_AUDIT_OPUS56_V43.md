You are an independent, adversarial formal-mathematics auditor performing a **blinded 7-gate audit** + **`SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel (with mandatory T1-T4 False-Bedrock Sieve)** of a Lean 4.37.1 (`Init`-only) extremal graph theory and Ramsey theory study.

EXECUTION RULES (CRITICAL):
- **NEVER call `self.wait` or sleep/poll!** Run synchronous bash commands only.
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).**
- **READ-ONLY SOURCE:** NEVER modify anything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/deliverable/`. Copy it to `/tmp/audit_v43_sandbox` for all Lean builds and Python runs, and DELETE `/tmp/audit_v43_sandbox` + all temp files at teardown!

TARGET DELIVERABLE (READ-ONLY):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/deliverable/`
(Cross-check claims against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/OPUS56_V43_REPORT.md` for consistency ONLY — internal report IDs must NOT appear in `deliverable/`.)

EXECUTE ALL 7 BLINDED AUDIT GATES:
1. **Gate 1 — Manifest, cleanliness, `apros`:**
   - `sha256sum -c SHA256SUMS` inside source deliverable -> `40/40 OK`, exit 0.
   - Zero `.lake/`, `__pycache__/`, `*.pyc`, `*.log` in `SHA256SUMS` or on disk; zero `/home/` paths, zero internal IDs (`OPUS56*`, `V43`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), zero model/vendor/CLI names, zero em dashes (`—`), zero secrets.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` -> MUST be `0/0`!
2. **Gate 2 — Lean 4.37.1 clean rebuild, `leanchecker --fresh`, axiom audit:**
   - In `/tmp/audit_v43_sandbox`, verify `lean-toolchain` = `leanprover/lean4:v4.37.1`, `lake-manifest.json` has `"packages": []`, library modules are strictly `Init`-only (only `AxiomAudit.lean` imports `Lean` for reflection).
   - Scan library modules for forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`) -> ZERO outside `AxiomAudit.lean`'s own audit scan strings.
   - Run `lake build --wfail` (must exit 0, 0 warnings), `lake env "$HOME/.local/bin/leanchecker" --fresh -v ExtremalRamsey` (exit 0), `lake env lean AxiomAudit.lean` (compare byte-for-byte with `axiom_audit.txt`, verify `324` public theorems, `33` axiom-free, `0` forbidden axioms across all constants), and `lake env lean PrintVerdicts.lean` (compare byte-for-byte with `lean_verdicts.txt`).
3. **Gate 3 — Independent zero-shared-code verification of mathematical witnesses & bounds:**
   - Write a fresh zero-shared-code Python script `/tmp/audit_v43_zsc.py` (delete at teardown) to independently verify:
     * Exact Turan edge counts `e(T(n,r))` & Mantel equality + gap formula `s(r-s)` across `(n,r)` grid;
     * Exact `C_4`-freeness & edge counts of Fano incidence (Heawood 14v, 21e), windmill graphs, `C_5`, Petersen (10v, 15e), and exact `ex(n; C4)` = `4, 6, 7, 9, 11` for `n = 4..8` by brute-force/exact check;
     * Exact Ramsey lower-bound witnesses: `C_5` (`R(3,3) > 5`), circulant `{±1, ±4}` mod 8 (`R(3,4) > 8`), circulant `{±1, ±5}` mod 13 (`R(3,5) > 13`, verifying `{±1, ±5}` are nonzero cubes mod 13), Paley `P_17` (`R(4,4) > 17`: verify zero `K_4` AND zero `I_4` independently!);
     * Exact Schur partitions for `S(1)=1, S(2)=4, S(3)=13` (verify sum-free colors on `{1..13}` and no 3-coloring of `{1..14}` independently!);
     * Exact EKR star size `C(n-1, k-1)` & Katona cyclic bound + counterexample for `k < n < 2k` and recovery for `n <= k`!
4. **Gate 4 — Python 3-mode byte-identical parity & static AST hygiene:**
   - In `/tmp/audit_v43_sandbox`, run `src/verify.py` under `python3 -I -B`, `-I -O -B`, and `-I -B -W error` -> exit 0, byte-identical output matching `verifier_receipt.txt` (`1,374/1,374` rows, all `30` fault codes hit).
   - AST-check `src/verify.py` (and any other `.py`): ZERO bare `assert`s, ZERO floats, ZERO shadowed nested loop vars, stdlib-only.
5. **Gate 5 — Adversarial negative controls & tamper resistance:**
   - Verify `NegativeControls.lean` (confirm ALL `10/10` false Lean claims are refused by Lean kernel — run individually so each claim fails independently, not just the first!).
   - Construct at least `6` independent tampered copies of `deliverable/` in `/tmp/audit_v43_tamper*` (flipping cert data, verdict, mutant, axiom receipt, SHA256SUMS, witness) and verify clean rejection! Delete all tamper dirs at teardown.
6. **Gate 6 — Mandatory `SOP-27` Retrodictive Future-Back Inversion, 5-Layer Recursive "Why?" Peel & Explicit T1-T4 False-Bedrock Sieve:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/SOP27_WHY_PEEL_OPUS56_V43.md` covering:
   - Stage A -> B bare-operator extraction across all 5 pillars (Turán inductive degree-peeling, integer Cauchy-Schwarz cherry double-counting, Ramsey/Schur inductive pigeonhole + algebraic Cayley/Paley difference obstructions, Katona cyclic double-counting, decidable certificate soundness + fault taxonomy).
   - Deep peel of the **surprising brief corrections** discovered in `OPUS56_V43` (why `ex(n; C4)` drops strictly below the KST integer bound at `n=6,7,8` and why `C_5`/Petersen are NOT extremal for `C_4`; why `{±1, ±5} mod 13` are nonzero cubes rather than quadratic non-residues; why EKR fails strictly on the open band `k < n < 2k` yet holds again for `n <= k`!).
   - Mandatory **T1–T4 False-Bedrock Sieve** (T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate).
   - Bare-operator transfer matrix across our research pillars.
7. **Gate 7 — Teardown & Final Verdict:**
   - Delete `/tmp/audit_v43_sandbox`, `/tmp/audit_v43_zsc.py`, `/tmp/audit_v43_tamper*`, confirm source deliverable untouched & `40/40 SHA256SUMS OK`.
   - Write final verdict report (`VERDICT: PASS` or `FAIL`, defect counts `R1_critical`, `R2_major`, `R3_minor`, command/digest receipts) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/AUDIT_FLASH_OPUS56_V43_VERDICT.md`.
