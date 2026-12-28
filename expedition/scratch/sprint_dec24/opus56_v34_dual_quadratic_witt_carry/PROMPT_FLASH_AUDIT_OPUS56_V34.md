You are an independent blinded auditor running a strict 7-gate verification + SOP-27 recursive Why-Peel on a pure-mathematics Lean 4.37.1 (`Init`-only) study (`WittCarryDualSieve`) before it is submitted to `Foundation-0/math0`.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside `deliverable/`.
- Copy `deliverable/` to `/tmp/audit_v34_$$`, run all Lean builds, `leanchecker`, and Python checks there, and DELETE `/tmp/audit_v34_$$` before finishing!
- Keep your verdict and Why-Peel completely blinded: zero model/vendor/CLI/agent names.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/`

RUN ALL 7 GATES INDEPENDENTLY:
1. **Gate 1 — Manifest & Hygiene:**
   - Inside `/tmp/audit_v34_$$`, run `sha256sum -c --status SHA256SUMS` (verify exact file count, all OK).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, ELF binaries, weights, `/home/` host paths, internal tracking IDs (`OPUS56*`, `V34`, `V32`, `V31`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), agent/model/vendor names, or em dashes (`—`).
   - Scan all `.lean` files for word-boundary `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide` (must be 0 tactic/declaration hits).
2. **Gate 2 — Clean Lean 4.37.1 Build (`Init`-only):**
   - Confirm `lean/lean-toolchain` is `leanprover/lean4:v4.37.1` and `lean/lakefile.toml` has ZERO external dependencies.
   - Run clean `lake build --wfail` in `/tmp/audit_v34_$$/lean` -> must exit 0 with 0 warnings.
3. **Gate 3 — Independent `leanchecker --fresh` + Full `#print axioms` Audit:**
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryDualSieve` -> must exit 0.
   - Independently run `lake env lean PrintAxioms.lean` AND cross-check against EVERY `theorem`/`lemma` in `WittCarryDualSieve/*.lean` so no public theorem is omitted from `PrintAxioms.lean`! Confirm exact total theorem count (`93`), exact axiom-free count, and `0` forbidden axioms!
4. **Gate 4 — Independent 3-Mode Python Verifier + Zero-Shared-Code Spot Checks:**
   - AST-scan all `.py` files (`dual_sieve.py`, `exotic.py`, `verify.py`): confirm `0` bare `assert`s, safe imports, no `shell=True`/`pickle`/`eval`/`exec`, no shadowed nested loop vars!
   - Run `src/verify.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) -> must exit 0 with byte-identical output and `0` `__pycache__` created!
   - Write a small independent zero-shared-code Python check in `/tmp` (deleted afterward) re-verifying:
     (a) `2x2x2 p=2` exhaustive all-256 duals quadratic form `Q_Λ|_{K(Λ)}` gives `0` hits;
     (b) exotic witness `L = 0000000001101011` in `2x2x2x2 p=2` has `|S|=9, dimK=2, dimR2=0` and STILL evaluates `Q_Λ = 0` on `K(Λ)`!
     (c) `data/sieve_receipt.txt` sum of duals matches `FINDINGS.md` and `README.md` accurately.
5. **Gate 5 — Static Security / CodeQL Hygiene:**
   - Confirm no `shell=True`, `pickle`, `eval`, `exec`, `yaml.load`, shadowed nested loop vars, bare `except`, or unsafe temp-file usage.
6. **Gate 6 — Mandatory `apros` Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on BOTH `README.md` and `FINDINGS.md` -> must report `0 failure(s), 0 warning(s)`.
7. **Gate 7 — SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/SOP27_WHY_PEEL_OPUS56_V34.md` (`<= 80` lines):
     - Strip labels (`Stage A -> B`) to the bare mathematical operators: why order-2 (`matrix_witt_carry_trivial`) collapses universally for ALL `Δ`, why order-3 collapses universally for `Δ=2,3` (`carry_trivial_two`, `carry_trivial_three`), why `Q_Λ|_{K(Λ)}` vanishes across `>2.06M` duals even on exotic kernel elements where `dim K > dim R2` (`L = 0000000001101011` in `2x2x2x2 p=2`), and peel layer-by-layer to certified bedrock (passing T1–T4 sieve!).
     - Clearly isolate the exact structural mystery of the `dim K > dim R2` exotic kernel elements (why they still lie in the isotropic cone of `Q_Λ`!) and propose 2 concrete next-wave formalization/proof attacks to settle `Δ >= 4` & universal Witt-carry collapse once and for all!

OUTPUTS (write cleanly and delete `/tmp/audit_v34_$$`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/SOP27_WHY_PEEL_OPUS56_V34.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/AUDIT_FLASH_OPUS56_V34_VERDICT.md` (`<= 45` lines, containing 7-gate table, exact independent counts, any blockers `R1..Rn` or `None`, and final line `VERDICT: PASS` / `VERDICT: CONDITIONAL_PASS` / `VERDICT: FAIL`).
