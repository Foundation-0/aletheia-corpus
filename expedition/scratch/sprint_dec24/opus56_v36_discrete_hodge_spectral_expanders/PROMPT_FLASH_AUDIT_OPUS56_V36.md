You are an independent blinded auditor running a strict 7-gate verification + SOP-27 recursive Why-Peel on a pure-mathematics Lean 4.37.1 (`Init`-only) study (`DiscreteHodgeExpanders`) before it is submitted to `[REDACTED_SECRET:private_org_ref]`.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside `deliverable/`.
- Copy `deliverable/` to `/tmp/audit_v36_$$`, run all Lean builds, `leanchecker`, and Python checks there, and DELETE `/tmp/audit_v36_$$` before finishing!
- Keep your verdict and Why-Peel completely blinded: zero model/vendor/CLI/agent names.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/deliverable/`
- Report (cross-check claims against actual Lean & Python artifacts): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/OPUS56_V36_REPORT.md`

RUN ALL 7 GATES INDEPENDENTLY:
1. **Gate 1 — Manifest & Hygiene:**
   - Inside `/tmp/audit_v36_$$`, run `sha256sum -c --status SHA256SUMS` (verify exact file count, all OK).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, ELF binaries, weights, `/home/` host paths, internal tracking IDs (`OPUS56*`, `V36`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), agent/model/vendor names, or em dashes (`—`).
   - Confirm ZERO word-boundary `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide` in `.lean` files.
2. **Gate 2 — Clean Lean 4.37.1 Build (`Init`-only):**
   - Confirm `lean-toolchain` is `leanprover/lean4:v4.37.1` and `lakefile.toml` has ZERO external dependencies.
   - Run clean `lake build --wfail` in `/tmp/audit_v36_$$` -> must exit 0 with 0 warnings.
3. **Gate 3 — Independent `leanchecker --fresh` + Full `#print axioms` Audit:**
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v DiscreteHodgeExpanders` -> must exit 0.
   - Independently verify EVERY public theorem across all `.lean` modules has ZERO forbidden axioms (only standard Lean axioms or `[]`), and independently verify total public theorem count (`375`) and axiom-free count (`0`) against the report.
4. **Gate 4 — Independent 3-Mode Python Verifier + Mutation Suite + Zero-Shared-Code Spot Checks:**
   - AST-scan all `.py` files: confirm `0` bare `assert`s, `0` floats, safe stdlib-only imports, `0` shadowed nested loop vars!
   - Run `verify_independent.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) -> must exit 0 with byte-identical receipts and `0` `__pycache__` created.
   - Confirm all `43/43` mutation tests are rejected.
   - Run a small throwaway zero-shared-code Python check in `/tmp` (deleted afterward) independently verifying:
     (a) Petersen graph eigenvalues `{3^1, 1^5, (-2)^4}`, `λ^2 = 4 <= 8`, girth 5, Hoffman bound `α = 4`, cut ratio `1/3`;
     (b) 3-regular two-bridge dumbbell (`n=8`): `λ^2 = 5 <= 8` (Ramanujan!), gap `3 - sqrt(5)` rational criterion, cut ratio `1/6`;
     (c) Unbalanced Wheatstone conductance `(4+3c)/(3+2c)` monotonically increasing from `4/3` toward `3/2`, vs nonlinear Braess routing latency `83 -> 92`;
     (d) Sharp contraction threshold `η <= 2/(λ_2 + λ_max)` and strict decrease `η < 2/λ_max`.
5. **Gate 5 — Static Security / CodeQL Hygiene:**
   - Verify no `shell=True`, `pickle`, `eval`, `exec`, `yaml.load`, shadowed nested loop vars, bare `except`, or unsafe temp-file usage.
6. **Gate 6 — Mandatory `apros` Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on BOTH `README.md` and `FINDINGS.md` -> must report `0 failure(s), 0 warning(s)`.
7. **Gate 7 — SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/SOP27_WHY_PEEL_OPUS56_V36.md` (`<= 80` lines):
     - Strip labels (`Stage A -> B`) to the bare operators unifying simplicial Hodge–Helmholtz ($C^1 = \operatorname{im} d_0 \oplus \ker L_1 \oplus \operatorname{im} d_1^\top$), Kirchhoff equilibrium/Rayleigh monotonicity vs nonlinear Braess failure, Expander Mixing + Hoffman + Cheeger + Ramanujan separation (`λ^2 = 5 <= 8` on the 2-bridge bottleneck!), and optimal step-size `η <= 2/(λ_2 + λ_max)` consensus latency.
     - Peel layer-by-layer to certified mathematical bedrock (passing T1–T4 sieve!) and highlight the sharpest surprise (the 2-bridge bottleneck graph IS Ramanujan yet has 2× worse cut ratio `1/6` vs Petersen `1/3` — proving Ramanujan `λ^2 <= 4(d-1)` does NOT forbid finite-`n` bottlenecks without gap/cut separation!).
     - Propose 2 concrete next-wave formalization unlocks (e.g., hard Cheeger inequality $\lambda_2 \le 2d\phi$ & exact discrete Moser/sweep-cut certificate in Lean, or higher-dimensional expanders / Garland's method on simplicial complexes!).

OUTPUTS (write cleanly and delete `/tmp/audit_v36_$$`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/SOP27_WHY_PEEL_OPUS56_V36.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/AUDIT_FLASH_OPUS56_V36_VERDICT.md` (`<= 45` lines, containing 7-gate table, exact independent counts, any blockers `R1..Rn` or `None`, and final line `VERDICT: PASS` / `VERDICT: CONDITIONAL_PASS` / `VERDICT: FAIL`).
