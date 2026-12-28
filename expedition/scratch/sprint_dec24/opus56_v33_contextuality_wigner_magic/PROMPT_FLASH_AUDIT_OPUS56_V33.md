You are an independent blinded auditor running a strict 7-gate verification + SOP-27 recursive Why-Peel on a pure-mathematics Lean 4.37.1 (`Init`-only) study before it is submitted to a public repository.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside `deliverable/`.
- To run Lean builds/checks without dirtying `deliverable/`, copy `deliverable/` to a temporary directory `/tmp/audit_v33_$$`, run all builds/checks there, and delete `/tmp/audit_v33_$$` before finishing!
- Keep your verdict completely blinded: zero model/vendor/CLI/agent names in the verdict or Why-Peel.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/deliverable/`
- Summary report (cross-check claims against actual Lean & Python artifacts): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/OPUS56_V33_REPORT.md`

RUN ALL 7 GATES INDEPENDENTLY:
1. **Gate 1 — Manifest & Hygiene:**
   - Inside temp copy, run `sha256sum -c --status SHA256SUMS` (verify `27/27` files match).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, ELF binaries, weights, `/home/` host paths, internal tracking IDs (`OPUS56*`, `V33`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), agent/model/vendor names, or em dashes (`—`) in deliverable markdown/source.
   - Check whether any word-boundary `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide`, or `noncomputable` abuse appears in `.lean` files.
2. **Gate 2 — Clean Lean 4.37.1 Build (`Init`-only):**
   - Confirm `lean-toolchain` is `leanprover/lean4:v4.37.1` and `lakefile.lean`/`lakefile.toml` has ZERO external dependencies (no Mathlib).
   - Run clean `lake build --wfail` inside temp copy -> must exit 0 with 0 warnings.
3. **Gate 3 — Independent `leanchecker --fresh` + Full `#print axioms` Audit:**
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v ContextualityWignerMagic` -> must exit 0.
   - Independently enumerate EVERY public `theorem`/`lemma` across all `.lean` modules and verify `#print axioms` reports ZERO forbidden axioms (only standard `{propext, Classical.choice, Quot.sound}` or empty `[]`), and independently verify total theorem count and axiom-free count against the report (`309` public theorems, `18` axiom-free).
4. **Gate 4 — Independent 3-Mode Python Exact Verifier + Mutation Suite + Zero-Shared-Code Spot Checks:**
   - AST-scan all `.py` files: confirm `0` bare `assert`s, `0` floats (exact rational/integer only), safe stdlib-only imports.
   - Run the Python verifier in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical receipts and `0` `__pycache__` created.
   - Run the mutation suite and confirm all `25/25` altered inputs are rejected.
   - Write a tiny independent throwaway Python script (in `/tmp`, deleted after) with ZERO shared code from `deliverable/` to independently re-verify:
     (a) `S^2 + T^2 = 8` for `T = A0(B0-B1) + A1(B0+B1)` vs `T^2 = S^2` for minus sign;
     (b) 5-to-1 threshold `7(1-2p)^2 = 3` -> bracket `(0.172673, 0.172674)`;
     (c) 15-to-1 palindromic reduction `v^3 + v^2 - 2v - 16 = 0` (`v = u + 1/u`) -> bracket `(0.141480292656, 0.141480292657)` and irrationality proof check;
     (d) 5-to-1 vs 15-to-1 crossing bracket `(0.118266, 0.118267)`;
     (e) Strange (`t >= 3/4`) vs Norrell (`t >= 3/5`) thresholds & shared norm `5/3`.
5. **Gate 5 — Static Security / CodeQL Hygiene:**
   - Verify no `shell=True`, `pickle`, `eval`, `exec`, `yaml.load`, bare `except`, or unsafe temp-file usage in scripts.
6. **Gate 6 — Mandatory `apros` Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on EVERY `.md` file inside `deliverable/` -> must report `0 failure(s), 0 warning(s)`.
7. **Gate 7 — SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/SOP27_WHY_PEEL_OPUS56_V33.md` (`<= 80` lines):
     - Strip labels (`Stage A -> B`) to the bare mathematical operators unifying the 4 pillars (cohomological obstruction over $\mathbb{F}_2$, non-commutative sum-of-squares rigidity $S^2+T^2=8$, discrete phase-space negativity / polytope membership over $\mathbb{Q}[\omega]$, and palindromic rational dynamics / Galois irreducibility of thresholds).
     - Peel layer-by-layer with "Why?" down to certified algebraic/topological bedrock (passing T1–T4 sieve: stop at proven theorems/obstructions, zero metaphysics).
     - Identify exact honest gaps/limits (forward-only Hudson, Clifford-inequivalent state crossover, physical-circuit reduction outside Lean) and 2 concrete next-wave formalization unlocks (e.g., full converse Hudson in `d=3` via exact convex-hull / Farkas duality in Lean, or MacWilliams/Fredholm bridge into CSS/hypergraph-product LDPC threshold proofs).

OUTPUTS (write both cleanly and delete `/tmp/audit_v33_$$`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/SOP27_WHY_PEEL_OPUS56_V33.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/AUDIT_FLASH_OPUS56_V33_VERDICT.md` (`<= 45` lines, containing the 7-gate table, exact independent counts, any blockers `R1..Rn` or `None`, and final line `VERDICT: PASS` / `VERDICT: CONDITIONAL_PASS` / `VERDICT: FAIL`).
