You are an independent blinded auditor running a strict 7-gate verification + SOP-27 recursive Why-Peel on a massive 928-theorem pure-mathematics Lean 4.37.1 (`Init`-only) study (`CodingHomology`) before it is submitted to `[REDACTED_SECRET:private_org_ref]`.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside `deliverable/`.
- Copy `deliverable/` to `/tmp/audit_v35_$$`, run all Lean builds, `leanchecker`, and Python checks there, and DELETE `/tmp/audit_v35_$$` before finishing!
- Keep your verdict and Why-Peel completely blinded: zero model/vendor/CLI/agent names.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable/`
- Receipt (cross-check claims against actual Lean & Python artifacts): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/OPUS_V21_RECEIPT.md`

RUN ALL 7 GATES INDEPENDENTLY:
1. **Gate 1 — Manifest & Hygiene:**
   - Inside `/tmp/audit_v35_$$`, run `sha256sum -c --status SHA256SUMS` (verify exact file count, all OK).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, ELF binaries, weights, `/home/` host paths, internal tracking IDs (`OPUS56*`, `V21`, `V20`, `V35`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), agent/model/vendor names, or em dashes (`—`).
   - Confirm ZERO word-boundary `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide` in `.lean` files (ignoring prose comments only after verifying AST/regex).
2. **Gate 2 — Clean Lean 4.37.1 Build (`Init`-only):**
   - Confirm `lean/lean-toolchain` is `leanprover/lean4:v4.37.1` and `lean/lakefile.lean` has ZERO external dependencies.
   - Run clean `lake build --wfail` in `/tmp/audit_v35_$$/lean` -> must exit 0 with 0 warnings.
3. **Gate 3 — Independent `leanchecker --fresh` + Full `#print axioms` Audit:**
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v CodingHomology` -> must exit 0.
   - Independently audit `#print axioms` across all 37 modules confirming `928` public theorems (`617` theory + `311` certificate verdicts), `15` axiom-free, and `0` forbidden axioms!
4. **Gate 4 — Independent 3-Mode Python Verifier + `1,200` Lean==Python Parity + Zero-Shared-Code Spot Checks:**
   - AST-scan all `.py` files: confirm `0` bare `assert`s, `0` floats, safe stdlib-only imports, `0` genuine shadowed nested loop vars!
   - Run the Python verifier in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) -> must exit 0 with byte-identical receipts and `0` `__pycache__` created.
   - Confirm `1,200/1,200` random mutation Lean==Python verdict parity (including fault ordering) and stored certificate counts (`134` accepted, `108` rejected, `77` refused).
   - Run a small zero-shared-code check in `/tmp` (deleted afterward) verifying:
     (a) `[7,4,3]` Hamming vs `[7,3,4]` Simplex MacWilliams weight enumerators (`1 + 7x^3 + 7x^4 + x^7` <-> `1 + 7x^4`);
     (b) Binary `[4,2,3]` MDS impossibility and `U_{2,4}` non-binary / ternary representability;
     (c) Fano `F_7` binary-only (`det = 2 = 0 mod 2`, `!= 0` over `F_3, Q`) vs non-Fano `F_7^-` (`det = 2` non-singular over `F_3, Q`, non-binary) + Tutte's equality `regular = binary ∩ ternary`;
     (d) Tillich-Zemor hypergraph product `H_X H_Z^T = 0` on a nontrivial `(H_1, H_2)` pair & Toric `L=2,3` (`[[8,2,2]]`, `[[18,2,3]]`, `k=2`).
5. **Gate 5 — Static Security / CodeQL Hygiene:**
   - Verify no `shell=True`, `pickle`, `eval`, `exec`, `yaml.load`, shadowed nested loop vars, bare `except`, or unsafe temp-file usage.
6. **Gate 6 — Mandatory `apros` Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on EVERY `.md` file (`README.md`, `FINDINGS.md`, `REPORT.md`) -> all MUST report `0 failure(s), 0 warning(s)`.
7. **Gate 7 — SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/SOP27_WHY_PEEL_OPUS56_V35_V21.md` (`<= 80` lines):
     - Strip labels (`Stage A -> B`) to the bare operators unifying MacWilliams Fourier duality, classical sphere-packing/Plotkin/GV bounds, $\mathbb{F}_2$ CSS chain-complex homology + Tillich–Zémor Künneth products, Tanner 4-cycle trapping sets, and Fano/non-Fano/$U_{2,4}$ characteristic-2 determinant obstructions (including Tutte's `regular = binary ∩ ternary` correction!).
     - Peel layer-by-layer to certified mathematical bedrock (passing T1–T4 sieve!) and highlight the direct structural bridge between Fano `det = 2` unimodular lifting obstruction and our `Witt-carry` mod-$p^2$ tensor lifting obstruction!
     - Propose 2 concrete next-wave formalization unlocks (e.g., full Tutte excluded-minor theorem certificate for finite matroids or lifted-product / balanced-product LDPC chain complexes!).

OUTPUTS (write cleanly and delete `/tmp/audit_v35_$$`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/SOP27_WHY_PEEL_OPUS56_V35_V21.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/AUDIT_FLASH_OPUS56_V35_V21_VERDICT.md` (`<= 45` lines, containing 7-gate table, exact independent counts, any blockers `R1..Rn` or `None`, and final line `VERDICT: PASS` / `VERDICT: CONDITIONAL_PASS` / `VERDICT: FAIL`).
