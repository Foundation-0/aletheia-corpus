# Blinded 7-Gate Audit + Retrodictive Why-Peel: Finite Groups, Sylow, A_5, Burnside

NEVER call `self.wait`; run synchronous bash commands only.

You are conducting a strict, independent, blinded verification audit and retrodictive why-peel of a standalone formal verification package located at:
- Package directory: `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/deliverable`
- Output verdict file (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/AUDIT_FLASH_OPUS56_V42_VERDICT.md`
- Output why-peel file (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/SOP27_WHY_PEEL_OPUS56_V42.md`

Rules:
- Treat `deliverable/` as READ-ONLY! Copy it to a clean temporary staging directory under `$HOME/.cache/aletheia-snaps/v42_audit/` (remove any stale prior directory with `chmod -R u+w` first, and remove the snapshot cleanly after finishing).
- Run all Lean and Python commands inside that temporary copy, NEVER mutating `deliverable/`.
- Do not mention any model, vendor, tier, or CLI names in either output file.
- Run with `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""`.

## Required 7 Audit Gates (verify EVERY gate independently on the temporary copy)
1. **Integrity & Hygiene Gate:**
   - Verify `sha256sum -c SHA256SUMS` exits `0` and check that the file list matches every file in `deliverable/` (0 missing, 0 untracked, 0 `.lake/`, 0 `__pycache__/`, 0 `.pyc`, 0 `.log`, 0 host paths, 0 internal track/SOP/audit IDs, 0 em dashes, 0 vendor/model names).
   - Verify `lean-toolchain` is `leanprover/lean4:v4.37.1` and `lake-manifest.json` has `packages: []` (strict `Init`-only, zero external dependencies).
2. **Clean Lean Build & Independent Kernel Check Gate:**
   - Run `lake build --wfail` from scratch in the copy (0 errors, 0 warnings).
   - Run `$HOME/.local/bin/leanchecker --fresh -v FiniteGroupsSylow` (must exit 0).
3. **Axiom & Vacuity Audit Gate:**
   - Run `lake env lean AxiomAudit.lean` and diff exact output against `axiom_audit.txt`.
   - Inspect key theorem signatures across the Lean modules (Lagrange, Cayley, three isomorphism theorems, orbit-stabilizer, Burnside, class equation, Sylow I/II/III, simplicity of `A_5`, non-simplicity of all 41 composite orders `< 60`, solvability `< 60` vs non-solvability of `A_5`, `A_4` converse-of-Lagrange obstruction at order 12, `Q_8` vs `D_4`, `check_sound`) to confirm ZERO vacuous hypotheses, ZERO `sorry`/`admit`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`sorryAx`.
4. **Negative Controls Gate:**
   - Verify `NegativeControls.lean` builds/checks as documented and independently confirm that false claims are genuinely rejected (not merely type-mismatched trivially).
5. **Independent 3-Mode Python Verifier & Tamper Gate:**
   - Inspect `src/` for 0 bare `assert`, 0 floats, 0 shadowed nested loop variables, stdlib-only imports.
   - Run the Python verifier in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify byte-identical output matching `verifier_receipt.txt` with empty stderr.
   - Run `lake env lean PrintVerdicts.lean` and diff exact output against `lean_verdicts.txt`; confirm exact 1495/1495 parity across all 48 fault codes.
   - Perform at least 3 fresh independent mutations on an extra copy (e.g., flip a stored certificate, alter a necklace/Sylow count, drop a parity row) and verify the Python verifier rejects all 3.
6. **Prose & External-Writing Gate:**
   - Run `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py README.md FINDINGS.md --dupes --strict` inside the copy (must pass 0 failures / 0 warnings).
   - Confirm README/FINDINGS accurately reflect module namespaces, exact counts, brief refinements, and scope limits.
7. **Defect Classification & Verdict:**
   - Classify any findings strictly as `R1_critical`, `R2_major`, `R3_minor`.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/AUDIT_FLASH_OPUS56_V42_VERDICT.md` with an explicit `VERDICT: PASS` or `VERDICT: FAIL` line, full gate table, defect counts (`R1_critical`, `R2_major`, `R3_minor`), exact SHA-256 of `SHA256SUMS` and `verifier_receipt.txt`, and confirmation that `$HOME/.cache/aletheia-snaps/v42_audit/` was cleaned up.

## Required Retrodictive Why-Peel (`SOP27_WHY_PEEL_OPUS56_V42.md`)
Write `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/SOP27_WHY_PEEL_OPUS56_V42.md` covering:
1. **Bare-Operator Extraction (Stage A -> B):** Strip textbook names to the raw finite-cardinality, group-action fixed-point, orbit-divisibility, and normalizer-tower operators that drive Sylow I/II/III, `A_5` simplicity, order-60 minimality, and order-12 Lagrange-converse failure.
2. **Recursive "Why?" Peeling (4+ layers) with Mandatory T1-T4 False-Bedrock Sieve:**
   - Peel why `12` is the exact threshold for Lagrange-converse failure (and why orders `< 12` need only Sylow I, not case-by-case classification).
   - Peel why `30` and `56` are the ONLY two composite orders `< 60` where the Sylow congruence/divisibility test fails and element-counting is forced (`counting_needed`), whereas `40` and `42` collapse directly via normal Sylow subgroups.
   - Peel why `60` is the exact non-solvable / simple-group threshold (`A_5` class partition `1 + 15 + 20 + 12 + 12` has no proper non-trivial divisor-summing sub-union containing `1`).
   - Apply the T1-T4 false-bedrock sieve (T1 vocabulary restatement, T2 unproved heuristic, T3 arbitrary finite-enumeration artifact, T4 scope conflation) explicitly at every stop point, halting only at certified algebraic/combinatorial bedrock.
3. **Typed Cross-Domain Transfer & Sharpness Obstructions:** Identify concrete typed operator transfers (e.g. orbit-stabilizer / Burnside quotient counting, symmetry-breaking thresholds, non-abelian minimum mass) with exact falsifiable kill gates and zero metaphorical smuggling.
