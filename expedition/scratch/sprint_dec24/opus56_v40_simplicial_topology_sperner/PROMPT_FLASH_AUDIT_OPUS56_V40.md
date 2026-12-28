You are an independent blinded mathematical and software auditor. Do NOT speculate about author identity.

EXECUTION RULE (CRITICAL — READ FIRST):
- NEVER call `self.wait` or sleep/poll background processes!
- Run EVERY verification command synchronously inside consolidated bash commands (`&&` / `;`), completing cleanly in ~3–5 minutes!
- NEVER write `.lake/` or `__pycache__/` inside the source deliverable directory! Copy the deliverable to `/tmp/audit_v40_sandbox` (`cp -a`) for all builds and test runs, and delete `/tmp/audit_v40_sandbox` before finishing.

TARGET DELIVERABLE TO AUDIT (READ-ONLY SOURCE):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/deliverable/`

PRIMARY OUTPUTS TO WRITE:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/AUDIT_FLASH_OPUS56_V40_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/SOP27_WHY_PEEL_OPUS56_V40.md`

PERFORM ALL 7 BLINDED AUDIT GATES RIGOROUSLY:
1. **Gate 1 (Manifest, Cleanliness & `apros`):**
   - In source deliverable, verify `sha256sum -c SHA256SUMS` (must be `46/46 OK`).
   - Verify ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log` in `SHA256SUMS`, ZERO `/home/` host paths, ZERO internal IDs (`OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO model/vendor names, ZERO secrets.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md FINDINGS.md --dupes --strict` and confirm `0/0`.

2. **Gate 2 (Lean 4.37.1 Clean Rebuild & Independent Kernel Check in `/tmp/audit_v40_sandbox/lean`):**
   - Verify `lean/lean-toolchain` is `leanprover/lean4:v4.37.1` and `lakefile.toml`/`lake-manifest.json` have ZERO external dependencies (`Init`-only library).
   - Scan `SimplicialTopology.lean` and `SimplicialTopology/*.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern` -> must be 0.
   - Run `lake build --wfail` (0 warnings, exit 0) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v SimplicialTopology` (exit 0).
   - Run `lake env lean PrintAxioms.lean` and confirm `624` public theorems, `0` forbidden axioms across all constants (matching `data/lean_axioms_receipt.txt`).

3. **Gate 3 (Independent 3-Mode Python Execution, Lean Verdict Parity & CodeQL Hygiene in `/tmp/audit_v40_sandbox`):**
   - Run `src/verify.py` in all 3 modes (`PYTHONDONTWRITEBYTECODE=1`):
     * `python3 -I -B src/verify.py`
     * `python3 -I -O -B src/verify.py`
     * `python3 -I -B -W error src/verify.py`
     Verify exit code 0, byte-identical SHA-256 across all 3 modes (`c7c66e06...` claimed), `1,338/1,338` Lean==Python verdict & fault-code parity (`138` stored + `1,200` random mutants), and `6/6` tampered package rejections.
   - Run `lake env lean PrintVerdicts.lean` and verify Lean kernel output matches `data/lean_verdicts.txt` and Python.
   - AST scan of `src/verify.py` and `src/generate.py`: 0 bare `assert`s, 0 float literals, 0 shadowed nested loop variables (CodeQL), stdlib-only imports.

4. **Gate 4 (Zero-Shared-Code Independent Mathematical Spot-Checks & Non-Vacuity):**
   - Write a short throwaway script `/tmp/audit_v40_zsc.py` (delete afterward) to verify from first principles (exact integer/Smith Normal Form & mod-2 ranks over the actual triangulations in `data/certificates.json` or `lean/`):
     * `∂_1 ∘ ∂_2 = 0` over $\mathbb{Z}$ on the triangulations of $S^2$, 7-vertex $T^2$, 6-vertex $\mathbb{R}P^2$, and Klein bottle $K^2$,
     * Exact Euler characteristic $\chi = V - E + F$: $S^2 \mapsto 2$, $T^2 \mapsto 0$, $\mathbb{R}P^2 \mapsto 1$, $K^2 \mapsto 0$,
     * Exact $\mathbb{Z}$ vs $\mathbb{F}_2$ homology separation: $T^2$ and $K^2$ have IDENTICAL $\mathbb{F}_2$ Betti numbers `(1, 2, 1)` yet DIFFER over $\mathbb{Z}$ ($H_1(T^2; \mathbb{Z}) = \mathbb{Z}^2$ torsion-free, $H_1(K^2; \mathbb{Z}) = \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$ with $\mathbb{Z}/2$ torsion; $\mathbb{R}P^2$ has $H_1(\mathbb{R}P^2; \mathbb{Z}) = \mathbb{Z}/2\mathbb{Z}$, $H_2 = 0$),
     * `K_5` (`V=5, E=10 > 3V-6=9`) and `K_{3,3}` (`V=6, E=9 > 2V-4=8`, triangle-free) violate planar edge bounds!
   - Inspect Lean theorem statements in `lean/SimplicialTopology/` to confirm NON-VACUITY and genuine generality:
     * `∂∂ = 0` over arbitrary commutative ring; Euler–Poincaré over arbitrary field; edge cut, stellar split & Pachner flip on complexes,
     * 1D & 2D Sperner's Lemma, no retraction, discrete & approximate Brouwer on `T_N` for ALL `N`,
     * Closed connected surface Betti numbers & `H_1` torsion (`Z/2` or none) + disconnected counterexample `cycle_without_orientation` (`S^2 ⊔ RP^2`),
     * Hereditary MacLane planarity, `3V-6`, `2V-4`, degree `≤ 5`, 6-coloring, `K_5`/`K_{3,3}` non-planar & critical,
     * `check_sound` and `parity` kernel theorem.

5. **Gate 5 (Negative Controls):**
   - Confirm the `6/6` false Lean claims are genuinely refused and `6/6` tampered packages fail cleanly in Python.

6. **Gate 6 (`SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/SOP27_WHY_PEEL_OPUS56_V40.md`:
   - Stage A->B bare-operator extraction (strip topology labels -> nilpotent graded operator `∂² = 0` and alternating rank trace invariance `χ = ∑(-1)^k dim C_k = ∑(-1)^k dim H_k`, mod-2 parity involution counting on boundary edges [Sperner/Brouwer], `Z`-vs-`F_2` universal-coefficient torsion obstruction separating orientable vs non-orientable `2`-pseudomanifolds [$T^2$ vs $K^2$], and hereditary cycle-space `2`-overlap constraint [MacLane]).
   - Future-Back Inversion (from an exact algebraic-obstruction perspective, what naive continuous-embedding assumptions about Brouwer, surfaces, and planarity look brittle?).
   - 5-Layer Recursive "Why?" peel down to certified algebraic/combinatorial bedrock (with explicit T1–T4 false-bedrock sieve check) — WHY does `T^2` vs `K^2` vanish mod 2 yet split cleanly over `Z` (`2`-torsion from orientation-reversing loop), WHY does disconnected `S^2 ⊔ RP^2` break `"nonzero Z-2-cycle iff orientable"`, WHY does single-graph Euler `V - E + F = 2` fail to imply 6-coloring without heredity (MacLane!), and which bare-form operator transfers across our pillars PASS vs FAIL!

7. **Gate 7 (Teardown & Final Verdict):**
   - Delete `/tmp/audit_v40_sandbox` and `/tmp/audit_v40_zsc.py`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/AUDIT_FLASH_OPUS56_V40_VERDICT.md` with clear top-line `VERDICT: PASS` or `VERDICT: FAIL`, defect counts (`R1_critical`, `R2_major`, `R3_minor`), exact command receipts, SHA-256 digests, and ZSC results.
