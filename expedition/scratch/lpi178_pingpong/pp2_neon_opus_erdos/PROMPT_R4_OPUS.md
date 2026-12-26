# Round 4 Adversarial Mathematical & Formalization Audit — Erdős Problem #811

You are acting as an **independent adversarial auditor** performing Round 4 of a pure-mathematics verification workflow on a Lean 4.36.0 + exact-arithmetic Python formalization of **Erdős Problem #811 (the Axenovich–Clemen Conjecture)** (`FormalConjectures/ErdosProblems/811.lean :: erdos_811.variants.cliques_conjecture`).

**Scope:** Pure mathematics and formal verification ONLY. Be ruthless: assume there could be a hidden flaw, weakened definition, mismatched quantifier, off-by-one bug, vacuous predicate, unsound certificate assumption, missing symmetry case, floating-point contamination, prior-art inaccuracy, or hygiene leak — and actively try to break the proof.

## Artifacts Under Audit

1. **Staged study directory (DO NOT modify git state or push anything):**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp2_neon_opus_erdos/studies/erdos-811-rainbow-cliques-conjecture/`
   Files:
   - `Erdos811CertCore.lean` (Pure-`Init` Lean 4.36.0 kernel certificates for $q \in \{4, 5, 8, 9\}$)
   - `Erdos811TrigFree.lean` (trigonometry-free SOS polynomial identities & cleared-denominator thresholds)
   - `Erdos811Blowup.lean` (verbatim definitions + lexicographic power blow-up)
   - `Erdos811OddSum.lean` (odd-$m$ 1-layer cyclic sum colouring + 3-AP excess count + strengthened Axenovich–Clemen)
   - `Erdos811EvenTwoLayer.lean` (even-$m$ 2-layer sum colouring + exact convolution + antipodal bound + DFT + unified Fourier obstruction)
   - `Erdos811FiniteCases.lean` (`checkCert` soundness + $K_4/K_5$ witnesses + $K_8/K_9$ symmetry reduction)
   - `Erdos811CliquesConjecture.lean` (master case split settling `erdos_811_variants_cliques_conjecture` for all $q \ge 4$)
   - `CheckAxioms.lean`
   - `verify_erdos811.py`
   - `README.md`, `manifest.json`, `lakefile.toml`, `lean-toolchain`, `.gitignore`
2. **Reference FormalConjectures files (compare verbatim!):**
   - Find `FormalConjectures/ErdosProblems/811.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean` under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (or read `ROUND1_NEON.md` / `ROUND3_NEON.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/`).
3. **Build environment for independent Lean 4.36.0 replay:**
   - Toolchain: `export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0`
   - Prebuilt Mathlib v4.36.0 cache: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (`BASE_LP=$(lake --dir "$REPO" env sh -c 'echo "$LEAN_PATH"')`)
   - Already-compiled `.olean`s from Round 3: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/build_r3`
   - Standalone kernel checker: `$HOME/.local/bin/leanchecker`
   - Please put any temporary scratch compilation / probe files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/work/r4/` (NEVER touch the staged git repo!).

## Mandatory Audit Checklist (Execute All 7 Independently)

1. **Verbatim Statement Fidelity & Non-Vacuity Check:**
   - Compare `IsRainbow`, `IsBalanced`, `HasRainbowProperty`, and every `erdos_811_variants_*` theorem in `Erdos811Blowup.lean`, `Erdos811OddSum.lean`, `Erdos811FiniteCases.lean`, `Erdos811CliquesConjecture.lean` line-by-line against `FormalConjectures/ErdosProblems/811.lean`.
   - Write and compile a small Lean 4.36.0 **non-vacuity sanity test** in `work/r4/SanityAudit.lean` importing `Erdos811CliquesConjecture` that proves:
     (a) `HasRainbowProperty` is NOT vacuously false on small cliques — explicitly construct a concrete balanced $3$-colouring of $K_4$ (`oddSumLab 3` transported to `Fin 4`) and prove it satisfies `IsBalanced` AND exhibits an explicit rainbow `K_3` copy (`∃ f : (⊤ : SimpleGraph (Fin 3)).Copy ⊤, IsRainbow f.toHom C`), proving our `IsBalanced` and `IsRainbow` definitions behave non-vacuously!
     (b) Confirm `erdos_811_variants_cliques_conjecture` instantiates cleanly at $q = 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 100$.
2. **Adversarial Audit of `Erdos811FiniteCases.lean` & `Erdos811CertCore.lean`:**
   - Scrutinize `checkCert_sound`, `checkEdges_sound`, `tryAdd_sound`, `addOne_sound`, `compatW_sound`, `testBit_clearBit`, and `twoLayer_noRainbow_of_rep_certs` for ANY possible soundness loophole, unused hypothesis, or mismatch between `Erdos811CertCore` definitions and the theorems proved in `Erdos811FiniteCases`.
   - Specifically verify the Round 3 fix on `hreps` (`orbMin d.val ≤ orbMin ((m - d.val) % m)`) and verify that `twoLayerSwap`, `twoLayerTrans`, `twoLayerScale`, `encV`, and `col2Layer_encV` leave no uncovered case for $q = 8$ and $q = 9$.
3. **Adversarial Audit of `Erdos811EvenTwoLayer.lean` & `Erdos811OddSum.lean`:**
   - Verify the sign conventions in `twoLayer_conv_and_antipodal`, `dft`, `dft_shift_sub`, `dft_shift_add`, `weighted_parseval_re`, `twoLayer_fourier_ineq`, `twoLayer_noRainbow_3a`, and `twoLayer_noRainbow_3b`, and verify `oddSumLab_noRainbowClique` + `axenovich_clemen_strengthened`.
4. **Independent Recompilation, Axiom Check, and `leanchecker` Replay:**
   - Recompile all 6 Mathlib-backed modules (`Erdos811TrigFree`, `Erdos811Blowup`, `Erdos811OddSum`, `Erdos811EvenTwoLayer`, `Erdos811FiniteCases`, `Erdos811CliquesConjecture`) into `work/r4/build/` with `-DwarningAsError=true` (you may copy or symlink `Erdos811CertCore.olean` from `build_r3/` after verifying its SHA-256 and checking `Erdos811CertCore.lean` with `leanchecker -v` — or recompile `Erdos811CertCore.lean` if time permits, noting it takes ~6 min).
   - Run `lean CheckAxioms.lean` and `$HOME/.local/bin/leanchecker -v` on `Erdos811CertCore` and `Erdos811CliquesConjecture`. Verify zero `sorry`, zero `native_decide`, zero `axiom`, zero `partial`.
5. **Independent 3× R4 Python Verification & AST Audit:**
   - Run `verify_erdos811.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirm byte-identical stdout and SHA-256, and run an AST scan confirming zero `Assert`, zero `float`, zero true-div.
   - Verify `manifest.json` SHA-256 entries actually match the files on disk!
6. **Prior-Art & Prose Honesty Audit (`README.md`):**
   - Check that Clemen–Wagner (2023) and Axenovich–Clemen (2024, Theorems 1.4 & 3.3) are credited accurately with zero overclaiming, and that our novel contributions ($q = 5$ first known construction, full even-$m$ resolution via two-layer sum colouring + trig-free Fourier obstruction, $q = 8, 9$ kernel-certified orbit reductions, strengthened $p^2 - 3p \ge \ell$ odd-$m$ threshold) are stated precisely.
7. **Git Hygiene & Leak Audit:**
   - Run `git status`, `git log -1 --format=fuller`, and a leak scan across the entire study directory confirming author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, zero `.olean`/`__pycache__`, zero personal paths, zero internal IDs, zero model/CLI/vendor names, zero `Co-Authored-By`, and zero unpushed commits pushed to remote.

## Deliverable

Write a thorough, candid adversarial audit report directly to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/ROUND4_OPUS.md`

Include:
- **Overall Verdict:** `PASS` / `PASS_WITH_MINOR_NOTES` / `FAIL`
- Item-by-item results for all 7 checks with exact command outputs, timings, SHA-256 hashes, and `SanityAudit.lean` result
- Any bugs, subtle gaps, or polish recommendations (with exact file paths & line numbers) so Round 4 fixes (if any) can be applied cleanly.
