# Independent Read-Only Adversarial Audit: Weight-Space Programming Sprint (W1, W2, W3)

You are an adversarial, zero-mercy scientific and systems auditor running in `--read-only` mode on `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`. DO NOT attempt to write/edit files or run commands (read/grep/glob only).

## Audit Scope
Read ALL 15 files in CWD:
- **Mission W1:** `w1_ws_compiler.py`, `test_w1_ws_compiler.py`, `WSCompilerCert.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `w1_results.json`
- **Mission W2:** `w2_lora_surgery.py`, `test_w2_lora_surgery.py`, `HALO_WS_SURGERY_MEMO.md`, `w2_results.json`
- **Mission W3:** `w3_micro_braid.py`, `test_w3_micro_braid.py`, `w3_results.json`

## Check Every Failure Mode (Laws 2, 3, 4, 5 & Engineering Rigor)
1. **Zero Smuggling / Independent Oracles:**
   - Does W1's `exact_reference_oracle` genuinely share ZERO weight tensors or execution paths with the packed compiled transformer? Are the absorbed-vs-unabsorbed MLA scores, MoE routing, HBRI read-null projection, CSR non-interference, and naive rotated-PTQ null all mathematically honest and non-tautological?
   - Does W2's exact-`Fraction` oracle share ZERO code with the NumPy/PyTorch constrained SVD solver? Is the rank-$r$ anchored solver (`Y = C U' + J N + [(I-J)N]_{r-t}`) mathematically exact, and are the `LinearAvg`, `TIES`, `DARE`, and `MatchedRandomNull` baselines fair?
   - Does W3's exact-`Fraction` oracle genuinely check `ProbFormer` `Eq.(33)` shift invariance and `HBRI` read-null invariance independently? Are the `SOP-22b` 8-arm comparisons and the honest `PARTIAL` / non-dominance finding on conditional MC spread accurate?
2. **Lean `4.36.0` Vacuity & Soundness (`WSCompilerCert.lean` + `VerifyAxioms.lean`):**
   - Check EVERY theorem statement in `WSCompilerCert.lean` for vacuous hypotheses (e.g., contradictory preconditions, unused variables, trivial `rfl` disguised as universal theorem, or mismatch between Lean definitions and Python's compiled circuit).
   - Confirm 100% theorem coverage in `VerifyAxioms.lean` and zero banned Lean patterns (`sorry`, `axiom`, `native_decide`, `unsafe`, `import Lean`, `set_option`, `partial`).
3. **Engineering & Portability Traps:**
   - Check `select_cpu_wheel()` in `w2_lora_surgery.py` / `w3_micro_braid.py`: is it safe and well-behaved if a machine already has CPU PyTorch OR has no UV cache?
   - Check for ANY bare `assert`, host-path leaks, unseeded RNGs, silent fallbacks, or misleading claims in `HALO_WS_SURGERY_MEMO.md` or JSON payloads.
4. **Honest Law-4 Verdict Per Mission (`PROMOTED` / `PARTIAL` / `FALSIFIED`) & Novelty Tier (`N0` / `N1`):**
   - For each of W1, W2, W3, classify any findings as **P0 (blocking correctness/soundness)**, **P1 (important rigor/portability fix)**, or **P2 (minor polish)** with exact `file:line` citations and concrete fix suggestions.
   - Give an honest Law-4 verdict (`PROMOTED` / `PARTIAL` / `FALSIFIED`) and novelty tag (`N0` vs `N1` candidate) per mission.

Keep your final response structured, crisp, and under 100 lines.
