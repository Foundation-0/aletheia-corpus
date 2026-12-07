I've completed a full read of all study files and cross-checked every quantitative claim against the upstream telemetry. Here is my adversarial audit.

## 1. Coverage Ledger

**Study files (all read, `<=450`L slices):**
- `r1/README.md` (1–22), `r1/STAGE1_REPORT.md` (1–25), `r1/SHA256SUMS` (1–12)
- `r1/lean/lean-toolchain` (1), `lakefile.toml` (1–8), `lake-manifest.json` (1–4), `VerifyAxioms.lean` (1–118)
- `r1/lean/NumericNexus.lean` (1–420, 421–840, 841–1260, 1261–1680, 1681–2056)
- `r1/oracle.py` (1–350, 351–678), `r1/nexus_miner.py` (1–340, 341–647), `r1/test_nexus.py` (1–308)
- `r1/data/wc_spec_r05_telemetry.json` (1–250, 251–494), `r1/STAGE1_VERDICT.json` (1–410, 411–815)

**Upstream read-only (targeted reads + greps):**
- `upstream_ro/wc_opti_round5_modal_raw.json` (1–120, 200–409, 16921–16965, 18215–18254; structure/count greps)
- `upstream_ro/wc_spec_r05_results.json` (1560–1619; value greps)
- `upstream_ro/transverse_interp_verdict.json` (19100–19169, 19350–19404; value greps)
- `upstream_ro/hy4_arm_b_results.json` (grep full), `sinkhorn_STAGE1_VERDICT.json`, `silver_STAGE1_VERDICT.json` (grep)

## 2. H1–H4 & Lean Adversarial Assessment

**Lean soundness / non-vacuity / universality — PASS.** Full banned-token grep across `r1/lean/` finds only two comment mentions of "Classical.choice" (`NumericNexus.lean:3,163`); zero `sorry/admit/axiom/opaque/native_decide/implemented_by/unsafe/ofReduceBool/trustCompiler/Classical.choice` usage. `lake-manifest.json` has `packages: []`, toolchain `v4.36.0`. Exactly **116 public theorems ↔ 116 `#print axioms`** (3 `private theorem`s correctly excluded). H1: `variational_minimax_pq_int{,_strict,_attained,_eq_iff}` (L566–698) and `moment_power_ineq_pq`/`multichannel_gauge_optimality_pq` (L1040/1096) are genuine inductive proofs for arbitrary `p,q≥1` and nonempty positive lists; `gauge_invariance_conservation_pq` (L1131) proves `2·α−β=1`; `multichannel_gauge_attained_uniform` (L1104) is a real uniform-channel algebraic identity (equality, not vacuous). H2: `signal_fraction_*` (L1229/1240), `stage_b_ratio_scale_invariance` (L1275), `isCoherentEmergence` (L1282) all sound; the concrete `coherent_emergence_accepts_gemma31b_step80_to_119_l55` (L1329) is explicitly an instance and uses **exactly the same constants as `oracle.py`** (alignMin=7/10, rhoMax=618/1000, entMin=5/100, tau=5). H3: `tmSum_monomial_zero` (L1809), `tmSum_poly_zero` (L1859), `tmSum_monomial_exact_boundary` (L1876), `tmSum_monomial_boundary_nonzero` (L1918), palindrome/anti-palindrome (L2014/2027) are genuine induction over arbitrary `k,d,x` (not finite unrolling/`decide`); popcount fuel (`popcountAux_eq_of_ge` L1469, `popcount_add_pow2` L1494, `popcount_complement` L1990) and `tmSum_eq_explicit` (L1535) are correct.

**H1 189-cell R05 — PASS (data genuine).** `mine_h1_wc_opti_live` iterates `sorted(data["arm_a"]["models"])` unconditionally: upstream confirms exactly `qwen3_14b`/`gemma4_26b_a4b`/`gemma4_31b` (L63/4328/8593), `projection_count:21` each, 63 `sigma_cv` occurrences → 189 cells; all operator keys (`id`,`s14_u64`,`s12_u64`,`d_star_u64`,`d_star_id`,`d_star_had163`) and quantizer keys exist. `arm_c` values (ABBABAAB, moments, geomean 3.1712/1.3884) match the verdict verbatim. INT4_g64 slope 0.252068/r=0.731624/p=0.000999 are deterministic computed values.

**H2 31B L15..L55 + grokking — PASS (data genuine).** Every exact rational in `oracle.py:verify_h2_gemma31b_exact_layers` (L303–308) matches `wc_spec_r05_telemetry.json` and `wc_spec_r05_results.json` bit-for-bit (lambda_max step80/119, lambda_plus, overlap 0.9996–0.9999, signal_fraction, rho_hat 0.42174, CISPO 0.17625, val 5→10/30). Grokking 4/4 `summary_2b…random_label.fourier_top5_frac` values (grok>0, ctrl<0) and hy4 (200/0/1.0) all match. Paradox/condensing split (4/1) follows directly from the data.

**H3 Thue-Morse — PASS.** Residuals −1, +4, −48, +1536, −122880, +23592960 match `(−1)^k k! 2^{k(k−1)/2}` exactly; Lean proof is a genuine all-`k` induction.

**H4 anti-numerology + R5 + hygiene — PASS.** Oracle is zero-float/zero-Div/zero-assert (visually confirmed; strict `type(x) is` guards reject `bool`-as-`int`). `exact_cf_convergents` and `exact_lll_q` are correct exact-Q (LLL finds `[-36,37,0]`). 3/3 numerology controls fairly falsified; 2/2 positive controls genuinely zero-residual. R5 16/16 killed with matching codes. `test_nexus.py` exercises boundaries with zero self-throws.

## 3. Findings

**P0 = 0, P1 = 0.**

**P2 (hardening/documentation, none affect soundness or kill gates):**

1. `nexus_miner.py:317-336` — AST scanner misses `ast.AugAssign` (`/=`, `**=`), `from math import sqrt`/`import math as m` aliasing, and `complex` literals (`1j`). Oracle is actually clean; scanner is just under-specified.
2. `nexus_miner.py:383-385` — static Lean banned-token list is only 6 tokens (`import Mathlib/Lean, sorry, native_decide, grind, axiom`), omitting `admit/opaque/implemented_by/unsafe/ofReduceBool/trustCompiler/Classical.choice`. My independent full-list grep found zero hits, but the scanner advertises less than it checks.
3. `nexus_miner.py:53-62` — `parse_constant` doesn't catch numeric overflow/underflow: Python `json.loads` silently yields `inf` for `1e999` and `0.0` for `1e-999`; `-0.0` also passes. Suggest post-parse finiteness scan.
4. `nexus_miner.py:613-616` — `--emit` uses plain `write_bytes` (non-atomic, symlink-followable); no `O_NOFOLLOW` temp + `os.replace`.
5. `oracle.py:493-496` — `gs()` divides by `nsq[j]`; a dependent/zero basis row → `Fraction(den,0)` (ZeroDivisionError). `nearest_int` (L499-500) rounds negative half-integers toward zero (still within LLL's ½ bound, so not a correctness break).
6. `oracle.py:605-606` — `fp32_31712x_vs_pi_sqrt10` control is assertion-only (`resid=None`, `null=1/1`); the BF16-break (1.3884x) evidence is not computed in-oracle.
7. `nexus_miner.py:156-174` / verdict L598 — the 63-point slope regression pools 3 model families (pseudoreplication; perm p likely anti-conservative). "slope 0.252068 ≈ 0.25" is narrative with r=0.73 and no CI; kill gate only needs p≤0.01 and the 27/27 + 189/189 counts are independent of it.
8. `oracle.py:319` vs report — gate `align_min=7/10`, but report says "overlap ≥ 0.9996" (that's the observed min, not the threshold). Conflates threshold with observation.
9. `r1/data/wc_spec_r05_telemetry.json:488-493` vs `wc_spec_r05_results.json:1590` — telemetry labels the 10/30 record "step119"; upstream labels it `val_step120` (checkpoints top out at 119, selected sft_step120). Values match; label only.
10. `STAGE1_REPORT.md` H3 vs `wc_opti_round5_modal_raw.json:18236` — the "3.1712x combined structural+fusion geomean speedup" is framed as a positive H3 highlight, yet the upstream's own gate `G6_thue_morse_fused_speedup` is `FALSIFIED` (and the same 3.1712x is the H4 anti-numerology target). Real number, inconsistent framing.
11. `nexus_miner.py:413` — `R5-13_h3_tm3_swap_fails_deg2` actually fails at degree 0 (sign sum = −2), not degree 2; error code is still correct, name is inaccurate.
12. `oracle.py:596` — LCG null grid is quantized (100000 distinct values, step 3/500000, upper bound 0.799994 not 4/5). Doesn't invalidate the 582/1000 result.

**Not verifiable read-only:** SHA-256 values in `SHA256SUMS`/verdict (no shell allowed); the `#print axioms` output and `leanchecker --fresh` result (passive print, enforced only by the documented external CLI gate `nexus_miner.py:500-506`).

`VERDICT: PASS` `COUNTS: P0=0 P1=0 P2=12`
