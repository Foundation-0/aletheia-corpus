# Blinded External Audit Critiques: Wave-A Reality Operators (`RP-1..RP-7`, R1)

- **Audit Round:** Wave-A Reality Operators R1 (`$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/reality_a_r1_audit/snap/` (`3` read-only files `0444`/`0555`: `REALITY_PATTERNS_FRONTIER_DEC05.md` `cc234099`, `verify_reality_patterns_dec05.py` `258d9e7c`, `CARDS_REALITY_FRONTIER_CANDIDATES.json` `5e72e389`; clean-prompt isolated, deleted post-verdict `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`--timeout 480`, `rc=0`, `278.7s`, `11,012 B` log -> `REVISE` `P0=1 | P1=9 | P2=8`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`--read-only --thinking low --enabled-tools read_file --timeout 360`, `rc=0`, `60.7s`, `9` RO `read_file` tool calls, `161,490 B` JSON log -> `REVISE` `P0=0 | P1=2 | P2=6`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

~~~~text
Read all three files in full (138 + 396 + 1,412 lines). No shell, no writes; numbers below were re-derived by hand/algebra from the source.

Verdict: REVISE
Severity Counts: P0: 1 | P1: 9 | P2: 8

Per-Pattern Matrix (RP-1..RP-7)
  RP-1  ISSUE — eq. null 1:100 at m=1,2 is a genuine detailed-balance construction; driven m=2 8198.76x and TUR 2.1972/2.5947 are real (σ via artanh under-bound, PY:347-362), but the spanning-tree sum is wrong (PY:328-330); N0 (Hopfield/Ninio + Barato–Seifert), one f=100,m=2 point sold as η0^(m+1).
  RP-2  ISSUE — D4 5-design vs 600-cell 11-design and 49/40000 defect reproduce for the single tested direction; the "240 E8 roots / [120,120]" split is a tautology (PY:576-590); PROVED_LEAN tag is false; N0.
  RP-3  ISSUE — δ=0/1, WR/mass flags, c*=(4/9,4/9,1/9) with f(c*)=0, and 30.33x Euler-step L2 decay are real; V(x) is never evaluated, c* is hand-plugged, uniqueness untested; N0.
  RP-4  ISSUE — index 1, 65536:1/1:65536/1:1 and the 18:1 truss nullspace are exact arithmetic, but there is no k-space, no det R(k), no winding, no self-stress and no Sherman–Morrison; "symmetric Laplacian" is t1=−1; N0.
  RP-5  ISSUE — 6x12 F2 criterion is sound, 20/20 vs 0/20 and 305/323 (36,600/38,760) are exact; but the "hyperbolic {5,4}" is a 6-tensor radial tree and recovery is a ≥3-of-4 threshold count, not stabilizer pushing; N0.
  RP-6  PASS — 54.31x confirmed analytically (peak e^-2·401≈54.3 at t≈10; 40 Cayley steps dt=1/2 give 54.31), null is normal and monotone (1:1), Petermann K=1/(1−α²) verified from eigenvectors, K(0.99)=50.25; N0.
  RP-7  ISSUE — 46,189 range, 16,796 cliff, 900/900 and 144-bit/139-bit all reproduce; 900 is a 50-position sample called "exhaustive/arbitrary", decoder has a silent-aliasing early return; N0.

Findings

P0
1. CARDS:73 `evidence_tag: "PROVED_LEAN"` (RP-2), with `status: "VERIFIED"` at CARDS:118. No Lean artifact exists anywhere: PY is pure Python, and DOC:63 states the only Lean repo carries TUR as an unproved hypothesis ("0 jump-process proofs in Mathlib/Physlib"). This is a fabricated evidence tier. Fix: replace with the true class (EXACT_Q_PY_STAGE1) and drop "VERIFIED" until the E8 split and hardware LUT (CARDS:102-107) exist.

P1
1. RP-2 E8 split is unfalsifiable. PY:576-589 sets `shell_1 = len(h4_120)` (=120 by PY:510) and counts `q_e8_val = 2*n_par.a + 2*n_par.b` (PY:586), which equals 2 identically because n_par=τ^-2=(3−√5)/2 for every v. `ERR_E8_240_ICOSIAN_SHELL_SPLIT` (PY:589) can never fire. No E8 root system, no closure under addition, no bijection, no lattice/unimodularity check. Fix: construct the 240 standard E8 roots (112 D8 + 128 spinor), apply the 4x8 folding matrix, and assert distinctness, minimality and root closure.
2. RP-2 11-design is tested along one direction only. PY:629-632 fixes u=(1,2,2,4)/5; PY:642-656 compares Σ(u·v)^k to the zonal Haar moment. A t-design requires this for all u (equivalently all harmonic polynomials), so this is a necessary, not sufficient, check; DOC:69/133 "0:1 defect deg 1..11" overstates it. Also `d4_deg6_err`/`h4_deg6_err` take `.a` and silently discard any √5 part (PY:663-664, 682). Fix: assert `.b == 0` or compare QSqrt5 values, and test a spanning set of directions or the harmonic-projector sum.
3. RP-1 spanning-tree sum is mis-indexed. PY:328-330 give t0=p1p2+q1p2+q0q1, t1=p2p0+q2p0+q1q2, t2=p0p1+q0p1+q2q0; the correct rooted in-trees for w01=p0,w10=q0,w12=p1,w21=q1,w20=p2 are t0=p1p2+q0p2+q0q1, t1=p0q1+q1q2+p2p0, t2=q2p1+p0p1+q0q2. `require_true(j_check == j0)` (PY:336) passes only because the shipped hetero rates happen to satisfy p2(q1−q0)+p0(q2−q1)+p1(q0−q2)=0 (3.5−1.75+3.75−5+1−1.5); with (p,q)=((7,11,13),(2,3,5)) S_code=438 vs S_true=444 and it raises ERR_KOZA_FLUX_MISMATCH. Since `s_trees` also feeds `two_d` (PY:344), the TUR product is not general. Fix: correct the tree terms and add a 5-rate randomized-in-Q sweep.
4. RP-3 does not verify what it claims. c* is hardcoded at PY:816 (only stationarity f(c*)=0 is checked, PY:829); uniqueness is asserted from the theorem but never exercised across k; the "30.33x contraction" is 5 explicit Euler steps with dt=1/6 (PY:847-856) preserving the simplex exactly, not decay of V=Σ(x ln(x/x*)−x+x*). Comments at PY:810 and PY:830-831 describe a Lyapunov test that does not exist, and the doc gate (DOC:134) omits the actual KILL_RP3_CONVERGENCE_WEAK gate. Fix: evaluate exact V at the 36 grid points (requires a rational ln bound) or rename the claim to "L2 decay of a coarse Euler map".
5. RP-4 is not Kane–Lubensky. PY:873-884 defines R as an (N−1)xN scalar recurrence, so `index == 1` is rank–nullity; 65536:1 is just (t1/t2)^16 at N=9, t1/t2=1/2; the "symmetric scalar graph Laplacian" null is t1=−1, not BᵀB. Nothing computes det R(k) or R_T∈Z (DOC:81). Likewise DOC:82's "removing rows via Sherman–Morrison converts states of self-stress" is contradicted by PY:991-993, where the unpruned 8x8 R has ker Rᵀ=0 — there is no self-stress to convert; the bar is simply deleted. Fix: either implement the 2D isostatic k-space matrix + winding integral, or retitle the probe "1D recurrence localization / kinematic lever" and delete the self-stress wording.
6. RP-5 is a tree, not HaPPY. PY:1090-1108 builds 1 central + 5 outer tensors (no cycle) and applies the hand-coded rule "≥3 of 4 boundary legs ⇒ internal leg alive; ≥3 internal ⇒ bulk recovered". 305/323 is exact combinatorics (38,760−10·6³=36,600) but no 20-qubit stabilizer, no syndrome, no decoder is constructed, and "disconnected multi-region corruptions" (CARDS:251) is never distinguished. CARDS:260 "hyperbolic tree" is self-contradictory. Fix: build the actual stabilizer code (or a cyclic {5,4} patch) and run a real erasure decoder, or relabel as "perfect-tensor threshold on a radial tree".
7. R5 controls are largely synthetic. R5-2 (PY:1300-1307) never calls build_h4_600cell_unit_vertices; it calls `require_true(QSqrt5(2,0)==QSqrt5(1,0), "ERR_H4_UNIT_NORM")` — a self-throw that tests the helper, not the guard at PY:470. R5-7 (PY:1353-1359) tests q_ratio(1,0), also a helper. R5-6 (PY:1341-1351) passes on `ERR_RRNS_AMBIGUOUS_0` (zero candidates = decode failure), which is indistinguishable from a decoder bug. None of the 7 probes the claimed physical boundaries (α>1 non-Hurwitz, degree-12 design failure, 2-of-20 erasures in the 20-qubit code, D4/H4 at deg 12). DOC:119 "7 domain-valid R5 negative controls" is therefore unsupported. Fix: R5-2 must feed a bad vertex through the builder; add one physics-boundary control per pattern.
8. Card evidence/cancellation metadata is unsupported. Six cards carry `"evidence_tag": "BLIND_15_SEED"` (CARDS:11,128,179,239,291,345) although the verifier has zero seeds, zero blinding, and hand-picked single parameter points. `cancels_locks` includes locks with no mechanism anywhere in DOC: RP-3 `RANK_DEFICIENT_CHANNEL` and `RL_UNCLIPPED_IS_ESS_COLLAPSE` (CARDS:132-134), RP-5 `CA_PARITY_CONVERGENCE_TIME_UNBOUNDED` (CARDS:243), RP-6 `KER_D3_DEG2_RAMP` (CARDS:295). Fix: regenerate tags from actual run provenance and require a DOC§3 citation per cancelled lock.
9. RP-7 decoder can silently return a wrong value. PY:1208-1210 returns the full-CRT value whenever it lands in [0,M_K); a single-module error can alias into that window (P≈46,189/30.8M≈0.15% per corruption for the (6,4) code), producing a wrong decode with no error — the exact failure mode DOC:95 claims to fail closed on. PY:1194 `pow(m_hat,-1,m)` also raises bare ValueError (not Stage1VerificationError) if moduli are non-coprime; the decoder never checks coprimality internally. Fix: validate the syndrome against ≥N−1 residues before returning, and guard coprimality inside the decoder.

P2
1. CARDS:9-10 ev/cost (94/2=47.0 etc.) do not match the braid pairs cited in DOC:27-33 (4323/100=43.23 for RP-1, 17622/425=41.46 for RP-6); the metric is undocumented.
2. "Pisot" check (PY:671-676) is only the rational bound τ^-2 < (3−223/100)/2 = 77/200; the substitution matrix, unimodularity and conjugate contraction are asserted in comments, not verified.
3. DOC:135 states KILL_IF(edge_ratio<1000 or gain<10); PY:1014-1015 requires exact "65536:1"/"1:65536" and PY:1000 exact 18 — a single parameter point presented as the signature.
4. "18:1 energy gain" (DOC:82) is a squared-displacement ratio at identically zero elastic energy (PY:997-1000); calling it energy is dimensionally misleading.
5. RP-1/RP-6 declare CAUSAL_DAG compatibility (CARDS:20-23, 300-303) although the mechanisms require cycles (A_C>0) or non-reciprocal coupling; literal vocabulary smuggling.
6. Hygiene: `--selftest` is parsed and ignored (PY:1396-1398); `nullspace_q` indexes mat[0] unguarded (PY:129); only two of three edge currents are conservation-checked (PY:316-318).
7. `status: "VERIFIED"` coexists with OPEN locks and a non-existent sm_86 Q(√5) LUT (CARDS:100-107,118) — the card does not say which lock the verification discharges.
8. External claims (33/33 HTTP 200, Lean GAP.md G1..G8 dated 2026-12-02, repo licenses) are folded into evidence (DOC:3,42,63; CARDS:38) but are unverifiable from the snapshot; the two SHA-256 receipts (DOC:127-128) could not be independently recomputed read-only.

Confirmed Strengths / Non-Issues
  - Exact Q discipline holds: no floats, no ast.Div, no bare assert; require_true survives -O; q_ratio and solve_linear_q are denominator/singularity guarded.
  - Matrix-tree stationary distribution (PY:221-248) is correct (column-zeroed Laplacian, minor cofactors), and the equilibrium 1:100 invariance at m=1 and m=2 is a real Kolmogorov-detailed-balance result, not a fit.
  - 600-cell vertices are exact in Q(√5) (120 unique unit vectors, PY:452-511); D4 24-cell 5-design vs 600-cell 11-design and the 49/40000 degree-6 defect reproduce; s3_haar_even_moment formula is correct.
  - CRN topology (PY:693-775) computes δ correctly (0,1,0) and mass/WR flags correctly; complex balance at c*=(4/9,4/9,1/9) is genuinely verified; Euler steps conserve the simplex exactly.
  - 2D truss: I hand-solved the 7-bar nullspace — u2=(s,0), u3=(s,s), u4=0, u5=(3s,−3s), giving exactly 18.0; no planted constant.
  - RP-5 F2 perfect-tensor criterion is mathematically sound (no stabilizer supported inside A ⟺ rank-6), and 20/20 vs 0/20 is genuine (every 3-subset of the GHZ chain contains a Z_iZ_j).
  - RP-6 analytic peak 54.31 and Petermann 1/(1−α²) are correct as derived; the reciprocal null is a true normal contraction.
  - RP-7 modulus products are correct (46,189; 30,808,063; 144-bit; 139-bit), and 16,796 = 30,808,063−29,393·1,049 is the true wrap-around image of a +1 slip on modulus 11.
  - Every DOC §3.x carries an explicit NO_FORCED_BRIDGE paragraph, and Table 1 openly labels the mechanisms N0; that discipline is respected in prose even where the cards overreach.

session_id: local-a8acc651513edfe7f8946498a22a01d03e246289df71b7c4e4542b5e88d248cd
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Raw Critique

~~~~text
All 1,412 + 396 + 138 lines read. Audit complete.

**Verdict:** `REVISE`
**Severity Counts:** `P0: 0 | P1: 2 | P2: 6`

**Per-Pattern Matrix:**
- **RP-1:** `PASS` — Matrix-Tree stationary law exact; equilibrium null pinned at `1:100` for m=1,2; driven cascade gate `>4000x`; TUR via artanh odd-term lower bound (all truncation terms positive, so `sigma_lb <= sigma_true` is a sound a-fortiori bound); Koza flux cross-check `j_check == j0`. Novelty: N0 theorem + N1 Lean-gap catch, correctly tiered.
- **RP-2:** `ISSUE` — H4 120-vertex construction and `2a+2b` E8 shell split (`[120,120]`) exact and correct, but the "exact 11-design" kill gate is certified only along **one** probe direction `u=(1,2,2,4)/5` (`shell_moment`, verify:~L620-640), not all degree-≤11 polynomials; `49:40000` D4 defect and Girih `<77:200` Pisot bound are sound.
- **RP-3:** `PASS` — `delta=n-l-s`, Tarjan-style SCC weak-reversibility, mass conservation all exact; `c*=(4:9,4:9,1:9)` derived then verified via `rhs_d0(c*)==0` (not a bare plug-in); discrete Euler (dt=1/6, 5 steps) gate `<1/8` matches "contraction" claim; Schlogl `delta=1` and unilateral null (`WR=false, mass=false`) correct.
- **RP-4:** `PASS` — Maxwell index `dim ker R - dim ker R^T = 1` exact; zero-mode ratios `65536:1`/`1:65536`/`1:1` follow from `(-t1/t2)^8 = 1/256` amplitude; 2D pruning yields exact `amp_sq == 18` at zero bulk strain (verified in `ker R`).
- **RP-5:** `ISSUE` — `20:20` vs `0:20` F2 symplectic check is exact and correct, but the `305:323` wedge-recovery number comes from a **combinatorial counting rule on a 20-leg tree** (verify:~L1088-1105), not stabilizer pushing on a cyclic hyperbolic `{5,4}` graph as the dossier §3.5 claims.
- **RP-6:** `PASS` — discrete 40-step Cayley at `dt=1/2` Hurwitz `Re λ=-1/10`; gates `null==1:1`, `EP2>50x`, Petermann `K(0.99)>50` all exact; minor docstring time mismatch (P2 below).
- **RP-7:** `PASS` — moduli coprime-checked; `900:900` = 50×6×3 exhaustive single-error recovery with uniqueness guard `ERR_RRNS_AMBIGUOUS`; 139-bit Byzantine lane recovery exact; `16,796` cliff null verified `>10000`.

**Findings:**
1. **P1** — `verify_reality_patterns_dec05.py:~L618-645` (`run_probe_rp2`, `u`, `shell_moment`, `h4_exact_up_to == 11` gate): spherical-design exactness proven only for moments `(u·x)^deg` along a single rational direction; a t-design requires all monomials of degree ≤ t. Fix: iterate over all degree-≤11 monomials (or invoke the H4 Weyl-group transitivity argument explicitly).
2. **P1** — `verify_reality_patterns_dec05.py:~L1070-1105` (`run_probe_rp5` erasure loop) vs `REALITY_PATTERNS_FRONTIER_DEC05.md` §3.5 ("hyperbolic `{5,4}` graph", "greedy erasure recovery 305/323"): implementation is a 2-layer pentagon **tree** with a pure counting rule (`b_alive >= 3`, `surviving_internal >= 3`), not true greedy stabilizer operator-pushing; card `required_wiring` even says `HYPERBOLIC_TREE`. Fix: either implement actual wedge pushing or scope the claim to "tree-approximation greedy rule".
3. **P2** — `verify_reality_patterns_dec05.py:~L530-560` and RP-4 docstring ~L895-910: extensive "Wait:" deliberation comments; RP-4 docstring claims "8 isostatic base bars + 1 cross-brace (9 bars)" while code uses 7+1=8 bars. Fix: strip deliberation comments; align docstring.
4. **P2** — `verify_reality_patterns_dec05.py:~L1122-1130` (RP-6 docstring: `e^{-2}(1+4t^2)` at `t=10`) vs code `cayley_step_max_energy(α, 40)` with `dt=1/2` (t=20): prose attributes `54.31x` to continuous `exp(tJ)`; verifier computes discrete Cayley. Fix: state which propagator produced `54.31x`.
5. **P2** — `verify_reality_patterns_dec05.py:~L1228-1238` (`moduli_16b`, `m_143b.bit_length() >= 143`, `big_x.bit_length()==139`) vs dossier §3.7/card TMP_RP7 "144-bit": code's legitimate range is 143-bit over 9 info moduli of 11 lanes. Fix: reconcile "144-bit" claim with 143-bit verified range.
6. **P2** — `verify_reality_patterns_dec05.py:~L1290` (R5-2) and `~L1335` (R5-7): negative controls are literal self-throws (`require_true(False, ...)`); R5-1/3/4/5/6 are genuine domain-boundary rejections. Also `CARDS_REALITY_FRONTIER_CANDIDATES.json:~L73`: TMP_RP2 `evidence_tag: "PROVED_LEAN"` is unsupported (nothing here is Lean-proved; the Lean gap belongs to RP-1). Fix: replace self-throws with perturbed-input domain failures; re-tag RP-2 evidence.

**Confirmed Strengths / Non-Issues:** pure `Fraction`/int arithmetic throughout with `q_ratio` zero-denominator guards and `type(x) is int` checks; no floats, no `/` on rationals, no bare `assert`s (all `require_true`); kill gates are inequality-bounded, not equality-to-planted-constant (except RP-4 `amp_sq == 18`, which is independently derived in comments and recomputed); matched nulls are domain-valid (equilibrium CTMC, D4 24-cell, GHZ, reciprocal normal, irredundant CRT); `NO_FORCED_BRIDGE` walls and N0/N1 tiering in the dossier are consistently stated; R5-6 correctly demonstrates fail-closed beyond decoding radius.
~~~~
