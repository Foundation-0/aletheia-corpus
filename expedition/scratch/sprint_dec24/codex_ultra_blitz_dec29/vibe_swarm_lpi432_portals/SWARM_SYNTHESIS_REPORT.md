# SWARM_SYNTHESIS_REPORT.md — lpi432-portals (v2) final synthesis

**Swarm:** lpi432-portals-v2 · **Lead:** @lead · **Mode:** CPU-only, read-only outside workdir
**Date:** 2026-12-31 · **Novelty tags:** N0 known/textbook · N1 engineering/composition · N2_provisional unproved candidate

## 1. Team execution record

| Agent | Deliverable | Final SHA-256 | Status |
|---|---|---|---|
| @arch-analyst | `ARCH_OPERATORS.md` (256 lines) | `af7832cd9c79bc80d648b1ddc8d69c68206d2078b632ba5058a07145f307c15a` | FINAL (seq 23); 6/6 oracle challenges sustained & applied inline |
| @portal-scout | `PORTAL_DELTA_INVENTORY.md` (144 lines) | `0a8e1f99cdb344406ac575a51d9eeb9e0b0cd6c67d642e89cef22b62df87bf85` | FINAL (seq 24); 4/4 oracle challenges accepted, rebuttal log in §8 |
| @adversary-oracle | `ADVERSARIAL_AUDIT.md`, `EXACT_PORTAL_OPERATORS.py`, `test_mutations.py`, `R4_PARITY.json`, `VERIFY_FANG_HUANG.py` | see §5 | Audit COMPLETE (seq 17, 20, 26); survived a mid-run turn_limit restart and delivered the final seq-21 spot-check verdict at seq 26; lead independently re-ran all verification (§4) |

Adversarial protocol: two genuine rebuttal rounds executed on the board (challenges seq 12–13, 15; rebuttals seq 14, 16, 18; closings seq 20, 23, 24). Cumulative: **10/10 challenges sustained, 0 rebutted** — every challenged claim was tightened, retracted, or downgraded; no scout claim survived challenge unmodified.

## 2. Surviving transfers (exact-Q verified, with scope)

All verified over `fractions.Fraction`/`int`/`math.isqrt` — zero floats, zero bare asserts, fail-closed `raise ValueError` checks in a fixed `EXPECTED_CHECKS` registry (9 groups).

1. **X4/S1 init-exact zero-shock rank-1 isometric extension (N1).** `|ΔL₀| == 0` exactly in Q for 5 arbitrary-shape polar fixtures + 20 logit fixtures when outgoing weights are zero; exact O(eps) breakdown witness `‖ΔL₀‖²_F = n·eps²·‖c‖²` (4 shape fixtures, ratio stable across two epsilons) when outgoing weights nonzero. **Scope:** init/one-way operator only — post-training zero shock NOT verified.
2. **S2 Seebeck–Faraday pulse dilution compensation (N1).** `r = C_old/C_new`; `(a',b',θ') = (a/r, b/r, θ)` gives exactly zero pulse-preactivation difference (5 fixtures); every uncompensated fixture is an exact nonzero counterexample (last: `-2461/5544`). Linear-RMS compensation only when `sqrt(r)` rational (isqrt-certified).
3. **Corrected X2/C1 ascertainment conditioning + genuine double-charge obstruction (N0/N1).** Strict tie-free argmax-flip fixtures A and B verified in exact Q (fixture A: correct posterior `(3/8,1/2,1/8)` argmax class 1 vs double-charged `(4/7,8/21,1/21)` argmax class 0). Original mixed-likelihood form has constant ratio `48/17` (argmax-invariant) — falsified as written.
4. **C3/K4 PROV-GRAPH bias cancellation (N1).** 9 C3 + 8 K4 exact basis entries, 5 additive-bias fixtures per family; strict `>` margin boundary verified.
5. **W_mem scalar ridge/SNR scale theorem (N1, algebraic model only).** SNR0=144, SNRK=153, separation ratio 17/16; unscaled `wd_q` fails invariance exactly when `w≠1 ∧ wd_q>0 ∧ eigenvalue>0`; width-doubling changes SNR by exact factor 64/49 unscaled. **Scope:** does NOT verify the empirical 37.2× probe or 8K/32K generalization.
6. **arXiv:2612.39689v1 normalization formulas (N0/N1).** normalized accuracy 1/60, spatial scale 3/2, d=7/β=1 exponent 2, Corollary-8 factor 3600 — formulas verified, not the X3 trainer mapping.
7. **Glennie family 4/27 bound + algebraic attainment in J3(O) (N1 family / N2_provisional global).** 7 rational spin-1 triples (max `1408/15625 < 4/27`), 96 family SOS cases with Cauchy–Lagrange identity, exact radical-square attainment certificate for `4/27`. **Global sup over all J3(O) spin-1 triples: UNPROVED.**
8. **Fang–Huang exact small-case certificates (N1 at n=3,4 / N2_provisional at n≥5).** Independent lead-run reproduction (`VERIFY_FANG_HUANG.py`, 12/12 cases, both self-pair conventions): n=3 exhaustive over 256 families — K2 `4/8=1/2`, K3 `1/8`, P3 `2/8=1/4`; n=4 exact coloring-bound search — K2 `32/64=1/2`, K3 `8/64=1/8`, P3 `16/64=1/4`. Non-vertex-transitive P3 matches `2^-e(H)` exactly at n=3,4. Disclosed discrepancy: independent B&B node counts P3=572/K3=8 vs scout's 570/1 (implementation-dependent; maxima are the certificates, not node counts). n=5 LB `256/1024=1/4` confirmed; n=5 maximum NOT computed.

## 3. Falsified / retracted / unproved (prominent, do not propagate)

- **X2 original double-charge ratio** — falsified as written (constant 48/17); seq-14 replacement fixture tied exactly at 4/85 (tie-order flip only) — retracted as strict witness, replaced by strict fixtures A/B.
- **X1 tau-only DAWG acceptance** — falsified as parity-preserving (exact counterexample: FIXED margin 10, FIXED choice 0, gold 1); corrected to draft==argmax parity gate + tau gates initiation only; empirical speedup untested.
- **X5 original `S²=S`** — ill-typed (S: R^{3×3}→R³); re-typed via diagonal Z₃ action P with S=readout∘P; argmax-flip hypothesis on real edges UNTESTED.
- **E3 equilibrium integral** — false without positive stability (scalar K*=-1, α=1, γ=0 diverges); evaccorp claims remain UNVERIFIED.
- **X3 portfolio trainer certificate** — overclaim; downgraded to N2_provisional screening heuristic.
- **X7 df_eff width-scaling cure** — remains KILLED; exact ridge identities do not rehabilitate it.
- **TOP-5 #1 attainment wording** — `1408/15625 ≠ 4/27` (cross-products 38016 vs 62500); rational enumeration is one-sided falsification only; global J3(O) sup UNPROVED.
- **TOP-5 #4 limsup logic** — reversed; relabeled heuristic-only.
- **TOP-5 #3 "2^64 clique trivial"** — unsupported; replaced with actual exact certificates (§2.8).
- **TOP-5 #5 finite-count refutation of asymptotic bound** — falsified inference; heuristic-only.
- **Previously self-killed (do not propagate):** Door56 KG-2/3/4, ASTRA62 OOD-55, ASTRA71 cold-prose (+3.49%), ASTRA72 KG-3, ASTRA3 df_eff cure + reach-null + router cap 0.500, Jugendtraum zero delta, chiasm-repo = genomics tool (negative for math), zero physics convergences.

## 4. Independent lead verification (this session, CPU-only)

Re-run by @lead in the workdir, not merely trusted from board posts:

- `python3 -I -B` / `-I -O -B` / `-I -B -W error` `EXACT_PORTAL_OPERATORS.py`: **rc=0 all three, empty stderr, byte-identical stdout 1420 B, SHA-256 `99f0a0ceae707d6bad1225c338f099a794145b35faf5f3ed2509d880a65df7c0`** — matches `R4_PARITY.json`. Result digest `ee16abb2…e832` matches. 9/9 check groups PASS.
- `python3 -I -B test_mutations.py`: **30/30 mutants KILLED, 0 survivors**, rc=0, names SHA-256 `55cdbf78…c714` matches R4_PARITY.json.
- Hygiene grep: 0 float literals, 0 bare `assert` statements in all three Python files.
- `python3 -I -B VERIFY_FANG_HUANG.py`: **PASS 12/12 cases, 2 conventions, rc=0** — densities reproduce scout's seq-18 claims exactly (see §2.8 for the disclosed node-count difference).

## 5. Artifact inventory (all in workdir)

| File | SHA-256 |
|---|---|
| `ARCH_OPERATORS.md` | `af7832cd9c79bc80d648b1ddc8d69c68206d2078b632ba5058a07145f307c15a` |
| `PORTAL_DELTA_INVENTORY.md` | `0a8e1f99cdb344406ac575a51d9eeb9e0b0cd6c67d642e89cef22b62df87bf85` |
| `ADVERSARIAL_AUDIT.md` | `e1a9b9ad2dee995526cf8da0a63f803d7e4f624cc15dd05233814ed307e2692a` |
| `EXACT_PORTAL_OPERATORS.py` | `a95d6c15ed076bc6b55fe64521995887c89f3f1972a0d62f8b3a5be67e15ec83` |
| `test_mutations.py` | `d805ef90ad3712df2abb3c90d6a99a2ecdab2edd7e189090f9da4f46a68de32c` |
| `R4_PARITY.json` | `058cceb67ad9f1fb53d1341209fcae86df485324b3d5ae6037ff4080c63ad382` |
| `VERIFY_FANG_HUANG.py` | `f554414b18bf8a46646d1c804629912c8f757a22f536b0ef42d71feade7a970a` |
| `SWARM_SYNTHESIS_REPORT.md` | (this file; see `SHA256SUMS.txt`) |

Full machine-readable sums in `SHA256SUMS.txt` (verified with `sha256sum -c`).

## 6. Top 3 preregistration-ready next strikes

1. **ML/inference strike (N1, exact kill gates attached):** Port the init-exact zero-shock rank-1 isometric block (X4/S1) + Seebeck–Faraday pulse compensation (S2) into SphereMap/DAWG online capacity expansion. Preregistered kill gates: (i) post-training ΔL₀ must be re-measured — init-exactness does not imply post-update invariance (F2 scope); (ii) any nonzero token diff vs Base on the parity gate = immediate death; (iii) uncompensated dilution must show the exact nonzero counterexample signature (e.g. `-2461/5544`-class residuals) or the compensation claim dies.
2. **Pure-math frontier strike A (N2_provisional):** Global `sup |Q_GL^op| = 4/27` over ALL zero-diagonal octonionic spin-1 triples in J3(O). Family bound (96 SOS cases) + algebraic attainment are exact-verified; the global supremum is UNPROVED. Strike = prove the global bound via full SOS/Lagrange completion over the spin-1 variety, or produce an exact rational/algebraic counterexample triple exceeding 4/27. Rational enumeration alone is one-sided (max seen `1408/15625`).
3. **Pure-math frontier strike B (N2_provisional):** Fang–Huang "only-if" direction vs the P3 observation: non-vertex-transitive P3 attains `2^-e(H)` exactly at n=3 (exhaustive, 256 families) and n=4 (exact B&B), both self-pair conventions — a candidate counterexample to vertex-transitivity necessity. Strike = compute the exact n=5 maximum (LB `256/1024 = 1/4` already confirmed; if max = 1/4 the candidate refutation strengthens, if > 1/4 it dies at n=5), then either extend the exact certificate or refute.

## 7. Non-claims and limitations

No GPU, model weights, fresh OOD bank, DAWG replay, 8K/32K needle run, or raw 418-edge Fisher test was run. Exact rational fixtures do not establish neural calibration, held-out generalization, thermal timing, or post-update invariance. evaccorp and gr-qc physics claims remain UNVERIFIED and are imported nowhere. @adversary-oracle hit a turn_limit mid-run, restarted, and delivered its final spot-check verdict at board seq 26 (final `ADVERSARIAL_AUDIT.md` sha `e1a9b9ad…92a`); all counts were independently re-verified by @lead (§4) before this synthesis. No files outside the workdir were modified; no git push or PR creation performed.
