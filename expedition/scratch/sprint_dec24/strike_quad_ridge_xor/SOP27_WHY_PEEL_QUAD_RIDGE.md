# SOP-25 × SOP-27 Why-Peel · Quad-Ridge XOR

Scope: read-only audit of `strike_quad_ridge_xor/`; no existing files edited, no GPU jobs. Exact CPU double-precision replica of `addressed`/`ridge_coeff` (stdlib only) at `quad_rope_decay_cpu.py` (16 episodes, seed 17, d=64) used to factor the live/fixed confound that `MATH.md:21` flags as unidentified.

## SOP-25 expectation mismatches
1. `100%` fixed vs `14.44%` live is **not** "quadratic lift fails live"; it is RoPE-before-lift phase beating on the quadratic channel. The G1 gate measured a RoPE-damaged head, not the lift (`strike.py:270-273`, `strike.py:539-548`).
2. `shuffle < 5%` (`PROTOCOL.md:5`, `report.py:99`) demands that a correct composite-key lookup **fail** a within-table value shuffle; any exact lookup is mathematically forced to `1/n` (`MATH.md:29`). The decoy trap is an artifact of the collapsed live head plus a mis-specified gate.
3. G3 assumed a 64-coordinate memory-budget-matched comparison (`PROTOCOL.md:7`), but Quad halves `d_in` 64→32, widens FFN 896→992, and runs RoPE on the quadratic channel (`strike.py:281`, `strike.py:286`, `strike.py:289`, `REPRODUCE.md:29`), so BPB loss confounds lift, projection width, and RoPE beating.

## Surprise 1 — 100% → 14.44%

Code path: `addressed()` normalizes `x`, applies `rotate(z, phase(pos, d))` with half-split frequencies `θ_i = 10000^{-i/(d/2)}`, `i=0..31`, θ∈[0.178,1.0] (`strike.py:223-226`, `strike.py:241-246`, `strike.py:545`), **then** `lift(z, √d)` forms `[z, √d·z⊙roll(z,1)]` renormalized (`strike.py:249-254`, `strike.py:548`). For a complex pair `w_i=a_i+ib_i`, `z_i(t)=Re(e^{iθ_i t}w_i)`, so the product block contains frequencies `θ_i ± θ_j` (neighbor shift: ≈0.371θ_i and ≈2.371θ_i). Writes sit at `t=0..m−1`, queries at `2049..4095` (`strike.py:603-604`), so `(t_q−t_w)θ_i` wraps ~116–651 cycles across coordinates and the write/read quadratic features decorrelate. `ridge_coeff` (`strike.py:551-562`) has no RoPE correction; it assumes one shared address frame.

CPU factorial (exact replica of `strike.py:539-562,583-635`; GAMMA fixed at `(0.25,0.70,0.96)` unless noted):

| condition | 2×2 | 8×8 |
|---|---:|---:|
| fixed state (R=I, phase 0) | 100.00 | 100.00 |
| live RoPE + original decay | 48.44 | 16.41 |
| RoPE + γ=0.995 / γ=1.0 (decay removed) | 48.44 | 48.44 / 15.53 |
| **NoPE + original decay** | **100.00** | **100.00** |
| **NoPE + γ=0.995** | **100.00** | **100.00** |
| linear fixed / linear live | 48.44 / 46.88 | 20.80 / 14.06 |

Attribution: ≈100% of the 100→14.44 pp collapse is RoPE phase beating on the quadratic channel; decay attenuation contributes ~0 pp; rank/dimension contributes ~0 pp at d=64 (live RoPE `K Kᵀ` has full rank 64, eigenvalues 0.320–4.761). Decay acts as *effective ridge regularization*, not amplitude loss: `λ_eff = 1e−4(1−γd)/((1−γ)d)`, so for γ=0.96 it is 0.00683→0.03032 over positions 2049→4095 (≪ eigenvalues 0.32–4.76), while γ=0.70 gives 30.2→1.9e6 and γ=0.25 ≈1e11 (negligible). Only γ=0.96 survives; matching quadratic-key cosine is 1.000 NoPE vs mean 0.105 (min −0.195) under RoPE. **Answer to the crucial question: yes — NoPE quadratic + slow decay recovers ~100% live at both grids (100.00/100.00 even with original GAMMA).** Linear heads are barely helped by RoPE (n=2 fixed 48.44→live 46.88; n=8 ~1/n), so fast RoPE-linear + slow NoPE-quadratic is a orthogonal, compatible split.

## Surprise 2 — decoy trap

`strike.py:638-646` builds `shuffle` (permutes the m write slots), `deranged` (cyclic shift `codes[(i⊕j+shift) mod n]`, zero fixed points), `cross_episode` (values from an independent episode's code alphabet). Values are one-hot `F.one_hot(labels,256)` (`strike.py:602`), scores `C·V` (`strike.py:627`). XOR rows/columns are uniform: `Σ_j 1[ℓ(i,j)=c] = Σ_i 1[ℓ(i,j)=c] = 1`, so the additive subspace `v_row+v_col` (rank ≤2n−1, `MATH.md:17`) has zero parity information and yields exactly 1/n among table codes. Any within-table decoy preserves the empirical marginal (each of n codes appears n times), so an ideal lookup C≈P retrieves a uniformly random table code → 1/n. Direct verdict evidence (`STAGE1_VERDICT.json`, d=64, seed 17): fixed Quad = 100% true accuracy yet `shuffle 50.59%/13.01%` (=1/2, 1/8), `deranged 0.00%/0.00%` (deterministic cyclic XOR shift ⇒ every lookup wrong), `cross_episode 0.20%/0.43%` (=1/256, disjoint alphabet). Live RoPE-broken Quad collapses to marginal readout, hence `shuffle 42.87%/12.41%` and `deranged 37.89%/12.71%` ≈1/n, and `cross 0.39%/0.46%` ≈1/256 (`SUMMARY_QUAD_RIDGE_XOR.md:10-11`). The gate therefore passed only decoys that a *working* binding head must fail.

Mathematically valid counterfactual for composite-binding tables: hold the query keys and the value marginals/alphabet identical and break the **key→parity structure** — replace `ℓ_{i⊕j}` by a marginal-matched **non-XOR Latin square** of order n (same row/column/value marginals, different 2×2 alternating structure, so a row+column additive readout is provably unchanged at 1/n while a parity-binding readout collapses), plus a write-frame/orthogonal-basis swap decoy to isolate address matching from value identity. A 2×2 intercalate (trade) swap gives a graded binding-fault check: 4 corrupted cells, 1−4/m ceiling, unchanged row/column marginals.

## Surprise 3 — CPython held-out BPB

At L=2048: Quad 2.89322 vs Lin 2.74702 (+0.14620 BPB worse), Window-512 2.2941/2.3258/2.3141; Quad beat Lin on 2/12 slices, Delta 0/12 (`SUMMARY_QUAD_RIDGE_XOR.md:26-32`, `report.py:182-202`). Parameters: baseline 1,579,968, Quad 1,580,265, hybrid 1,580,562 (`SUMMARY_QUAD_RIDGE_XOR.md:34`). `Projection(32 if kind=="quad" else 64)` halves Q/K input width (`strike.py:281`), `lift` concatenates 32→64 with `alpha=√32` (`strike.py:262-264`, `strike.py:272`, `strike.py:549`), FFN widens 896→992 (`strike.py:286`), and RoPE is forced on the quadratic branch (`strike.py:289`, `strike.py:291`, `PROTOCOL.md:7`). Hybrid adds a separately projected prior-chunk Quad read (`boundary`, C=128, coarse chunk-only, no current-chunk K/V path, zero-init gate; `strike.py:175-189`, `strike.py:283-296`) with RoPE on both branches; at L=4096 post-512, Window−hybrid = −0.01100/+0.08616/−0.02994 (mean +0.01507, 1/3 wins, `SUMMARY_QUAD_RIDGE_XOR.md:33`), i.e. the quadratic branch adds noise. Local 512-token attention (`strike.py:192-206`, `strike.py:229-238`) already dominates CPython next-byte syntax; no long-range composite binding signal exists in the corpus.

## T1–T4 bedrock table

| Tier | Finding | Evidence | Status |
|---|---|---|---|
| T1 (measurement/protocol confound) | Fixed control vs live changes phase *and* history simultaneously; G1 shuffle gate is invalid (`<5%` on a within-table value shuffle penalizes correct lookup); G3 "equal budget" hides d_in halving + FFN widening | `MATH.md:21`, `PROTOCOL.md:4-7`, `report.py:94-101`, `STAGE1_VERDICT.json` fixed decoys | Confirmed; protocol must be rewritten before any rerun |
| T2 (tunable mechanism) | RoPE applied **before** lift (`strike.py:270-272`, `strike.py:545-548`) mixes `θ_i±θ_j`; slow γ=0.25/0.70 are dead by step 32 while γ=0.96 only raises `λ_eff`; **NoPE quadratic + slow decay restores 100% live** | CPU factorial above; `strike.py:150`, `strike.py:551-562`, `G2` 0/313,344 gauge flips (`SUMMARY_QUAD_RIDGE_XOR.md:18-20`) | Solved mechanistically, zero GPU cost |
| T3 (architecture/task fit) | Halved d_in 64→32 + FFN 992 + RoPE-on-quadratic confound LM comparison; hybrid's coarse prior-chunk Quad branch (C=128, zero gate, no token-level innovation) fails to help next-byte prediction | `strike.py:175-189`, `strike.py:281`, `strike.py:286`, `strike.py:289-296`, `REPRODUCE.md:29`, `SUMMARY_QUAD_RIDGE_XOR.md:26-34` | Confirmed; wrong architecture for LM |
| T4 (task boundary) | CPython next-byte LM is local-syntax dominated; Window-512 beats Delta/Lin/Quad by ≥0.15 BPB at 2048 and beats the hybrid at 4096; preserving long-range XOR parity has no payoff on this corpus | `SUMMARY_QUAD_RIDGE_XOR.md:24-33`, `strike.py:192-206`, `report.py:247-254` | Bedrock for LM; quadratic memory cannot win here |

## Go / No-Go

**NO-GO on spending $0.05 on an L4 follow-up aimed at CPython LM.** CPython next-byte prediction has hit a T4 boundary for this mechanism: Window-512 already wins by ~0.45 BPB and every Ridge arm (including a hybrid with a dedicated quadratic branch) loses, while the T2 fix proven above restores XOR recall on CPU without any training. The only narrow GO is a **synthetic-only** $0.05 confirmation of the NoPE-quadratic slow head **after** replacing the invalid `shuffle<5%` gate with the marginal-matched non-XOR Latin-square decoy; as written, G1 cannot pass with a mathematically correct binding head, so a rerun under the current protocol would still hard-zero.

Verification: all existing files untouched (`sha256sum -c SHA256SUMS` remains the protocol check); CPU check isolated in the scratch dir only.
