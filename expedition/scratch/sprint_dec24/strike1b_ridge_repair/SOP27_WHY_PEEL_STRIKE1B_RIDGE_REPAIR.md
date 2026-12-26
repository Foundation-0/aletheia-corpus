# SOP-25/27 Why-Peel · Strike 1b Ridge Repair (adversarial audit)

Scope: read-only audit of `strike1b_ridge_repair/`. Verdict FAIL (1/4 gates) confirmed against `STAGE1B_VERDICT.json`. All citations are `file:line` in this directory; log evidence from `job.log` (`S1B` JSON lines).

## Peel 1 — G1b-1 RoPE vs NoPE: the prompt's 0.766 figure is confounded

Arm definitions (code): rotation applied iff kind ∈ {window, hybrid, gamma, original} (`models.py:107-110`); ridge γ = per-head decay only for {repaired, gamma}, else flat 0.98 (`models.py:119-122`; `protocol.md` "Models and scoring"). So the four arms form a 2×2:

| Arm | RoPE | γ schedule | Mean BPB |
|---|---|---|---|
| historical original | yes | flat 0.98 | 3.171 |
| `gamma` (decay only) | yes | 0.25/0.70/0.96 | 2.7470 |
| `nope` (NoPE only) | no | flat 0.98 | 3.5132 |
| `repaired` (combined) | no | 0.25/0.70/0.96 | 3.2916 |

The claimed "NoPE alone +0.766 worse" compares `nope` vs `gamma`, which differs in **both** RoPE and γ schedule. Clean isolated effects:
- RoPE at multi-scale decay: 3.2916 − 2.7470 = **0.545 BPB** (`repaired` vs `gamma`)
- RoPE at flat 0.98: 3.5132 − 3.171 = **0.342 BPB** (`nope` vs historical)
- Decay with RoPE: 0.424 BPB; decay with NoPE: 0.222 BPB

RoPE and multi-scale decay are complementary; NoPE's true penalty is 0.34–0.55 BPB, not 0.77. The earlier Strike 1 hypothesis ("RoPE before ridge scrambled distant pairs") is **refuted**: removing RoPE made every arm worse on every seed.

Mechanism (T1/T2): q,k are `F.normalize`d (`models.py:83`) → pure cosine content addressing. The ridge Gram `A = prior(KᵀK + λI, γ)` (`ops.py:56-61`) then depends only on content; with NoPE it cannot distinguish "previous byte" from "same content 1,000 bytes ago" except through γ, and byte hidden states are locally content-correlated, so the solve smears. RoPE (`rotate`, `models.py:47-50`; `rot` buffer `models.py:136`) makes `k_i·k_j` phase-dependent on (i−j): it gives fast heads (γ=0.25, ~32-token half-life at C=64) a sharp positional prior and makes distant same-content keys partially cancel in the Gram (phase orthogonality). Pure ridge has no other positional encoding, so RoPE is load-bearing.

Hybrid: the window path **is** RoPE-rotated (`models.py:107-112`) while the boundary branch receives **unrotated** q,k,v (`models.py:104-105`, `114-115`) — the hybrid is already a branch-split RoPE/NoPE, and its NoPE branch was neutral-to-negative on LM (Peel 2).

## Peel 2 — G1b-2 seed split: mostly Window-512 variance, not hybrid strength

- Data order is **not** the cause: all arms within a seed share `order_hash` (job.log: seed 17 `7f45c2fc`, seed 29 `a2415fce`, seed 43 `44f3e121`).
- Window-512 spread across seeds is 0.101 BPB (2.3915/2.4569/2.4928); hybrid spread is 0.062 (2.4029/2.4161/2.4652). Seed 29's window arm is the outlier: its step-151 train loss is 3.401 vs 2.885 (seed 17) and 3.138 (seed 43). Hybrid seed 29 (2.4161) is mid-pack. The "+0.079 win" is largely one bad window draw, not a hybrid effect.
- Gates init at zero (`models.py:96`) and learn to tiny mixed-sign values (max |g| ≈ 0.07; job.log `gates` fields) → the NoPE boundary branch is nearly inert on LM; hybrid ≈ window + small perturbation. The −0.008/−0.011 losses on seeds 17/43 are within gate-perturbation noise, not a cross-tile reset issue (boundary reads only preceding chunks, `ops.py:120-124`; 4,096 resets are document/tile boundaries in `language.py:10-14`).
- Training dynamics: hybrid hits the 1.0 grad clip more often (seed 17 step 451: norm 1.414 vs window 0.952; clip at `language.py:95`). Seed 43 shows a shared mid-training loss rise in **both** arms (3.21/3.16 @451 → 3.29/3.30 @601, dropping at 617) — late-cosine-LR instability (`language.py:71-75`), arm-independent.

## Peel 3 — G1b-3 recall crush: real, but does not prove head-split RoPE

- Hybrid boundary (NoPE, all heads) hit 99.40/99.42/99.64% because recall addresses are **synthetic near-orthogonal QR frames** with one common direction ρ=0.80 (`recall.py:15-17`) — content addressing is discriminable by construction. The γ=0.96 head (2,173-token half-life at C=128, `protocol.md`) retains definitions (pos 0–511, `models.py:141`) across queries at 2,049–4,095 (`models.py:142`) with λ=0.0001 (`models.py:115`).
- Window 0.39% ≈ shuffled null 0.43% → failure is architectural: mask enforces query−key < 512 (`models.py:56`), definitions sit >1,500 positions away. DeltaNet 0.86%: β=1 delta rule (`ops.py:64-77`) overwritten by 1,536 distractor writes.
- T3 sieve: this does **not** transfer to LM identifiers. Real CPython repeats are content-correlated, not orthonormal (3,927/5,280 repeats still cross 4,096 resets, `protocol.md` horizon audit), and the all-NoPE boundary branch gained only +0.019 mean BPB on LM. Recall proves the boundary mechanism retrieves *when addresses are discriminable*; it does not isolate a slow-head-NoPE effect (the branch is NoPE on all heads, and the best LM arm — `gamma` — had RoPE on **all** heads including γ=0.96).

## Peel 4 — G1b-4 latency: launch/memory-bound, not a FLOP floor

`boundary()` (`ops.py:119-133`) at L=8192, C=128 → 63 active chunks, B·H·chunks = 378 small batches. Cost stack:
- `gram`/`cross`: 378 batched FP32 64×128×64 matmuls (`ops.py:126-127`)
- `discounted` scan (`ops.py:22-32`): log₂63 ≈ 6 doubling rounds, each a full `t.cat` copy + mul + add on (2,3,63,128,128) FP32 ≈ 24.5 MB tensors (`ops.py:128`) — dominant memory traffic, unfused. **Not** a Python loop over 64 chunks, but ~6 rounds × several unfused kernels.
- `SymmetricSolve`: batched `cholesky_ex` + `cholesky_solve` on 378 64×64 (`ops.py:105-107`); backward adds another solve + two matmuls (`ops.py:112-116`)
- read matmul + pad (`ops.py:131-133`)

FLOPs are roughly 8× **below** Flash yet 1.55–1.77× slower → bandwidth/launch-bound (T3: target reachable in principle). Two confirming observations: (a) `mixed=True` BF16 matmuls barely moved 8192 time (6.34 vs 6.57 ms, seed 17) → not matmul-precision-bound, the FP32 scan and kernel count are; (b) 4096 (32 chunks) costs 3.97–4.07 ms vs 8192's 6.27–6.63 ms → ~2.5 ms **fixed per-call overhead**, which is what makes the 4096 ≤2.5× gate (currently 3.81–3.90× vs ~1.04 ms Flash) the harder target. C=256 halves chunk count and scan traffic but coarsens read granularity (pad C, `ops.py:133`); a fused Triton persistent scan + batched-Cholesky kernel (or CUDA graphs) attacks both the scan traffic and the fixed overhead. ≤1.35× at 8192 (need ~5.0–5.6 ms, cut ~1–1.5 ms) is plausible with fusion; not guaranteed without measuring.

## T1–T4 sieve

| Claim | T1 (code mechanism) | T2 (quantitative fit) | T3 (confounds ruled out) | T4 (action) |
|---|---|---|---|---|
| RoPE essential for pure ridge | Confirmed `models.py:83,107-110`; `ops.py:60` | 0.34–0.55 BPB isolated effect | Prompt's 0.766 is confounded (γ schedule differs) | Keep RoPE; merge decay+RoPE |
| Decay alone fixes ridge | Confirmed `models.py:121` | −0.424 BPB with RoPE; only 0.222 without | Interacts with RoPE (complementary) | PR as `gamma` config |
| Hybrid seed-29 win | Gates tiny (`models.py:96`; job.log) | Window spread 0.101 vs hybrid 0.062 | Order hash identical within seed; window seed-29 outlier | Treat as noise; more seeds |
| Recall proves head-split RoPE | Boundary NoPE all heads (`models.py:104-115`) | 99.49% vs 0.39%/0.86% | Synthetic orthogonal addresses (`recall.py:15-17`); real repeats correlated | Does not transfer; don't PR head-split on this evidence |
| 1.35× Flash reachable | Scan `ops.py:22-32,128`; solves `ops.py:105-116` | mixed BF16 ≈ no change; ~2.5 ms fixed overhead | Not FLOP-bound (8× fewer FLOPs, slower) | Fused Triton scan + C=256 experiment |

## Recommendation (Moissanite-Labs/weft)

1. **PR now:** multi-scale per-head decay (γ = 0.25/0.70/0.96) **keeping RoPE** — the `gamma` arm configuration (`models.py:107-110,119-122`). It beat every NoPE variant on every seed, cleared 2.770 on 2/3 seeds, and is a minimal diff. Explicitly reject the NoPE repair: it poisoned the combined arm by 0.545 BPB.
2. **Do not PR head-split RoPE/NoPE on current evidence** — the only support (G1b-3) fails the T3 transfer test, and the best LM arm had RoPE on all heads.
3. **Optional 1-shot (highest value first):** hybrid with RoPE applied to the boundary branch too (one-line change at `models.py:104-110`) — directly tests whether branch-NoPE caused the seeds 17/43 losses while keeping the G1b-3 recall path intact. If that fails, *then* try per-head split (rotate fast heads γ=0.25/0.70, leave γ=0.96 unrotated) as a distant second.
4. **Latency:** fund one fused-Triton scan experiment (plus C=256 variant) before claiming the 1.35× target is a hardware floor; current data says it is an implementation overhead problem, especially at 4096 (~2.5 ms fixed cost).
