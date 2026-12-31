# LPI-451 — Full T^0 Excavation, SOP-27 Why-Peel & Convergence Audit

**Paper:** "Mixture of Length and Pruning Experts for Knowledge Graphs Reasoning" (MoKGR)
**Authors:** Enjun Du, Siyi Liu, Yongqi Zhang (HKUST-GZ)
**Sources:** arXiv:2507.20498v1 (preprint, 2876 lines) / EMNLP 2025 main-23 (published, 3477 lines)
**Critical finding:** Both files are the **same paper**. The arXiv version contains full appendices A–F including the theoretical analysis; the EMNLP version is the camera-ready conference version with identical mathematical content.

---

## 1. Eq. 33–34 Convergence Theorem Audit (Appendix F.1, Theorem 1)

### 1.1 The Claim

The paper states the Robbins-Monro conditions for SGD convergence:
- **(RM-a)** `∑_{t=1}^∞ η_t = ∞`
- **(RM-b)** `∑_{t=1}^∞ η_t² < ∞`

It then proposes the learning rate schedule `η_t = η_0 / √t` and claims:

| Eq. | Claim | Verdict |
|-----|-------|---------|
| (32) | `Θ_{t+1} = Θ_t − η_t ∇_Θ L(Θ_t)` | Standard SGD update — OK |
| (33) | `∑ η_t = η_0 ∑ 1/√t = ∞` | **CORRECT** — p-series with p=1/2 ≤ 1 diverges |
| (34) | `∑ η_t² = η_0² ∑ 1/t < ∞` | **FALSE** — harmonic series `∑ 1/t` DIVERGES |

### 1.2 The Error

With `η_t = η_0/√t`, we have `η_t² = η_0²/t`. The sum `∑_{t=1}^∞ 1/t` is the **harmonic series**, which diverges:

```
H(2^k) = ∑_{t=1}^{2^k} 1/t ≥ 1 + k/2  →  ∞  as k → ∞
```

This is proved by block decomposition: block `[2^j+1, 2^{j+1}]` has `2^j` terms, each `≥ 1/2^{j+1}`, so block sum `≥ 2^j · 1/2^{j+1} = 1/2`. Total `≥ 1 + k·(1/2)`.

**Verified exactly:** `H(4096) ≥ 7` (96/96 exact rational checks pass — see `verify_lpi451_papers.py`).

Therefore `∑ η_t² = ∞`, **violating RM condition (b)**. The paper's Eq. 34 is mathematically false.

### 1.3 Steelman Repair (Law 2)

The error is **not** an isolated typo — the paper genuinely relies on `η_t = η_0/√t` (α=1/2) throughout. The repair requires changing the schedule to:

```
η_t = η_0 / t^α  with  α ∈ (1/2, 1]
```

| α | `∑ η_t = ∑ 1/t^α` | `∑ η_t² = ∑ 1/t^{2α}` | RM satisfied? |
|-----|---------------------|--------------------------|---------------|
| 1/2 (paper) | `= ∞` ✓ | `= ∑ 1/t = ∞` ✗ | **NO** |
| 3/4 | `= ∞` ✓ (3/4 ≤ 1) | `< ∞` ✓ (3/2 > 1) | **YES** |
| 1 | `= ∞` ✓ | `= ∑ 1/t² < ∞` ✓ | **YES** |
| 2 | `< ∞` ✗ (2 > 1) | `< ∞` ✓ | **NO** (cond a fails) |

**Boundary:** α must be **strictly greater than 1/2** (so that `2α > 1`) and **at most 1** (so that `∑ 1/t^α` diverges). The valid range is `α ∈ (1/2, 1]`. The paper's choice `α = 1/2` sits exactly on the wrong side of the boundary.

### 1.4 Additional Proof Gaps in Theorem 1

Even after repairing the schedule, the convergence proof has fundamental gaps:

1. **Non-convexity.** The loss involves GNN message passing, softmax gating, TopK selection (non-differentiable), and Gumbel-Sigmoid noise. Robbins-Monro conditions alone do **not** guarantee convergence to a "local optimum" for non-convex objectives. The correct result is convergence to a **stationary point** (or ergodic `O(1/√T)` stationarity), not a local optimum.

2. **Bounded variance unstated.** SGD convergence requires `E[‖g_t − ∇L‖²] ≤ σ²`. Never stated or verified.

3. **TopK non-differentiability.** The TopK operator in Eq. 3–4 is non-differentiable. Gradient flow through TopK is undefined; the paper uses Gumbel-Softmax as a relaxation but the theoretical analysis ignores this.

4. **No projection operator.** If parameters are unconstrained, iterates may diverge in flat regions of the loss landscape.

5. **Lipschitz claim unsupported.** "Bounded and Lipschitz continuous due to bounded nature of message passing" — sum-aggregation on graphs with unbounded degree is **not** Lipschitz.

6. **Doubly-stochastic gradients.** Gumbel noise (Eq. 17) adds a second source of randomness beyond SGD mini-batch noise. The convergence theory for doubly-stochastic gradients is different.

---

## 2. Audit of All Other Theorems

### Theorem 2 (Optimality of Path Length Selection) — **CIRCULAR**
- Claims softmax weights `g_q(l)` solve the constrained optimization (Eq. 35–38).
- The "proof" assumes the compatibility score "learns to correlate with" `−E(l,q)` — this is exactly what needs to be proved.
- No KKT conditions verified, no duality gap analysis, no proof that softmax solves the LP.
- **Verdict:** Not a proof. Restates the claim as its own justification.

### Theorem 3 (Preservation of Optimal Paths) — **UNSUPPORTED INDEPENDENCE**
- Eq. 43: `Pr(∩ A_i) ≤ ∏ ρ_i` assumes **independence** of pruning experts.
- The three experts share the same underlying representations `h^ℓ` — they are likely **correlated**, not independent.
- Existence of a "best-matched expert" with `ρ_{i*} ≤ ε` is **assumed**, not proved.
- The union bound `δ = Lε` is correct **if** the per-layer bound holds, but the per-layer bound relies on the unjustified independence assumption.
- **Verdict:** Proof invalid due to unstated independence assumption.

### Theorem 4 (Information Gain) — **CIRCULAR**
- Assumes the compatibility score "can be interpreted as" an estimate of mutual information `I(E_a; P_l | e_q, r_q)`.
- No proof that softmax weighting maximizes `E[IG]` subject to the budget constraint.
- **Verdict:** Not a proof. Assumes the conclusion.

### Complexity Analysis (Appendix E) — **PLAUSIBLE BUT UNVERIFIED**
- Claims `O(∑(|V^ℓ|·k_2 + K^ℓ·|E_{K^ℓ}|))` vs NBFNet's `O(∑|V^ℓ|·|E^ℓ|)`.
- The asymptotic improvement is reasonable **if** `K^ℓ ≪ |V^ℓ|` holds in practice.
- No formal proof; relies on empirical hyperparameter choices.

---

## 3. Bare-Operator Why-Peel (SOP-27) — EMNLP 2025 main-23

### Layer 1 — Domain Vocabulary (stripped)
| Domain term | Stripped meaning |
|-------------|-----------------|
| "Knowledge graph reasoning" | Graph-structured data inference |
| "Path encoding" | Iterative neighborhood aggregation |
| "Length experts" | Per-depth gating weights |
| "Pruning experts" | Top-K node selection by multiple criteria |
| "Mixture of experts" | Convex combination with learned gating |

### Layer 2 — Mathematical Operators (extracted)
| ID | Operator | Type |
|----|----------|------|
| A | `h^ℓ = AGG({MESSAGE(h^{ℓ-1}, w_q(e))})` | Sparse graph signal propagation + edge attention |
| B | `Q(c) = E_1·c + ε·Softplus(W_n·c)`, `A = TopK(Q(c))` | Noisy linear probe + non-differentiable top-k |
| C | `g_q(ℓ) = softmax(Q(c_q)/τ)` over top-k | Restricted softmax gating |
| D | `Ψ(e_a) = Σ_ℓ g_q(ℓ)·s_ℓ(q,e_a)` | Gated multi-scale score fusion |
| E | `g_b(ℓ) = GumbelSigmoid(MLP([μ_ℓ,σ_ℓ],τ))` | Statistics-based stochastic binary gate |
| F | `V_φ^ℓ = ∪_{i∈TopK} TopK_{K^ℓ}(φ_i^ℓ(e_a))` | Multi-criteria top-K union pruning |
| G | `K^ℓ =` piecewise sigmoid schedule | Adaptive per-layer budget |
| H | `L = L_task + λ_1(L_l+L_p) + λ_2·L_load` | Multi-term loss + CV² regularization |
| I | `π = απP + (1−α)v` | Personalized PageRank power iteration |

### Layer 3 — Failure Modes
- TopK non-differentiability breaks gradient flow.
- Gumbel noise makes training doubly-stochastic.
- CV² regularization singular when `μ → 0`.
- Union of top-K sets can grow as `k_2 · K^ℓ`.
- PPR pre-computation is query-agnostic (cached once globally).

### Layer 4 — Bedrock (T1–T4 false-bedrock sieve)
- **T1 (domain vocabulary):** Stripped — all terms mapped to bare operators.
- **T2 (false generalization):** "Personalized path exploration" is just learned gating + top-K selection — both standard primitives.
- **T3 (circular justification):** Theorems 2 and 4 assume what they prove.
- **T4 (bedrock reached):** All operators are instances of **sparse graph signal propagation + learned attention gating + budget-constrained subset selection**. No truly novel mathematical operator. The paper combines known primitives: NBFNet/RED-GNN backbone + MoE gating (Shazeer et al.) + AdaProp pruning + PPR pre-filtering.

---

## 4. Exact-Operator Convergence Table (Portal Interpose Results)

### arXiv bare operators → pillar matrix
| Pillar | Hit | Score | Matched primitives | Action |
|--------|-----|-------|-------------------|--------|
| Optimization & Quantization (SiliQuant/Weft) | YES | 2 | `discrete_sign_pruning_mask` (pruning, sparse) | AUDIT_TRANSFER |
| Physical & Manufacturing | YES | 2 | `stochastic_diffusion_landscape_control` (non-differentiable), `kinematic_morphology_control` | AUDIT_TRANSFER |
| Pure Math & Formal Proofs | YES | 1 | `spectral_inertia_duality` (harmonic) | AUDIT_TRANSFER |
| Architecture & Silicon | no | 0 | — | N/A |
| Bio & Connectome | no | 0 | — | N/A |
| Historical & Heritage | no | 0 | — | N/A |
| Verification & Swarm | no | 0 | — | N/A |

**RAG hits (arXiv):** 8 EXACT_OPERATOR_VERIFIED tracks including S85 (mesh transformations), S90 (heritage exact operators), S37 (entropy smoothing), S79 (2DSD multipole), S97 (weight-space hill-climb), S110 (Weft conservation), S23a (CK helicity).

### EMNLP bare operator invariants → pillar matrix
| Pillar | Hit | Score | Matched primitives | Action |
|--------|-----|-------|-------------------|--------|
| Pure Math & Formal Proofs | YES | 3 | `combinatorial_matroid_polytope` (simplex), `spectral_inertia_duality` (harmonic), `asymptotic_complexity_constructivity` (lower bound) | AUDIT_TRANSFER |
| Verification & Swarm | YES | 1 | `eval_governance_efficiency` (audit) | AUDIT_TRANSFER |
| All others | no | 0 | — | N/A |

**RAG hits (EMNLP):** 5 CANDIDATE_NEEDS_OPERATOR_PROOF portals (P817, P015, P008, P632, P769) — none are EXACT_OPERATOR_VERIFIED.

### Convergence/Obstruction Mapping
| Bare operator | Pillar convergence | Obstruction |
|---------------|-------------------|-------------|
| Harmonic divergence (Eq. 34 error) | Pure Math (spectral_inertia_duality) | Paper's claim is FALSE — exact rational proof exists |
| Top-K union pruning | Optimization/Quantization (discrete_sign_pruning_mask) | Non-differentiable — gradient flow obstructed |
| CV² regularization | Pure Math (lower bound) | Singular at μ=0 — unbounded loss |
| PPR power iteration | Pure Math (Neumann series) | Converges for α∈(0,1) — verified exactly |
| Sigmoid budget schedule | Optimization (asymptotic_crossover) | Discontinuous at inflection point l_i |
| Softmax gating | Pure Math (simplex) | Top-k restriction breaks full simplex |

---

## 5. Exact Verifier Results

**Script:** `verify_lpi451_papers.py` — stdlib-only (`int`, `Fraction`, `math.isqrt`), zero floats in logic, zero bare asserts.

**3-mode verification:**
| Mode | RC | stdout | stderr | pycache |
|------|-----|--------|--------|---------|
| `-I -B` | 0 | byte-identical | empty | 0 |
| `-I -O -B` | 0 | byte-identical | empty | 0 |
| `-I -B -W error` | 0 | byte-identical | empty | 0 |

**Checks: 96/96 PASS**

Key verified results:
- **V1:** `H(2^k) ≥ 1 + k/2` for k=0..12 (block decomposition proof, exact rational)
- **V2:** p-series boundary — p=1 diverges, p=2 converges, p=1/2 diverges, p=3/2 converges
- **V3:** α-schedule RM conditions — paper's α=1/2 violates condition (b); valid range α∈(1/2,1]
- **V4:** Top-K union cardinality `|∪S_i| ≤ k_2·K` (inclusion-exclusion verified)
- **V5:** Softmax simplex `Σg=1, g>0` (exact rational)
- **V6:** CV² ≥ 0 (exact rational, zero-variance case = 0)
- **V7:** PPR `π = α·π·P + (1−α)·v`, `Σπ=1`, exact solution `π=[4/7,2/7,1/7]` for 3-cycle
- **V8:** Sigmoid schedule bounded in `[min(K_s,K_l), max(K_s,K_l,K_h)]`

---

## 6. Verdicts

| ID | Claim | Verdict |
|----|-------|---------|
| N0 | Eq. 33 (`∑1/√t = ∞`) | **CORRECT** — p-series p=1/2 diverges |
| N1 | Steelman repair `η_t = η_0/t^α, α∈(1/2,1]` | **VALID** — satisfies both RM conditions |
| N2 | Eq. 34 (`∑1/t < ∞`) | **FALSE** — harmonic series diverges; paper's convergence theorem is invalid |
| N2 | Theorem 1 additional gaps | **CONFIRMED** — non-convexity, bounded variance, TopK differentiability, Lipschitz all unaddressed |
| N2 | Theorem 2 (optimality) | **CIRCULAR** — assumes what it proves |
| N2 | Theorem 3 (preservation) | **INVALID** — unjustified independence assumption |
| N2 | Theorem 4 (information gain) | **CIRCULAR** — assumes what it proves |

---

## 7. SHA-256 Hashes

```
7e90067a683c4999a369c41d4e592da3fe19e49fdb7ed83ad2b130ec41298913  verify_lpi451_papers.py
dc416dc3ab556c89f58e60c8235554c63719b3ff6e8b1c8466d880caa75dbab5  bare_ops_arxiv.txt
20c628fb0d4deaa3a48e3a8a95e0b90e3b7cc503cff0479627ef5e81f0cad3eb  bare_ops_emnlp.txt
91d6cda45efcdf8ee9651d00666831f44970982df9b2995414525d17c6073133  interpose_arxiv.json
c132188855a823c2de38b910b2afa7b362220ec653556d5f230df1d8806218ee  interpose_emnlp.json
f1fe26c34a0b386cc31ace591953fe6dc2ace3afb82b3521a7dbf865187b7da5  mode1_stdout.txt
44c10a277de8354664bdf5b6f1720ddbb6ac4bf6388b5102a677a1e040132a6e  t0_raw/arxiv_2507_20498v1.txt
728b6a9778c2e9f9a52775808912842b2d4268a3e52fd27af0ad61d4a7c89249  t0_raw/emnlp_2025_main_23.txt
```
