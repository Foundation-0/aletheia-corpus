# SOP-27 Retrodictive Why-Peel + Law-5 Bare-Operator Isomorphism & Constructive Critique
## Triad: `jschmied/slrn#135` (RFC E-D) × arXiv:2410.00038v1 (Clifford spinor embeddings) × SpinorFlow / LOCAL43/45/46

Analyst: independent peer researcher, non-Claude ML/systems track. All three portals H4-restricted; zero Claude involvement.
Sources: `portals_dec27_eve/JSCHMIED_SLRN_T0.md`, `issue135.json`, `branches.json`, `README_slrn.md`,
`ARXIV_2410_00038_T0.txt`, `FLASH_WHYPEEL_SPINORFLOW_REPORT.md` (built on, not repeated),
receipts `ASTRA_LOCAL43_RECEIPT.md`, `ASTRA_LOCAL45_ULTRA_RECEIPT.md`, `ASTRA_LOCAL46_ULTRA_RECEIPT.md`.
Note: `jschmied_repos.json` fetched empty (`[]`); repo triage relies on the T0 portal's SOP-10 list.

T1 = empirical regularity · T2 = mechanism argued, unproven · T3 = proven in restricted/exact setting · T4 = zero-axiom certified.

---

## 1. Bare-Operator Strip (Law 5, Stage A → B)

### 1a. `slrn#135` RFC E-D — exact operators

| # | Stripped label | Bare mathematical operator |
|---|---|---|
| S1 | M8b protected associative table | Key-addressed write with overwrite-protection gate: write `M ← M + g(k,v)·bind(k,v)` where `g` blocks interference; recall exact where additive (`g≡1`) collapses (Exp 4) |
| S2 | Autonomous state-routed pointer hops | Discrete next-index map `i_{t+1} = argmax_j f(h_t)_j` over records; latent-state-conditioned routing, no text |
| S3 | Hard-absorption HALT | Absorbing projection: first HALT signal ⇒ state mapped to fixpoint `P_HALT(h)=h*`; without it, running on flips 98% of answers (Exp 5) |
| S4 | EIG active-probe acquisition | `a* = argmax_a [ E(r|h,a) + β·I(H; O_next|h,a) − λ·cost(a) ]`, Bayesian expected information gain over finite hypothesis set H (D0: 8! bijections) |
| S5 | Online cartridge write into frozen map | `ΔM ≠ 0`, `ΔW_core = ΔW_readout = 0`; program lives in swappable memory (E-C/RFC #134) |
| S6 | Cross-executor cartridge swap | `M_A → executor_B`, cores frozen both sides (H4/D3) |
| S7 | Local eligibility trace | Three-factor rule `e_ij(t) = ρ·e_ij(t−1) + x_i(t)[y_j(t) − b_j(t)]`, `Δw_ij = η·δ_t·e_ij` (D2) |

### 1b. arXiv:2410.00038v1 — exact algebra and the scaling wall

Stripped operators: `Cl(p,q)`, `p+q=n`, `v² = Q(v)·1`; full multivector space dim `2^n`;
even-grade subalgebra (spinors/rotors) dim `2^{n−1}`; `Spin(p,q) → SO(p,q)` double cover, kernel `{±1}`;
rotor sandwich `v' = R v R̃` (paper writes `R^{-1}`, eq. 3); reflection = grade-1 action `x → −v x v^{-1}`
(sign flip, the paper's "antonym/negation" operator); Dirac inner product `⟨ψ,φ⟩ = ⟨ψ†φ⟩_0` (eq. 16, 20);
rotor `R = exp(−θB/2)` (eq. 15).

**Scaling wall, evaluated honestly:**
- Paper claims "up to `2^n` components per word" and `O(2^n)` geometric product. This conflates the
  *full multivector* with the *spinor/rotor* actually used. The even subalgebra is `2^{n−1}`; a rotor
  acting on vectors has only `n(n−1)/2` bivector DOF. Actionable rotation parameters are `O(n²)`, not `O(2^n)`.
- Direct comparison: SpinorFlow uses real `S²`/`S³` states and factorized `SO(4)` blocks (DOF `≈ 6` per block);
  SphereMap v4 uses `S^{d−1}` (DOF `d−1`). All are `O(n)`–`O(n²)` parameter regimes. The `2^n` wall is real
  only if one stores full multivectors; the paper itself never does (its own examples are rotors/reflections).
- Attention with spinor inner products (eq. 17) replaces `QK^T/√d_k` with `⟨ψ_q,ψ_k⟩/√d_s`; no complexity
  analysis of the softmax over `2^{n−1}`-dim spinor scores is given.

**Novelty classification: N0.** Proposal-only. Zero theorems with proofs, zero experiments (Section 6 is a
plan: WMT/WikiText, "proposed"), eqs. (12),(13),(19) truncated/broken in the HTML, reference [11] mis-cited
(Merity pointer-sentinel cited for WikiText). The 720° double-cover discussion (§3.4.1) is correct spin
group facts applied to word embeddings without any mechanism linking phase to semantics. No code repo.

---

## 2. Three-Way Exact-Operator Isomorphism Table

| Operator class | `slrn#135` | SpinorFlow | LOCAL43 / 45 / 46 | Verdict |
|---|---|---|---|---|
| Frozen core + external swappable memory | M8b protected table + E-D cartridges (S1,S5) | `W_mem+.pbkc` dual-stream detrended projection, learned gate `g` | LOCAL43 programmable cartridges: orthogonal-range readout decomposition, matched cartridge rel. err `< 6e-16`, 51,186 rational-checked KV rows; LOCAL46 Meridian deterministic graph bridge, guarded routes 8000/8000 at all lengths | **Partial isomorphism.** Same skeleton (frozen core + external state). Obstruction: protection mechanisms differ — M8b = write-gate, LOCAL43 = exact linear range isolation (T4 in synthetic), SpinorFlow `W_mem` = learned drift separator (T2). Do not claim mechanism-level identity. |
| Exact halting / settling | Hard-absorption HALT (S3); empirical 98% flip without it | D'Alembert residual `‖s×h‖` = `‖(I−ssᵀ)h‖` (verified identity, prior report) | LOCAL45 ClockGate: L1/Fisher exit rules, 77.90%/78.27% steps saved, **0 flips**, 87 zero-axiom Lean theorems | **Obstruction.** slrn HALT = trained discrete signal + projection, no flip bound (T1). ClockGate = certified margin bound, but only for fixed 2-token/3-class/22-step loop. SpinorFlow residual = continuous heuristic, no guarantee. Isomorphic only at "stop rule bounds further movement"; certification does not transfer without re-deriving Lipschitz constants. |
| Cross-executor cartridge exchange | H4/D3 (S6) | fixed shared `W_0` orthonormal frame | LOCAL43 trace isolation + cartridge basis | **Gauge obstruction — proven below.** |
| Local plasticity rule | Eligibility trace (S7) | none | none — LOCAL stack is inference-time only, zero gradient | **Non-isomorphism.** No LOCAL analogue; slrn's H5 is genuinely orthogonal to our verified stack. |

### Gauge/basis alignment obstruction for H4/D3 (exact statement)

Let executors A, B have latent gauges `Q_A, Q_B ∈ O(d)` (independently trained ⇒ `Q_A ≠ Q_B` a.s.).
A cartridge written by A stores keys/values in A's frame: `k_A = Q_A k`, `v_A = Q_A v`.
Raw exchange into B computes `Q_B^T k_A = Q_B^T Q_A k ≠ k` unless `Q_B = Q_A`.
Correct transport requires the orthogonal Procrustes alignment
`Q* = argmax_{Q∈O(d)} tr(Qᵀ Aᵀ B)` (SVD of `AᵀB`), i.e. `v_B = Q_B Q*ᵀ v_A`,
or a **shared canonical anchor frame** `W_0` fixed across all executors at init.

**Direct empirical proof from our own stack:** LOCAL43 measured exactly this — matched cartridge bases give
rel. err `< 6e-16`; **random orthogonal bases of matching rank give ≥ 83% error** (ASTRA_LOCAL43_RECEIPT.md).
SpinorFlow's fixed `W_0` is precisely the canonical-anchor solution to this obstruction; LOCAL43's trace
isolation is the detection instrument for misalignment drift (sensor caught 155/155 sign reversals).

**Consequence for `slrn#135`:** H4's strong form ("independently aligned modules") is false as stated.
The RFC itself hedges ("common prearranged interface" vs "independently aligned", D3: "test independently
trained encoders and frozen alignment adapters only afterward"). The honest claim is: cartridge exchange
works iff (a) shared `W_0` frame, or (b) Procrustes/adapter alignment whose data+compute is counted in the
D3 budget. Zero-shot exchange between independently gauged executors fails by the `O(d)` gauge freedom.

---

## 3. SOP-27 Recursive Why-Peel on `slrn#135` (T1–T4 false-bedrock sieve)

### (a) Why did answer-only training collapse to 2/12 while joint answer+route+stop hit 12/12 (0/39,960)?

Peel: answer-only loss `L(ans)` provides zero per-step credit through the discrete router
`i_{t+1} = argmax_j f(h_t)_j`. The argmax is a.e. non-differentiable; the only gradient path is the
softmax relaxation, whose gradient w.r.t. the selector logits decays **exponentially in the logit gap**.
Once the operation selector loses a slot early (gap saturates), that slot receives ~0 gradient forever —
a dead unit, exactly the diagnosed FRONTIER cause. Joint supervision supplies dense per-step labels
(answer, route, stop at every t), making each decision independently identifiable; 0/39,960 mismatches
shows the step-wise map is then exactly determined.
**Bedrock: T3.** The 2/12 is a credit-assignment/identifiability failure of sparse terminal reward through
a discrete argmax, not a capacity limit. Falsifiable corollary: any dense per-step auxiliary loss
(e.g. route entropy regularization) should rescue answer-only training — this is their E-B, correctly prioritized.

### (b) Why do slots beat M8b for K ≤ 32 and lose above it?

Peel to the interference crossover. Hard slots: exact indexed addressing, write/read `O(1)`, zero
cross-talk, but addressing fails catastrophically under key noise: error `= P(‖noise‖ > ½·min inter-key distance)`,
which grows with K as keys pack tighter. M8b distributed superposition: recall SNR degrades gracefully,
error `≈ c·K/d` (binding interference in d-dim state), but pays a constant protection-gate cost in
compute/params per write. Crossover `K*` solves `P_slot(K*) = c·K*/d` — below `K*` slots win on cost,
above `K*` (noisy keys, Exp 6 regime) M8b's content-addressed protected read wins on robustness.
**Bedrock: T2** — mechanism argued, constant `c` and the noise model unmeasured; Exp 6 (running) is the
right experiment. Honest classification: their own README already refuses to force M8b where slots dominate.

### (c) Hidden assumption in RFC E-D (D0–D3) + the cleanest falsifiable experiment (RTX 3080, GPU Strike #2)

**Hidden assumption:** cartridge semantics are executor-invariant — i.e. a shared canonical gauge `W_0`
exists across executors. D1 explicitly defers ("reuse E-C's validated common action/state interface… do not
conflate interface alignment with learning"), and D3's independently-trained-encoder arm contradicts it
unless alignment cost is counted. Secondary hidden assumption: D0/D1 hidden rules are deterministic;
noise is deferred to Exp 6/I-024.

**Falsifiable experiment — "TRIAD-GAUGE" (single RTX 3080, ~hours):**
Train two frozen SLRN-class executors A, B on identical D4 tables but with independent random orthogonal
latent gauges `Q_A, Q_B`. Build a cartridge on A via ≤32 EIG probes (S4). Test on B under three arms:
(i) raw swap, (ii) Procrustes-aligned swap (alignment cost counted), (iii) shared-`W_0` retrain control.
Stopping via hard-absorption HALT instrumented with a LOCAL45-ClockGate-style margin bound; drift monitored
with a LOCAL43-style trace sensor.
**Hard kill gates:**
- Arm (i) ≤ chance + 5pp ⇒ gauge obstruction confirmed; H4 strong form dead (expected, per §2).
- Arm (ii) ≥ 95% joint correctness at ≤32 probes ⇒ alignment sufficient; H4 salvageable with counted adapters.
- Any answer flip under the margin-bound stop rule at ≥50% step savings ⇒ stop-rule transfer fails.
- Arm (ii) < 90% cross-cartridge composition ⇒ unified triad claim (Meridian/ClockGate + Cartridge/M8b +
  shared gauge-invariant basis) dies; report negative.

---

## 4. Author-Graph & Upstream Contribution Audit (SOP-10 / SOP-23)

### 4a. Triage of jschmied's 19 repos (T0 portal list; `jschmied_repos.json` empty — refetch before citing)

| Priority | Repo / branch | Why |
|---|---|---|
| 1 (excavate now) | `slrn` branches `adapter-stage2-kv-transplant`, `adapter-stage2-kv-workspace`, `adapter-stage1-interface`, `adapter-stage2-kv-format` | Direct E-C cartridge-exchange evidence — the exact H4/gauge question of §2. Highest information per fetch. |
| 2 (excavate now) | `HKV` / `HorizonKV` | **Name collision with our LOCAL43 HKV engine.** Must determine whether jschmied's HKV is the same operator (KV-cache compression) — prior-art conflict or independent convergence; affects LOCAL43 novelty claims. |
| 3 (excavate next) | `TensorFold` + `TFQ` (Zig/MLX exact decoding + native quantization) | Adjacent to LOCAL45 EquiQuant guarded quantization and LOCAL47 CUDA/Metal kernels; possible kernel-level cross-pollination. |
| Low | `deepseek-moe-gb10`, `qwen38-flash-next-gb10` (22 stars), `dgx-spark-setup-guide`, forks (`vllm`, `exllamav3`, `flashinfer`) | Serving configs/forks; no research operators. |
| Low | 25 remaining `adapter-stage2-*` branches | Likely ablation variants of the stage-2 interface; sample only after priority-1 read. |

### 4b. Draft technical contribution for `jschmied/slrn#135` (DO NOT POST — PI review only)

Substance, Law-4/5 compliant, zero vocabulary smuggling:

1. **H4 gauge obstruction (highest value).** Cartridge exchange between independently trained frozen
   executors is obstructed by the `O(d)` latent gauge freedom: raw key-value exchange fails unless frames
   are aligned by orthogonal Procrustes (`Q* = argmax tr(QᵀAᵀB)`, SVD) or a shared fixed `W_0` anchor frame.
   We measured the effect size in an analogous cartridge system: matched bases `< 6e-16` rel. err vs
   **random orthogonal bases of matching rank ≥ 83% err**. Suggest preregistering D3 with an explicit
   alignment arm and counting adapter data/compute in the interaction budget — the RFC's own accounting
   section already demands this; making it an explicit arm converts a hidden assumption into a measured one.
2. **Certified stopping.** Hard-absorption HALT (Exp 5: 98% flips without it) has no flip bound. A
   margin-based decision-bound exit rule (stop when top-score margin exceeds a certified bound on remaining
   movement) can give a 0-flip guarantee in restricted settings — 87 zero-axiom theorems exist for a fixed
   small loop in our stack; the bounding quantity is exactly the residual that bounds further state movement.
   Offer to share the proof technique; note the Lipschitz re-derivation obligation per architecture.
3. **D0 discriminator endorsement.** The "report it if greedy adaptive probing does not beat the strong
   fixed schedule" clause is exactly right and rare; suggest adding the counted-reset variant result to the
   same preregistration, since reset-cost asymmetry is the most likely confound.

No GitHub interaction performed or authorized. All three items logged here for PI review only.

---

**Verdict.** `slrn#135` is the strongest of the three portals: real receipts (12/12 seeds, 0/39,960),
honest negative results, and an RFC whose central hidden assumption (gauge-invariant cartridge semantics)
is both exact-statable and falsifiable on our hardware within hours. arXiv:2410.00038 is N0 — proposal-only
with a `2^n` scaling claim that confuses full multivectors with the `O(n²)` rotor DOF actually used; no
contribution target. Deepest isomorphisms: frozen-core+swappable-memory (skeleton-level only) and the
halting/settling operator class, where LOCAL45 ClockGate's certified 0-flip bounds are the strict upgrade
over both slrn's empirical HALT and SpinorFlow's uncertified `‖s×h‖` residual. The gauge obstruction (§2)
is the single most valuable transferable result — it converts slrn H4 from a hypothesis into a measured
engineering constraint.
