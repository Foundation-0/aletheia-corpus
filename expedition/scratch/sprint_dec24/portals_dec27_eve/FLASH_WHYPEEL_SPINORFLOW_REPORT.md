# SOP-27 Recursive Why-Peel + Law-5 Bare-Operator Cross-Pollination
## Peer review: "Guided Capacity Expansion Guide for SpinorFlow AI"

Analyst: Aletheia research arc (LOCAL41/42/43/45 stack). Mode: CPU-only read-only inspection
(`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). All exact
identities re-verified numerically this session (max err 1.3e-15).
**T1–T4 sieve:** T1 = empirical regularity, no mechanism · T2 = mechanism argued, unproven ·
T3 = proven in restricted/exact setting · T4 = certified bedrock (exact arithmetic / zero-axiom
Lean; cf. LOCAL45 `DecisionBounds` 87 theorems, LOCAL42 28, LOCAL43 18, LOCAL41 23).

---

## Stage A → Stage B: Bare-Operator Extraction (zero vocabulary smuggling)

| # | Stripped label | Bare mathematical operator |
|---|---|---|
| B1 | "Zero-shock isometric embedding" | Block-triangular Jacobian `J = [[A,0],[B,C]]`, old←new block exactly `0`; function-preserving at `t_exp`, `\|ΔL₀\| < 1e-5` |
| B2 | "Seebeck–Faraday compensation" | Affine rescaling of channel-averaged statistics: mean `∝ C_old/C_new`, RMS `∝ √(C_old/C_new)`; exact gate compensation `(a,b,θ)` |
| B3 | "Polar-column extension theorem" | Rank-1 factored augmentation `u_{:,r} = 1`, `v_r` supported only on new coords ⇒ every token at `(ε,ε,+1)` on `S²` |
| B4 | "One-way active channels" | Asymmetric block init: incoming `O(1)`, outgoing `0` at `t_exp` |
| B5 | "Bessel ρ-melt + D'Alembert" | Stiffness annealing `K_new = ρK_old` (ρ=0.35) + regularizer `L_eq = λ(‖s×h‖² + μ⁻¹‖v‖²)` |
| B6 | "Non-Abelian percolation threshold" | Head-count threshold for gradient-learning a finite group law (`S₄×Z₂`, order 48) |
| B7 | "Hopf lift S²→S³" | Fiber-bundle lift of state manifold, equivariance group `D₄` preserved |
| B8 | "W_mem drift separation" | Dual-stream detrended projection: `u = s⁰−μ₀`, `v = s^K−s^slow`, learned diagonal gate `g`, normalized onto `S^255`, InfoNCE |

**Key identity (verified, 1.3e-15):** `‖s×h‖² = ‖h‖² − (s·h)² = ‖(I−ssᵀ)h‖²` — the B5 torque
penalty **is** the squared Riemannian gradient `‖grad_{S²}E‖²` plus a kinetic term. `L_eq` is a
gradient-norm regularizer, not a physics novelty. Exact reclassification, not metaphor.

---

## SOP-27 Recursive Why-Peel (Layer 1 → bedrock)

### (a) One-way active channels break the wake-up saddle — **T3, Lean-provable in the linear case**
Outgoing block `= 0` ⇒ `∂L/∂s_new = 0` exactly at `t_exp`; escape is second-order. The
Gauss-Newton Hessian of the outgoing block factorizes as `G = E[δδᵀ] ⊗ E[s_new s_newᵀ]`, so
`rank(G) = rank(E[δδᵀ])·rank(E[s_new s_newᵀ])`. Passive init (`s_new = e_z` constant): second
factor **rank 1** (verified) ⇒ `d−1` flat directions = the saddle. Active init: input-driven
`s_new` ⇒ full rank (verified rank 3) ⇒ `O(1)` gradient on step 1. The rank statement is exact
arithmetic over `ℚ` — a clean Lean target. Caveat: multi-step nonlinear case remains T2.

### (b) `+2` heads fail, `+4` succeed on `S₄×Z₂` — **T1 today; LOCAL42 contrast is exact**
`S₄×Z₂` has 10 irreps (dims 1,1,1,1,2,2,3,3,3,3; Σd²=48, verified). "Percolation threshold" is an
empirical regularity (T1) — no capacity theorem offered. Critical observation: sub-critical
accuracy **12.50% = 6/48 exactly** (verified) — chance level of coset prediction modulo an
order-6 subgroup. Falsifiable conjecture: the sub-critical attractor is *quotient prediction*;
`+4` heads supply bandwidth to resolve within-coset structure. Diagnostic: is the `+2` confusion
matrix block-constant on cosets? Contrast with LOCAL42: our `S₅` composition was **exact
execution** (4,081 lengths `L=16..4,096`, 100%, decoder from 60 labels) — group law as supplied
typed operator, not gradient-learned. Same bare operator (Cayley composition), opposite
epistemics: SpinorFlow's threshold is about *optimization dynamics*, not capacity. **Missing
control:** `+2` heads with the peer's own Differential-LR Birth Schedule — if that groks,
"percolation" was Trap-5 LR starvation misattributed as capacity.

### (c) `W_mem` separates streams by 37.2× — **T2 mechanism, T1 constant; real LOCAL43 isomorphism**
The `K`-step map is contractive (peer reports `λ_L = −0.2263 < 0`), so `s^K` collapses onto a slow
manifold: `Var(s^K) ≤ L²·Var(s⁰)` after detrending. InfoNCE cannot discriminate needles from a
low-variance stream; the gate `g` converges to inverse-variance weighting (optimal linear
discriminant under Gaussian noise). **37.2× ≈ σ²_s0/σ²_sK** — a spectral drift measurement, not a
magic constant; peer should report the raw variance ratio. Isomorphism to LOCAL43 (cartridges +
trace isolation): genuine at operator level — both separate a drift-free reference stream from a
drifting computed stream (LOCAL43 matched-cartridge rel. err `< 6e-16`; sensor 155/155 sign
reversals). **Obstruction:** LOCAL43's own limit — "no factuality guarantee follows from trace
coherence" — applies in full: E3.1's 93.8% paraphrase recall rests on **32 training pairs**
(Guardrail 4 admits overfit at `D=960`). Evidence asymmetry: LOCAL43 = 51,186 rational-checked
rows; E3.1 = 32 pairs. T2 at best.

### (d) `L_eq` yields 1.24–1.51× decode speedup, 1.79–2.72× tighter `fp` — **T3; direct ClockGate transfer**
`L_eq = λ(‖grad_S E‖² + μ⁻¹‖v‖²)` biases learning toward fast-settling attractors; critical
damping `μ=6` minimizes settling time for the quadratic approximation (exact: `μ = 2√k` is fastest
non-oscillatory). Fixed point reached at `k* < K` ⇒ Adaptive-`K` saves `≈ K/k*`; the 1.24–1.51×
implies `k*/K ≈ 0.66–0.81`. Tighter `fp` = the regularizer changed the optimized objective, not a
measurement artifact. Isomorphism to LOCAL45 ClockGate: **strong and actionable.** ClockGate gives
a *certified* stopping rule — 77.90%/78.27% steps saved, **0 flips**, 87 zero-axiom Lean theorems
— while SpinorFlow's Adaptive-`K` has **no flip guarantee**. The residual `‖s_k × h_k‖` is exactly
the quantity bounding further movement, so "stop when `‖s_k×h_k‖ < ε` and margin `> C·ε`" is
natural. Obstruction: ClockGate's bounds were proven for a fixed 2-token/3-class/22-step loop;
Lipschitz constants of the remaining BAOAB trajectory on `S²` must be re-derived — if the map is
expansive (`L > 1`), no nontrivial bound exists and the transfer fails.

### (e) Trap 5 and `wd_q ∝ D/480` — **T3 for both; one parameter-free invariant kills BOTH**
Trap 5: what matters is cumulative LR mass `∫η_t dt`, not wall-clock; birth on a cosine tail
starves new params. **Fix:** schedule on *parameter age* `τ = t − t_birth` (per-group clock) — the
peer's Differential-LR fix with the hyperparameter removed; provably restores the LR-mass
integral (T3). `wd_q`: under SGD + L2 decay + gradient noise the stationary law is
Ornstein–Uhlenbeck with `E‖q‖² ∝ D·σ²/(λη)`. **Verified by simulation:** `D 240→480` at fixed
`wd=0.04` doubled `‖q‖²` (3013→5893); `wd→0.08` restored it (2993). So `wd ∝ D` keeps `‖q_sal‖`
— hence softmax logit scale — invariant. **Fix:** replace L2 decay with a norm constraint
(projected SGD, `‖q‖ ≤ c`), dimension-free by construction. Both failure modes are hyperparameter-
laden shadows of these invariants.

---

## SOP-22b Braids: 3 Exact-Operator Transfer Experiments (CPU-first, GPU-ready post-pause)

**X1 — Certified Adaptive-K (SpinorFlow `L_eq` dynamics × LOCAL45 ClockGate bounds).** Train a
small sphere-chain (`C≤48`, `K≤22`, mirroring LOCAL45) with `L_eq`; apply ClockGate-style decision
bounds as the early-exit rule. *Null:* exit predictions identical to full-`K` (0 flips) at ≥70%
step savings. *Kill gate:* any flip at ≥50% savings, or <30% savings at 0 flips ⇒ fail.
*Obstruction:* compute the BAOAB map's Lipschitz constant on `S²` first; `L ≥ 1` ⇒ no certified
bound exists ⇒ abort before training. Exact rational arithmetic for bound certification.

**X2 — Cartridge-isolated W_mem (E3.1 dual-stream × LOCAL43 trace isolation).** Rebuild `W_mem`
with LOCAL43's trace sensor alarming on bare-vs-equilibrium drift; inject controlled sign-reversal
drifts; scale training pairs 32→256. *Null:* sensor catches 100% of injected drifts at matched-
shuffle false-alarm ≤ LOCAL43's 39/155 baseline; no >10pp recall drop goes unalarmed. *Kill gate:*
>5% missed drifts or any unalarmed >10pp drop ⇒ fail. *Obstruction:* coherent-but-wrong keys
(semantic drift) are invisible to trace coherence — LOCAL43's stated limit; if all X2 failures are
of this type, the transfer is obstructed by construction.

**X3 — Exact group-law graft vs. percolation (E1.2 `+2`/`+4` heads × LOCAL42 exact `S₅`).** Run
`+2` SO(4) heads under three arms: (i) peer baseline, (ii) + Differential-LR birth, (iii) +
LOCAL42-style typed group-law input; coset confusion analysis on all arms. *Null H0:* `+2` failure
is LR starvation, not capacity — arm (ii) reaches ≥99% at `L=16/32/64`. *Kill gate:* arm (ii) <50%
at 10× budget ⇒ percolation claim strengthened (true capacity bound); arm (ii) ≥99% ⇒ peer must
retract "percolation threshold" language. *Obstruction:* LOCAL42's own limit — "exact execution
does not establish learned reasoning" — arm (iii) tests optimization only.

---

## Constructive Peer Feedback (Law 4 / Law 5 compliant)

1. `‖s×h‖² = ‖grad_{S²}E‖²` exactly — `L_eq` is a squared-Riemannian-gradient + kinetic penalty;
   renaming it connects to the gradient-norm regularization literature and invites proof transfer.
2. Run the `+2`-heads + Differential-LR control before claiming a percolation threshold; add the
   coset-confusion diagnostic (12.50% = 6/48 is suggestive, not confirmed).
3. Trap 5 and `wd_q ∝ D/480` both collapse to parameter-free invariants (age-based LR clock; norm
   projection) — proof sketches available; the OU stationary-variance derivation is one page.
4. Report the raw stream variance ratio next to the 37.2× gate ratio; the gate estimates it.
5. Adaptive-`K` needs a flip-free guarantee to be publication-grade; certified decision bounds
   (ClockGate style) exist and `‖s×h‖` is the natural bounding quantity.
6. E3.1's 93.8% paraphrase recall on 32 training pairs is thin evidence; expand pair count before
   external claims (your Guardrail 4 already shows the overfit signature at `D=960`).

**Verdict:** B1–B5, B8 are genuine, well-specified operators with real mechanisms (T2–T3); B6 is an
unproven empirical regularity (T1) missing one control; B7 is a clean manifold lift with honest
shock accounting. Strongest cross-pollination targets: ClockGate-certified early exit (X1) and the
age-clock / norm-projection invariants (peel e). No superficial metaphors accepted; all isomorphism
claims are operator-level with explicit obstruction checks.
