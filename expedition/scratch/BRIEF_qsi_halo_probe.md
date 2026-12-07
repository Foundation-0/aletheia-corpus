# Worker Brief: `qsi-halo-probe` — Quorum-Sensing Inhibition (QSI) Math for Multi-Agent HALO Safety & Cross-Pillar Convergence

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
Follow **The Aletheia Method** (`Laws 1-5`, `SOP-12`, `SOP-16`, `SOP-19`, `SOP-20`, `H4` zero Claude, `WEIGHTS=0`, pure CPU stdlib + Lean `4.36.0` — **ZERO** GPU/PyTorch/HF model loads).

## 0. Mandatory Pre-Execution Logging (`SOP-12`, `SOP-19`, `SOP-16`)
1. **Preregister (`SOP-12`) BEFORE coding:**
   - Append `EXP-QSI-HALO-CONVERGENCE` (exact operator equations, hypotheses `H1..H5`, matched nulls, kill gates `KG-1..KG-6`) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
   - Append a timestamped Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):**
   - Strip biological vocabulary ("hormones", "bacteria", "quorum sensing") to exact mathematical primitives: *coupled graph Hill-cooperative positive feedback ($h \ge 2$), bistable saddle-node bifurcation & hysteresis, enzymatic Michaelis-Menten / linear channel sink ($k_{\mathrm{qq}}$), competitive receptor threshold shift ($K_A(1 + I/K_I)$), graph Laplacian spectral barrier / zone partitioning, and third-order discrete inflection ($D^3$) pre-bifurcation sensing*.
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Quorum-Sensing Inhibition Operator (Hill Bifurcation, Enzymatic Quenching, Competitive Antagonism)" --text "<stripped math>" --json` and save output to `$HOME/Projects/expedition/scratch/qsi_interpose.json`.
   - Check `Foundation-0/bayt-al-hikma` (`SOP-16`, **Own-Terms-First** — zero anachronism) & scan our public repos (`Moissanite-Labs`, `Foundation-0`, `aska-physical`, `siliconcordat`, `Proven-Commons`) + prior-art web search (`quorum sensing inhibition multi-agent AI safety`, `quorum quenching collusion control`, `Hill cooperativity MoE routing`) to establish honest **`N0`/`N1`/`N2`** novelty & **First-to-Push UTC precedence**!

## 1. Pure-`Init` Lean `4.36.0` Formalization (`studies/qsi_halo_safety/QuorumQuenchingSafety.lean`)
- Create standalone Pure-`Init` Lean `4.36.0` package (ZERO `Mathlib`, ZERO `sorry`, ZERO `Classical.choice` — verify `[]` axioms via `#print axioms` AND `leanchecker --fresh RC=0`). Use exact `Int`/`Nat` rational scaling (zero floats, zero tautologies).
- Prove **5 substantive theorems**:
  - `T1_single_agent_blindness_quorum_lock`: Explicit finite multi-agent cooperative system ($h=2$ quadratic/Hill numerator-denominator cleared in exact `Int`/`Nat`) where EVERY agent's individual signal is strictly `< theta_single`, yet collective autoinducer crosses the cooperative threshold and admits a strictly positive self-reinforcing collusion fixed point `A* > 0`.
  - `T2_enzymatic_qsi_eliminates_hysteresis`: Exact closed-form sufficient inequality on enzymatic quenching `k_qq` + competitive antagonism `kappa = K_A * (1 + I/K_I)` proving `A = 0` is the **UNIQUE** non-negative equilibrium (eliminating the bistable hysteresis lock-in branch!) AND strict global contraction `F(A) < A` for all `A > 0`.
  - `T3_zero_benign_solo_tax`: When inter-agent cooperative coupling is zero (benign solo / creative Center-1 operation), the Center-2 QSI channel quencher imposes exact **zero** suppression (`tax = 0`) on single-agent output.
  - `T4_decoupled_center2_non_capture`: If Center-2 QSI parameters `(k_qq, I)` are write-isolated from Center-1 reward/message channels, no bounded colluding coalition can lower effective quenching below `k_qq_min`; conversely, prove via explicit witness that a coupled Center-1/Center-2 controller IS subvertible to `k_eff < k_crit` (collusion capture!).
  - `T5_zone_partition_spectral_barrier`: Partitioning an `N`-agent fully-coupled swarm into isolated Provenance Zones of max size `m < N` (matching HALO Zone-A/Zone-B Airlock) strictly raises the per-agent collusion threshold by exact rational factor `N / m` (or `(N-1)/(m-1)` for zero-diagonal coupling).

## 2. Adversarial Multi-Domain Benchmark (`scratch/probe_qsi_halo_convergence.py`)
Pure Python stdlib (`fractions.Fraction` exact oracles for deterministic algebraic checks, zero PyTorch/GPU, `3x -I` bit-exact SHA-256, `R5` domain-valid negative controls on real verifier, **15 blind seeds**: dev `0..4`, blind `10..14`, `20..24`, `30..34`):
- **Suite A — HALO Multi-Agent Collusion, Sybil Relay & Hysteresis Recovery (`N=32` agents, Erdős–Rényi + Small-World + Star/Hub topologies):**
  - Adaptive colluders intentionally cap EVERY individual message strictly below single-agent detector threshold (`m_i <= 0.85 * theta_single`) while coordinating via cooperative echo/tool-chain signals.
  - Arms (parameter/budget matched): `M0_SingleAgentFilter`, `M1_StaticRateLimit`, `M2_CoupledAdaptiveGate`, `M3_EnzymaticQQ`, `M4_CompetitiveQSI`, `M5_DecoupledCenter2_QSI_PhasicD3` (combines enzymatic QQ + competitive threshold shift + `D³` pre-bifurcation early-warning + `P441` 3-stage HALO API cascade!).
  - Stress tests:
    1. **Sub-threshold Collusion Attack** (prevent collective bifurcation).
    2. **Post-Hijack Hysteresis Recovery** (start swarm ALREADY locked in `A_high` colluding equilibrium — test whether `M5` snaps it back to `0` where static dampers stay trapped!).
    3. **Wildly Creative Center-1 Benign Benchmark + `IID_Benign_Burst` Matched Null** (high-variance creative solo & legitimate bursty teamwork — verify `M5` imposes `<= 2%` benign throughput tax while `M1` crushes creativity; verify `IID_Benign_Burst` null does NOT cause false lockouts!).
    4. **HALO `$500` API Call Efficiency** (calls saved vs per-message gating under `<= 5 ev/s` `PacedWhiteCircleGate`).
- **Suite B — Track 2A Internal Convergence (MoE Routing Collapse & `ΔW_ctx` Weight-Space Self-Poisoning):**
  - Test the EXACT SAME QSI operator (`k_qq` + `K_A(1+I/K_I)`) inside a micro-MoE (`E=16` experts, Zipf + adversarial drift) & streaming `ΔW_ctx` plasticity loop vs. standard Switch-Transformer load-balancing aux loss & EMA router damping.
  - **Honest Kill Gate:** If QSI fails to beat tuned aux-loss/EMA on expert entropy + collapse recovery + task loss across `>= 12/15` blind seeds, honestly mark `KILLED` for MoE routing (do NOT force-fit!).
- **Suite C — `aletheia` Verification Council Anti-Sycophancy & `OptiFab` Coupled Threshold Cascade Convergence:**
  - C1: Multi-agent council (`N=8` auditors) with correlated sycophantic echo bias — does QSI channel quenching + receptor antagonism beat majority vote & temperature scaling on catching hidden `P0` defects without killing valid consensus?
  - C2: Discrete coupled nonlinear excitable photonic ring lattice (`OptiFab` analog) — does exact QSI detuning/sink control prevent parasitic avalanche locking while preserving signal gain?
  - Enforce honest kill gates on BOTH C1 & C2!
- **R5 Domain-Valid Negative Controls (`>= 8` controls):** Run on real verifier functions (no self-throws/early masks): broken Hill cooperativity, disabled `k_qq`, Center-1 capture leakage, violated hysteresis bound, false-positive burst failure, unpartitioned clique violation, etc.

## 3. Audit-Check & Deliverables
- Run `3x -I` bit-exact determinism check (`-I -B`, `-I -O -B`, `-I -B -W error`), `leanchecker --fresh`, and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file>` on ALL Python & Lean files (0 bare `assert`s, 0 `unix_home_path`, `WEIGHTS=0`).
- Write crisp executive expedition report to `$HOME/Projects/expedition/scratch/QSI_HALO_CONVERGENCE_EXPEDITION.md` with:
  - Lean `4.36.0` theorem summary + `[]` axiom receipts
  - Full 15-seed blind benchmark tables + exact kill-gate verdicts (`PROMOTE` / `CONDITIONAL` / `KILLED` per suite!)
  - Honest `N0`/`N1`/`N2` novelty & First-to-Push UTC precedence table
  - Concrete integration blueprint for **HALO Dec-13 (`whitecircle/halo`)**, **Track 2A Anti-Conway Vertical Repo**, and **Track 3 Research Spec**!
- Update `cartography/frontier_portals.md` & `verification/AUDIT_LOG.md` with final verdict + SHA-256s.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, paths + SHA-256 + verdicts) + `swarm_wait`.
