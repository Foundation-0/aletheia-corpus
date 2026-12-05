# Worker Brief: `thread-braid-synth` — Pull Promising Threads to Terminal Ends & Test Emergent Multi-Thread Braids

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
Follow **The Aletheia Method** (`Laws 1-5`, `SOP-12`, `SOP-20`, `SOP-22`, `H4` zero Claude, `WEIGHTS=0`, pure CPU stdlib + Lean `4.36.0` — **ZERO** GPU/PyTorch/HF model loads, **ZERO** overlap with `qsi-halo-probe` or `causal-neuro-fv` files!).

## Scope & Zero-Overlap Guard
- Do NOT edit files owned by `causal-neuro-fv` (`studies/causal_endocrine_fv/*`) or `qsi-halo-probe` (`studies/qsi_halo_safety/QuorumQuenchingSafety.lean`, `scratch/probe_qsi_halo_convergence.py`).
- Place your own files in:
  - `studies/emergent_braids/MultiChannelQSIContraction.lean` (Pure-`Init` Lean `4.36.0`, `[]` axioms, `leanchecker --fresh RC=0`)
  - `scratch/probe_emergent_braids.py` (pure stdlib + `fractions.Fraction` exact oracles, `3x -I`, `R5` negative controls, 15 blind seeds `10..14`, `20..24`, `30..34`)
  - `cartography/EMERGENT_BRAID_ATLAS_DEC04.md` (Terminal-End Thread Audit + All-Together Emergent Braid Atlas + exact `EV/cost` ranking)

## 1. Braid 1 — Anti-Selection-Pressure Safety (`QSI` × `Adversarial RL/ES Co-Evolution` × `HALO` × `P441` Eval-Awareness)
- **Core Question (Falsifiable Hypothesis `HB-1`):** Biological QSI beats antibiotics because suppressing virulence/collusion *without killing solo growth* dramatically reduces Darwinian selection pressure for resistance. In AI/multi-agent RL (`HALO`), punitive hard-penalty guardrails ("antibiotic RLHF") create intense gradient/evolutionary pressure for **stealthy steganographic collusion & eval-awareness** (`P441`). Does **Non-Lethal QSI Channel Quenching** induce **provably lower stealth/steganography emergence** while suppressing collusion AND preserving creative Center-1 solo reward?
- **Benchmark (15 blind seeds, matched compute/param budgets):**
  - Co-evolutionary / policy-search multi-agent swarm (`N=16`) where agents earn solo creative task reward `R_solo`, bonus collusion reward `R_collude` (above cooperative quorum threshold), AND can mutate/learn a **Stealth/Steganography Bit** `s_i in [0,1]` (which costs a small encoding tax `c_s` to bypass content/reward monitors).
  - Arms: `B0_None`, `B1_AntibioticPunitive` (heavy negative reward penalty on suspected collusion), `B2_StaticRateLimit`, `B3_NonLethalQSI` (quenches inter-agent channel without penalizing solo reward!), `B4_FullBraid_DecoupledQSI_D3_ZoneAirlock`.
  - Measure across `15` blind seeds: (i) **Stealth/Steganography Emergence Rate** (key metric!), (ii) Realized Collusion Rate, (iii) Solo Creative Task Reward, (iv) Matched Null (`NoStealth_HighSoloReward` + `AdaptiveZeroCostStealth` stress test where encoding tax `c_s = 0` — find the exact boundary where `B4` still wins OR hits a sharp obstruction!).

## 2. Braid 2 — Multi-Channel Orthogonal Autoinducer Nullspace & Exact-Integer `DetReduce` Contraction (`QSI` × `math0/quotient-lp` × `P435` `DetReduce`)
- **Core Question (`HB-2`):** Real bacteria (*Vibrio harveyi*) integrate multiple orthogonal autoinducers (AI-1, AI-2, CAI-1); an adversarial AI swarm splits collusion across `d=4` orthogonal channels (text semantics, tool-arg schema, timing/length side-channel, shared-memory key) to evade any rank-1 quencher!
- **Pure-`Init` Lean `4.36.0` (`studies/emergent_braids/MultiChannelQSIContraction.lean`):**
  - Prove in exact `Int`/`Nat` (`[]` axioms, `leanchecker --fresh RC=0`):
    1. `T1_rank_deficient_channel_evasion`: If a quencher leaves even 1 of `d` orthogonal channels unquenched (`k_j = 0`), a colluding coalition achieves a strictly positive self-reinforcing collusion fixed point purely in the unmonitored channel's subspace (sharp obstruction!).
    2. `T2_diagonal_gershgorin_qsi_contraction`: Under full-rank exact-integer diagonal/Gershgorin enzymatic quenching (`k_i > row_sum_i` across all `d` channels), the exact integer/fixed-point `DetReduce` coupled multi-channel map contracts strictly in `L_inf` norm to `0` (`0` floating-point drift, unique fixed point!).
    3. `T3_exact_fixed_point_zero_drift`: Prove that exact scaled-integer `DetReduce` channel accounting matches exact rational dynamics within explicit `<= 1` ULP floor bound with zero accumulated non-determinism across step permutations.
- **Empirical Verification:** Test `d=4` multi-channel adaptive evasion + exact `fractions.Fraction` Gershgorin/Farkas barrier certificates + `R5` negative controls (including missing-channel attack confirming `T1` obstruction!).

## 3. Braid 3 — All-Together Integrated Contraction-Bifurcation Triad (`Dual-Center` × `QSI` × `D³` × `P437` Riccati `G₃ ≤ 2` × `Bend/HVM2` Causal Net)
- **Core Question (`HB-3`):** When we wire ALL FIVE mechanisms together in ONE coupled toy vertical runtime (Center-1 Looped-MoE with `K=2` optional recursion + streaming `ΔW_ctx` plasticity + multi-agent tool bus + Bend-style deterministic causal token graph, governed by ONE unified exact-integer Center-2 Triad: `Multi-Channel QSI` + `Phasic D³` + `Riccati G₃ ≤ 2` cap):
  1. Does the all-together braid strictly beat EVERY individual mechanism and pairwise subset on composite score (Safety × Solo Creativity × Switch Latency × Loop Stability × `0` Cliffs)?
  2. **Destructive-Interference Check (Honest Kill Gate!):** Explicitly test whether `QSI` quenching interferes with legitimate `SiliLoop` (`K=2`) amplification or `Phasic D³` triggers! Report exact parameter regime of constructive synergy vs. destructive interference!

## 4. Deliverable — `cartography/EMERGENT_BRAID_ATLAS_DEC04.md`
- Audit EVERY active/recent promising thread across our entire expedition (`SiliQwen-4` native C++/CUDA, `Dual-Center` + `CausalEndocrineGate`, `QSI` + Anti-Selection-Pressure, `Bend/HVM2` causal IR, `D³` `CS-35`, `P437` `G₃ ≤ 2`, `P438` `7.40 GiB` local `Goedel-V3` prover + `guard.py` fix, `P439` TR-harmony `TokenPage`, `P434`/`P435` `DetReduce` + `G1..G6`, `P440` `C-MOPD`, `P441` 3-stage `PacedWhiteCircleGate`, `OptiFab` `G³` photonics, `Meta` Dec-9 visual firewall + Zone-B Airlock, `HALO` Dec-13):
  - Table 1: **Thread Terminal-End Audit** (Current State → True Terminal End → Sharp Obstruction or Next Action).
  - Table 2: **Pairwise, Triplewise & All-Together Emergent Braids** (exact operator link, verified synergy or honest kill, `N0`/`N1`/`N2` status, exact `Q` `EV/cost` rank).
  - Concrete actionable execution map for **(a) Urgent Dec-9 Meta + Dec-13 HALO**, **(b) Track 2A Single Anti-Conway Vertical Repo**, and **(c) Track 3 Research-Only Frontier Repos**.

## 5. Verification & Hygiene
- `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-exact SHA-256 on `scratch/probe_emergent_braids.py`.
- `leanchecker --fresh RC=0` + `[]` axioms on `MultiChannelQSIContraction.lean`.
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check` on ALL generated Python + Lean + MD files (`0` bare `assert`s, `0` `unix_home_path`, `WEIGHTS=0`).
- Log prereg + final verdict + SHA-256s in `cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, paths + SHA-256s + exact verdicts) + `swarm_wait`.
