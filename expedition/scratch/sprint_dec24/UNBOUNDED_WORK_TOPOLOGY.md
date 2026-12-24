# Unbounded Work Topology: Dec 24 Breakthroughs -> Cleanest Org & Repo Map (`LPI-321`)

**Principle:** PI freed us from cramming new breakthroughs into legacy repo containers. Optimize for **cohesive mathematical/engineering identity**, **zero grab-bag bloat**, and **minimal repo proliferation**: **2 crisp new repos + 2 surgical reshapes**, leaving all specialized legacy repos focused and unbroken.

---

## 1. Master Mapping Table (Active Dec 24 Breakthroughs -> Natural Homes)

| Breakthrough Pillar (Dec 24) | Action | Target Org / Repo | Why This Exact Boundary (vs. Legacy Container) |
| :--- | :---: | :--- | :--- |
| **P1. Exact-`Q` Algebraic Obstructions & Active Information:** Schur-EIG (`SEIG-1..5`), `S_5 not subset SO(4)` Chirality (`SL_4(Q)` + `SO(5)`/`O(4,G)`), SOS-2SAT Frustration Bridge (`Z >= 0` -> `#viol` LB) | **NEW REPO #1** | **`Foundation-0/exact-obstructions`** | Dumping into `Foundation-0/math0` buries a unified Zero-Mathlib Lean `4.37.1` algebraic theory inside a multi-conjecture grab-bag (`ramanujan`, `covering-min-modulus`); cramming into `quotient-lp-bounds` breaks its discrete-transition-quotient scope. |
| **P1b. Discrete Transition Quotients & Matrix Completion:** `PsdCorrCompletion` (`#29`), `HallGrassmannian` (`#28`), `RevPolytope`, `HodgeCoarseGraining`, `GrandBraid` | **KEEP SHARP** | **`Foundation-0/quotient-lp-bounds`** | Already cohesive around discrete transition quotients, Farkas flows, and PSD/correlation completion; `exact-obstructions` cross-links `PsdCorrCompletion` (`#29`) cleanly via theorem citations (`SEIG-5`, SOS-2SAT). |
| **P2. Multiplicative / Gauge-Invariant Fast-Weight Memory & `PY-Gauge`:** Streaming Ridge/RLS (`Strike 1/1b`), **`Quad-Ridge`** (`phi(k)` breaking the 2-line Additive-Key XOR wall), `DocScope_MTF_L2` / `PY-Gauge` (`Act 5/6`) | **RESHAPE** | **`Moissanite-Labs/weft`** | `weft`'s stated mission IS *"adaptive models that change themselves within bounds you can check."* Do NOT fork a duplicate ML repo; reshape `weft` into 3 clean top-level pillars (`memory/fast_weights/`, `memory/py_gauge/`, `bounds/`) instead of flat `tools/` sprawl. |
| **P3. Hardened Counterfactual Verification Harness:** Opaque-stem `no-network` sandbox (`0555`/`O_NOFOLLOW`), hard-zeroing decoy/equivariance gates, `[floor, ceil]` slice-geomean (`eps=0.05`), `claims-lock`, ATIF telemetry, Prerequisite-DAG scorer | **NEW REPO #2** | **`Foundation-0/counterfactual-harness`** | Standalone, zero-lock-in stdlib verification engine anyone can drop into ML/math/bio benchmarks (like `sysneurobench` + `claims-lock`) without pulling in Aletheia's full multi-agent swarm governance. |
| **P3b. Research Methodology & Swarm Governance:** `SOP-1..29`, `Schur-EIG` experiment router, hooks/profiles, `model_pareto_db`, `aletheia` CLI | **RESHAPE** | **`Foundation-0/aletheia`** | Separates portable verification mechanics (`counterfactual-harness` dependency) from Aletheia's research methodology, swarm orchestration, and Antigravity/Codex/Claude adapters. |

---

## 2. Clean Boundaries for Adjacent Existing Repos (Keep Unpolluted)

- **`Moissanite-Labs/kernels`:** Keep strictly bare-metal CUDA/PTX/AVX-512 kernels; receive fused BF16 + FP32-SRAM `Quad-Ridge` / `S_5` scan kernels ONLY AFTER algorithmic gates clear in `Moissanite-Labs/weft`.
- **`Moissanite-Labs/interp` (`transverse-interp`):** Keep strictly mechanistic & geometric interpretability (`TDT`, `GL(d)` whitened bridging, `PrefixAttentionBypass.lean`, `K Vector` cue-pathway audits); cross-link `PrefixAttentionBypass` to `weft/bounds/` and `counterfactual-harness`.
- **`Foundation-0/verge`:** Keep strictly formal proof search & weakest-theory auditing (`VergeCore` Lean `4.36.0`, Lakatos `M13`, EF compression `M3`, Bloch stability, live `M9` Lean axiom auditor, imported as an optional plugin by `counterfactual-harness`).
- **`[REDACTED_SECRET:private_org_ref]` & `Foundation-0/math0` & `Foundation-0/spectral-inertia`:** Leave `definition` pure arithmetic geometry (`Alpoge`'s definition), `math0` as classical conjecture archive (`ramanujan`, etc.), and `spectral-inertia` as `Q(i)` moment/Sylvester inertia.

---

## 3. Concrete Directory Blueprints for the 2 New Repos & 1 Major Reshape

### New Repo #1: `Foundation-0/exact-obstructions` (Pure-`Init` Lean `4.37.1` + Stdlib Exact-`Q`, Apache-2.0)
```text
exact-obstructions/
  lean/ExactObstructions/
    SchurEig/      # SEIG-1..5 (Woodbury-Schur, 500x-8000x nuisance collapse, GLxOxGL, noise law, PSD saddle)
    Chirality/     # Universal S_5 -> SL_4(Q) kills A_5 + rational SO(5) & O(4, G) embeddings
    Sos2Sat/       # PSD Z >= 0 -> signed 2-SAT UNSAT & #viol >= (-<Z,I+H>)^2 / (8||Z_off||_F^2)
    Audit.lean     # 100% std-3 / [] axiom audit + leanchecker --fresh RC=0
  oracles/         # verify_schur_eig.py, verify_chirality.py, verify_sos_2sat.py (0-float, 3x -I R4, planted faults)
```

### New Repo #2: `Foundation-0/counterfactual-harness` (Pure-Stdlib Python + Optional Harbor Profile, MIT/Apache-2.0)
```text
counterfactual-harness/
  harness/
    sandbox.py     # 0555 RO lock, opaque-stem staging, unshare -rn / no-network exec, purge_agent_scratch, O_NOFOLLOW
    gates.py       # exact-Fraction hard-zeroing decoy/equivariance/pos-ctrl/frame-parity + smoothed slice-geomean (eps=0.05)
    claims_lock.py # migrated from aletheia velocity engine: Lean 4 statement pinning + planted-fault suite + nanoda/M9 hooks
    atif.py        # provider-agnostic stream-json ATIF cached-token/step telemetry + 30d rollup
    prereq_dag.py  # deterministic Tagger/DAG-Scorer verifying dual-layer prose against reader baseline K_1
  tests/           # 3x -I R4 + >= 12 adversarial bypass/tamper controls
```

### Reshape: `Moissanite-Labs/weft` (3-Pillar Adaptive Memory Layout)
```text
weft/
  memory/fast_weights/  # streaming_ridge_rls/, quad_ridge_xor/ (bilinear/Hadamard phi(k) + RMSNorm gauge), baselines/
  memory/py_gauge/      # docscope_mtf_l2/, py_gauge/ (Pitman-Yor dynamic cache + gauge-safe L2)
  bounds/               # causality_checks.py, gauge_invariance_checks.py (wired to counterfactual-harness)
```

---

## 4. Zero-Churn Execution Order (No Legacy Breakage)
1. **Immediate (Today):** Let in-flight `math0` Schur-EIG/Chirality Lean PR finish cleanly if already staged, OR redirect its PR directly into **`Foundation-0/exact-obstructions`** (`0` duplicate effort: one `git mv` of `certificates/schur_eig_and_s5_chirality/` + adding `Sos2Sat/` once `verify_sos_2sat_bridge.py` clears!).
2. **Next (Post-`Quad-Ridge` HF L4 Run):** Land `Strike 1/1b` + `Quad-Ridge` + `Strike 2 PY-Gauge` directly into reshaped **`Moissanite-Labs/weft`** (`memory/fast_weights/` and `memory/py_gauge/`), wired to the new hard-zeroing counterfactual gates.
3. **Post-`LPI-318` (After Opus 5.6 Finishes Plugin Upgrade):** Extract `claims_lock.py` + `strict_io.py` + new `sandbox.py`/`gates.py`/`atif.py` into **`Foundation-0/counterfactual-harness`**, keep thin CLI wrappers in `Foundation-0/aletheia`, and pin `counterfactual-harness` across `weft`, `interp`, and `aletheia-research`.
