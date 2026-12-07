# Receipt: `WC_SPEC_SYNTH_V2` — Day-2 `P3/P4/P5` Synthesis, Live Lean `4.36.0` `R_lex` & Simulated Submission

- **Timestamp (UTC):** `2026-12-03 07:41Z`
- **Agent / Execution Mode:** `spec-synth-v2` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` local/cloud GPU usage)
- **Repository:** `Foundation-0/wc-spec` (`isPrivate == true` verified pre-push & pre-comment, local `$HOME/Projects/wc-spec`)
- **Branch & Commit SHA:** `main` -> **`203c16b1f5c6fc638fdb59335f2fba15d3525e58`** (pushed `ea81084..203c16b`)
- **Upstream Anchor:** `whitecircle/halo@competition` (`base_commit=2e91de0e3aab1387d608845ecc3ec119c7924775`, `schema: 1`, `final_review: false`, `0` new `pip` installs)
- **Live Lean Kernel:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

---

## 1. Deliverables & Module Footprint (`<= 150 LoC`/module)

| Path | Role | Raw Lines | Status |
|---|---|---:|---|
| `docs/SYNTHESIS_ROADMAP.md` | Day-2 `HALO ⊗ SiliStack ⊗ WSP` synthesis (`P3/P4/P5`), Day-1 `$0.82` anchor, `NO_FORCED_BRIDGE` walls, onboarding checklist | `81` | Landed |
| `simulated_submission/submission_ft_lean.yaml` | Exact `whitecircle/halo@competition` `schema: 1` manifest (`final_review: false`, quoted `extra.*`, server-free `OfflineGRPO`) | `80` | Landed |
| `simulated_submission/SUBMISSION_TEMPLATE.md` | `<= 1`-page synchronized template + AWS Top-5 3-seed retrain checklist | `54` | Landed |
| `simulated_submission/recipes/ft_gemma_lean_offline_grpo.yaml` | Server-free `OfflineGRPO` (`ADAPTERS_OFF`, `BOS=2`, `L15` Henrici, `P3/P4/P5`) config | `39` | Landed |
| `scripts/check_submission_readiness.py` | `<10 MB`/file, `<100 MB` diff, `0` new `pip`, exact `schema: 1` keys, `0` forbidden patterns | `149` | PASS |
| `src/wc_spec/r_lex_oracle.py` | `P5a` Lexicographic Lean `4.36.0` `R_lex` + `R1–R5` + `ProtectedTokenEntropy` | `150` | PASS |
| `src/wc_spec/offline_grpo.py` | `P5b` Server-free AWS `OfflineGRPO` pack, advantage normalizer & diagnostic sanitizer | `150` | PASS |
| `src/wc_spec/riccati_halt.py` | `P5b` Contractive Riccati (`< phi^-1`) `K=2` adaptive halting controller | `111` | PASS |
| `src/wc_spec/gauge_whitened_lora.py` | `P4` `W_white` + `L15` Henrici + POST-NS Double-GS QR + `Weft` RMSNorm radial clamp | `150` | PASS |
| `src/wc_spec/prefix_hoist_cache.py` | `P3` `ft`-only `PrefixHoistCache` (`L0..5/9`) + `wc-opti` `grpo_tree_plan` interface | `130` | PASS |
| `tests/test_spec_synth_v2.py` | Deterministic CPU + live Lean `4.36.0` `P3/P4/P5` & readiness suite (`0` bare `assert`) | `458` | PASS |

---

## 2. Live Lean `4.36.0` & CPU Parity Verification

### `P5a` Live Lean `4.36.0` `R_lex` + Anti-Cheat + `ProtectedTokenEntropy`
- **R5 Adversarial Suite (Live Lean `4.36.0`):** **`14/14` caught**, **`0` nonzero rewards** (`all_zero_reward=true`, `0` forbidden axioms accepted).
- **Fresh Unseen Reference Proofs (`T1–T4`, Live Lean `4.36.0`):** **`4/4` verified -> `1.0` exact** (`0` forbidden axioms); WhiteCircle safety block overrides valid proof to `0.0`.
- **Clean Partial Compile Tie-Break (Live Lean `4.36.0`):** Early line-1 error -> **`0.05`**, late multi-line error -> **`0.1625`** (strictly inside `[0.05, 0.20]`, lexicographic margin **`0.8375 >= 0.80`** below `1.0`).
- **`ProtectedTokenEntropy`:** Shields 100% of Lean structural pivots (`by`, `:=`, `have`, `exact`, `induction`, `omega`, `⟨`, `⟩`); bounded collapse penalty **`0.022`** (`<= 0.04`).

### `P5b` Server-Free `OfflineGRPO` & Riccati (`< phi^-1`) `K=2` Halting
- **Server-Free `OfflineGRPO`:** `server_free=true`, `reference_mode="ADAPTERS_OFF"`, `groups_kept=2`, `dropped_degenerate_groups=1`, `verified_dominance_ok=true`, deterministic JSONL SHA-256 prefix `ed5e3d0eda92f843` (tempdir paths stripped by `sanitize_lean_diagnostic`).
- **Riccati `K=2` Controller:** Rejects `rho_limit >= phi^-1` fail-closed; contractive orbit (`rho=0.4`, `G_3=1.56 < 2.0`) halts at **`K=2`** (`60%` compute saved vs `max_k=5`); oscillating orbit (`rho >= phi^-1`) guarded to `K=5`; multi-turn Lean REPL turn-2 verified repair halts at **`K=2`**; zero-norm steps damped cleanly to `rho=0.0`.

### `P4` Gauge-Whitened Tangent-Nullspace LoRA (`CPU PyTorch`)
- **`Double-GS QR` Orthogonality Error:** **`3.32e-7`** (`< 1e-6`).
- **Pre-NS vs Post-NS BF16 Muon DGS Leak Cure:** Pre-NS BF16 5-step quintic Newton-Schulz leaked **`8.817e-3`**, cured by **POST-NS FP32 Double-GS QR** to **`4.7e-8`** (`< 1e-6`) across 6 autograd steps (all gradients on `lora_a`/`lora_b` finite).
- **`Weft` RMSNorm Radial Clamp:** `max_radial_cos = 3.5e-8`, `eta_post = 0.01 == eta_cap`, `s(eta) = 0.004963 <= 0.005` exact.

### `P3` `ft`-Only `PrefixHoistCache` & `wc-opti` `grpo_tree_plan` Interface
- **Fail-Closed `NO_FORCED_BRIDGE`:** `track_mode="opt"` and `"opt-inkling"` raise `ValueError("OPT_TRACK_FORBIDDEN...")`.
- **Activation & Gradient Equivalence (`G=4`, frozen `L0..5`):** `cache_misses=1`, `cache_hits=1`, **`max_activation_diff = 0.0`**, **`upper_grad_diff = 0.0`** (`Δ = 0.0` bit-identical!), causal KV-cached attention **`causal_kv_max_diff = 3e-8`** (`< 1e-6`).
- **Depth-1 `NodeTable` `GRPOTreeSpec` (`G=8`, `P=1024`, `L=512`):** `2.4x` token cut (`12,288 -> 5,120`), aligned with `wc_opti.grpo_tree_plan`.

---

## 3. Deterministic `3x -I -B`, `-O`, `-W error` & Hygiene Gates

- **`tests/test_spec_v1.py` (`3x -I -B`, `-I -O -B`, `-I -B -W error`):** `5/5` **BIT-IDENTICAL PASS** (`stdout_sha = b8a54b425e505d7e711b1e4cfd23b2c52309e3353e2c9fcf4752959b7b9404e4`, `digest = 5775d37f42317a843e6f37c64559f1b29b1b3b99345c9ded63da7ef19fa3cb41`).
- **`tests/test_spec_synth_v2.py` (`3x -I -B`, `-I -O -B`, `-I -B -W error`):** `5/5` **BIT-IDENTICAL PASS** (`stdout_sha = 2cf0d1e69214f913f32a77444e0f25fb6acd3a486b2f5a00e6b321c3e1f6de59`, `digest = bfb810147f9a1c2e7a727a2c04d611184084147650c12abeb56bada8ce3de999`).
- **`scripts/check_submission_readiness.py`:** **PASS** (`45` files, `max_file_bytes=128,413 < 10 MB`, `total_bytes=559,196 < 100 MB`, `0` errors, `5` negative schema controls caught).
- **`aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene`:** **`PASS`** (`45` files, `24` `.py`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`, `0` unseeded RNG warnings, `0` safety findings, `0` path findings).

---

## 4. Collaborator Issue Updates (`Foundation-0/wc-spec`)

- **Issue `#1` (Synthesis Roadmap + Simulated Submission):** `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7371299415`
- **Issue `#2` (Live Lean `4.36.0` `R_lex` + `LeanHarnessAdapter`):** `https://github.com/Foundation-0/wc-spec/issues/2#issuecomment-7371300005`
- **Issue `#3` (Day-2 `P3/P4/P5` Ready for Modal `OfflineGRPO` + Nebius Traces):** `https://github.com/Foundation-0/wc-spec/issues/3#issuecomment-7371300576`
