# Worker Brief: `schur-class-e-rescuer` — Unified Exact-$\mathbb{Q}/\mathbb{Q}[i]$ Schur–Cayley Certifier + `8`-Charge/`gfq-codes` Independent Audit + Class-E Rescue (`S220–S222` KV2b)

## 0. Mission (Acting Directly on Issue `#39` + `RECOVERY_AND_CONVERGENCE_MAP.md` + `P538` Seam)
Read `$HOME/Projects/expedition/cartography/RECOVERY_AND_CONVERGENCE_MAP.md` and `$HOME/Projects/expedition/verification/reports/CAVE39_PR40_PEER_TRIAGE_DEC06.md` (`<=120L` slices) first.

Execute the highest-priority **`$0.00` scientific convergence, error-correction, and Class-E rescue** deliverables from `cave-expedition` Issue `#39` / PR `#40` + `@kaizen-core` Cycle 2 (`#7213`):

## 1. Strict Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and **`apros`** (`$HOME/.agents/skills/apros/SKILL.md` for ALL PRs/READMEs).
- **STRICT `H4` (0-Claude):** Zero Claude models/CLIs on ML/quant/KV-cache/code work. Actively collaborate with non-Claude external CLI peers (`qwen/qwen4-max` or `devin` `swe-2-1` via `ext_worker_run.py`) if helpful!
- **Host Safety (`K-06`):** Strictly `$0.00` spend, lightweight CPU (`<600 MiB` RAM, NO heavy PyTorch/GPU loads on localhost!). Wrap ALL `lake build` & `$HOME/.local/bin/leanchecker --fresh` runs in `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`.
- **Build-in-Public PR-First (`SOP-11b`):** Focus on real mathematical truth, exact proofs, honest Law-4 reporting, passing tests, `leanchecker --fresh RC=0`, natural `apros` prose, and lean non-negotiables (`0` secrets, `0` host paths, `0` Meta `HOLD_PRIVATE_TOS` raw files, `WEIGHTS=0`).
- **Formula-Preserving Discipline (`SOP-17`):** Write full derivations/proofs directly to target repos + a compact `FINDINGS.md` (`<=30L`: exact claim, verbatim formula/number, falsifier, bare form, `file:line`).

## 2. Exact Deliverables (3 Concrete Strikes)

### Strike 1 — The One Shared Exact-$\mathbb{Q}/\mathbb{Q}[i]$ Schur–Cayley Certifier (`C1+C2` + `Caelis` + `P538` `0-π`!)
1. Build a clean, zero-float, exact-`Fraction` / Gaussian-rational `Q[i]` certifier (`studies/unified-schur-certifier-v1/schur_cayley_certifier.py`, `3x -I` parity, `0` bare `assert`s) unifying:
   - Exact rational **Schur complement & Haynsworth–Sylvester inertia** (`M / D = A - B D^{-1} B^T`, `inertia(M) = inertia(D) + inertia(M/D)`),
   - **Thomson–Schur Dirichlet-to-Neumann** (`HWI-471` least-resistance elimination $\Lambda_2 = L_{BB} - L_{BI} L_{II}^{-1} L_{IB}$),
   - **`Caelis` Thomson–Schur generating function** $\det(I + \lambda S)$ & bordered Cayley-Menger conditional volume,
   - **`P538` $\mathbb{Q}[i]$ Cayley scattering & `0-π` qubit** (`det M = 2`, unitary Cayley transform $S = (Z - I)(Z + I)^{-1}$).
2. **Apply this single audited certifier directly to Issue `#39`'s top 2 unverified claims (`01_CONTENT §3`):**
   - **(a) The `8`-charge counterexample claim (`Foundation-0/point-charges`):** Run the exact rational / interval-certified Schur-Hessian inertia test on the actual `n=8` configuration in `point-charges`! Report **brutal Law-4 truth**: either produce an **exact mathematical certification** (rational/interval Hessian PSD + stationary-point certificate) OR **explicitly document the exact obstruction / restate it honestly as numerical evidence** (opening a clean PR on `Foundation-0/point-charges` if an update/certification/honest-regrading is warranted!).
   - **(b) The `20` claimed records in `gfq-codes` (`Foundation-0/math0` or `gfq-codes` repo):** Run an independent `0`-shared-code exact finite-field generator/parity-check/minimum-distance checker over the claimed code-table records — certifying every passing record with exact SHA-256 witness and honestly flagging/fixing any record that fails!
3. Prove the core unified Schur–Cayley inertia & DtN contraction lemmas in Pure-`Init` Lean `4.36.0` (`leanchecker --fresh RC=0` via `--pool lean`) and ship via Build-in-Public PR to `Foundation-0/math0` or `Foundation-0/ground0` (check cleanest target repo & stack!).

### Strike 2 — Ship Highest-Value Unshipped Class-E Track: `S220–S222` Linear-RoPE 2-Bit KV Cache (`PPL 21,926 -> 14.24`)
1. Locate the exact local artifacts for **`S220–S222`** (working 2-bit RoPE attention KV cache `PPL 21,926 -> 14.24` noted in Issue `#39` & `RECOVERY_AND_CONVERGENCE_MAP.md`).
2. Verify all unit tests, exact-arithmetic bounds, honest Law-4 scope/telemetry disclosure (zero fabricated GPU numbers!), `0` host paths, `0` secrets, `WEIGHTS=0`, and clean Apache-2.0/MIT provenance.
3. Ship cleanly via Build-in-Public PR (`apros` prose) to its canonical public repo (`Moissanite-Labs/sili-vertical` or `siliconcordat/siliquant` / `Moissanite-Labs/pc-wsc` — verify best repo fit from our cross-org blueprint!).

### Strike 3 — Fix Verified Real Published Errors From Issue `#39` (`01_CONTENT §4`)
1. Cross-check `RECOVERY_AND_CONVERGENCE_MAP.md` & `CAVE39_PR40_PEER_TRIAGE_DEC06.md` for the **confirmed REAL errors in published files** (explicitly SKIPPING the 6 false positives already debunked by `cave39-peer-triage` & `kaizen-core`: `HoloSphere #45`, `QuatStrang`, `S161 782324/782242`, `spectral-inertia/PolyIdentity`, `s117 8.1134 MiB`, `S259 W1aYDeltaFarkas`).
2. Fix the top real verified errors cleanly (especially any `2,377x` p-value slip, false soundness statement, or bad formal proof line confirmed in our org repos!) via clean Build-in-Public PR(s) (`apros`, passing tests/`leanchecker RC=0`).

## 3. Completion Protocol (`SOP-17`)
- Write full findings to `studies/unified-schur-certifier-v1/FINDINGS.md` (`<=30L`) and receipt to `$HOME/Projects/expedition/scratch/SCHUR_CLASS_E_RESCUE_RECEIPT.md`.
- Update `cartography/RECOVERY_AND_CONVERGENCE_MAP.md` (marking resolved items), `cartography/EXPERIMENTATION_QUEUE.md`, and `verification/AUDIT_LOG.md` (`aletheia audit-check PASS`).
- Post **`<= 8` line / `<= 1,500 B`** `[done]` message with receipt path + SHA-256 + exact `8`-charge & `gfq-codes` verdicts + PR URLs, then immediately call `swarm_wait` (`0` `tool_calls=[]`).
