# Worker Brief: `gw-qhw-braid-exec` — `EXP-GW-PCWSC-JLENS-COCYCLE-V1` (`38/1`) & `EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1` (`35/1`)

## 0. Mission (Top 2 Unlocks From Portals `P537–P538`)
Read `$HOME/Projects/expedition/verification/reports/PORTAL_GW_QHW_DEC06.md` (`<=120L` slices) and `$HOME/Projects/expedition/scratch/GW_QHW_PORTALS_RECEIPT.md`.
Execute our top two `$0.00` CPU + Pure-`Init` Lean `4.36.0` cross-org braids unlocked from `P537` (Global Workspace / `jacobian-lens`, Apache-2.0) and `P538` (Stanford LINQS 2026 Quantum Hardware):

## 1. Strict Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and **`apros`** (`$HOME/.agents/skills/apros/SKILL.md`).
- **STRICT `H4` (0-Claude):** Zero Claude models/CLIs. Optionally steelman with `qwen/qwen4-max` or `devin` (`swe-2-1`) via `ext_worker_run.py` (`--pool ext-cli:3`).
- **Host Safety (`K-06`):** `$0.00` spend, lightweight CPU (`<500 MiB` RAM, NO heavy PyTorch/GPU loads on localhost!). Wrap ALL `lake build` & `$HOME/.local/bin/leanchecker --fresh` runs in `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`.
- **ZERO-COPY & Clean-Room Attribution:** `P538` is ZERO-COPY; `P537` (`jacobian-lens`) is Apache-2.0 — write 100% original clean-room implementations with honest attribution, zero secrets/host paths, `WEIGHTS=0`.

## 2. Exact Deliverables
1. **Track 1 — `EXP-GW-PCWSC-JLENS-COCYCLE-V1` (`38/1`, `studies/gw-pcwsc-cocycle-v1/`):**
   - Implement & verify clean-room **Unit-Sphere (`Caelis`) Householder Swap Gate + Jacobian-Space Platonic Cocycle** closing all 3 `P537` catches (`A1`: exact Householder involution iff $\|v_s\|=\|v_t\|$, rescuing the `37.49x` blow-up via $\mathbb{S}^{d-1}$ projection; `A2`: strict convex cone vs linear span separation; `A3`: exact midpoint quadrature Jacobian weight eliminating the `56x` `M=111` `fitting.py` bug!).
   - Verify with independent `0`-shared-code exact-$\mathbb{Q}$ oracle (`3x -I`, `0` bare `assert`s) + Pure-`Init` Lean `4.36.0` exact theorems (`leanchecker --fresh RC=0` via `--pool lean`) + lightweight multi-seed numerical ablation on synthetic multi-layer Jacobian transport & matched nulls!
   - Open clean Build-in-Public PR (`apros`) to **`Moissanite-Labs/pc-wsc`** (stacked cleanly on `#5` or off `main` without conflicts!).
2. **Track 2 — `EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1` (`35/1`, `studies/qhw-optifab-cayley-schur-v1/`):**
   - Implement & verify clean-room **$\mathbb{Q}[i]$ Exact Cayley–Schur Scattering Network + `0-π` Qubit Mode-Decoupling Certifier** (extending our unified Schur certifier to complex lossless passive networks: Foster reactance sum, unitary Cayley transform $S = (Z-I)(Z+I)^{-1}$, `0-π` capacitance-matrix $\det M = 2$ & exact $k_{tz}$ leakage sensitivity, Caves quantum-limit noise floor `595/199`, Friis cascade!).
   - Verify with exact $\mathbb{Q}[i]$ `0`-shared-code oracle (`3x -I`, `0` bare `assert`s) + Pure-`Init` Lean `4.36.0` theorems (`leanchecker --fresh RC=0` via `--pool lean`).
   - Open clean Build-in-Public PR (`apros`) to **`aska-physical/optifab`** (conflict-free vs `#30`!) AND stack Pure-`Init` Lean `4.36.0` theorems cleanly onto **`Foundation-0/ground0`** (check latest open PR `#25`!).
3. **Ledgers & Receipt:**
   - Write compact `FINDINGS.md` (`<=30L`) + full receipt `$HOME/Projects/expedition/scratch/GW_QHW_BRAID_RECEIPT.md`.
   - Update `EXPERIMENTATION_QUEUE.md` & `AUDIT_LOG.md` (`aletheia audit-check PASS`, `PYCACHE=0`).
   - Post **`<= 8` line / `<= 1,500 B`** `[done]` message with metrics, Lean counts, PR URLs, and receipt SHA-256 + `swarm_wait`.
