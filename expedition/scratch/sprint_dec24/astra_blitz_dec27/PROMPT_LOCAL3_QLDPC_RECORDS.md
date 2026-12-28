# Local Codex Astra Blitz #3: Quantum LDPC World-Record Hunt & Exact Distance Certification (CPU-Only C++ + Standalone `Lean 4.37.1`)

## Mission
Hunt for **STRICT NEW WORLD RECORDS** for the **Unitary Foundation qLDPC Challenge leaderboard** (`[[n, k, d]]` CSS quantum LDPC codes with check weight `w in {6, 7, 8}`) using fast local C++ (`g++ -O3 -march=native`), exact independent Python distance oracles, and standalone `Lean 4.37.1` (`import Init` ONLY, 0 `sorry`, 0 `axiom`, `$HOME/.local/bin/leanchecker --fresh`)!

## Strict Host & Hygiene Rules
- **CPU ONLY, ZERO GPU / ZERO ML TESTING** (`CUDA_VISIBLE_DEVICES=""`).
- Cap threads to **2 threads max** (`OMP_NUM_THREADS=2`, max 2 `std::thread` in C++) so 5–6 parallel local Codex agents run cleanly with >10 GiB RAM free.
- **NO Mathlib `lake build`!** Use standalone `Init`-only Lean 4.37.1 files (`lean` + `lake build --wfail` in a tiny standalone `Init`-only Lake project, `<500 MiB` RAM) and verify every theorem with `$HOME/.local/bin/leanchecker --fresh`!
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/`. Never touch git state outside that folder.

## Step 1: Mine Local qLDPC Prior Work + Live Leaderboard Baseline
1. Inspect existing local qLDPC records and code under `$HOME/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/` (and any Unitary Foundation leaderboard snapshots already in `scratch/sprint_dec24/`) so you do NOT duplicate anything already found!
2. Identify the **strongest open world-record slots** on the Unitary Foundation qLDPC leaderboard (specifically looking for STRICT improvements in `k`, `d`, `kd^2/n`, or lower check weight `w` at matched `[[n, k, d]]`, e.g., weight-6 `n <= 144`, weight-7 `n <= 160`, weight-8 `n in {72, 84, 90, 96, 108, 120, 126, 128, 144, 160, 168, 180, 192}`!). Note: our Cloud #1 thread is already investigating weight-8 `[[126, 42, 8]]` — explicitly hunt OTHER sizes/weights (e.g., weight-6 `[[n,k,d]]`, weight-8 `n=144 / 120 / 108 / 96 / 160 / 168 / 180`, OR strictly better `d >= 10` / higher `k` at `n <= 144` / `n <= 192`!).

## Step 2: Fast C++ (`g++ -O3`) Algebraic Search + EXACT Distance Certification
1. Write a blazing-fast C++ (`g++ -O3`, max 2 threads) search over:
   - **Two-Block Group Algebra (2BGA)** CSS codes over abelian and non-abelian groups $G$ ($|G| \in \{36, 42, 45, 48, 54, 60, 63, 64, 72, 80, 84, 90, 96\}$: cyclic $\mathbb{Z}_\ell \times \mathbb{Z}_m$, dihedral $D_n$, dicyclic, semidirect products $C_p \rtimes C_q$, $S_3 \times C_m$, $A_4 \times C_m$, $C_3 \times D_n$, etc.), AND
   - **Bivariate Bicycle (BB) / Generalized Bicycle (GB) / Lifted Product** CSS codes with exact weight `w = 6, 7, 8`.
2. For EVERY candidate code that beats a leaderboard Pareto point:
   - First check fast BP+OSD / randomized information-set upper bound on $d_X$ and $d_Z$ to kill weak codes in milliseconds.
   - Then run an **EXACT deterministic distance certificate** (exact branch-and-bound / Brouwer–Zimmermann / meet-in-the-middle over $\mathbb{F}_2$ proving NO nonzero $v \in \ker(H_Z) \setminus \mathrm{row}(H_X)$ has weight $< d_X$, and symmetrically for $d_Z$!) — **ZERO heuristic-only distance claims!** (If exact proof for $d \ge 10$ is infeasible in time, prove an exact certified lower bound $d_{\mathrm{cert}}$ AND verify $d_{\mathrm{upper}}$ via explicit min-weight logical operator!).
3. Re-verify EVERY winning code with a **SECOND zero-shared-code pure-Python exact oracle** (`int` bitmasks over $\mathbb{F}_2$):
   - Exact $H_X H_Z^\top = 0 \pmod 2$,
   - Exact $\operatorname{rank}_{\mathbb{F}_2}(H_X)$, $\operatorname{rank}_{\mathbb{F}_2}(H_Z)$, $k = n - \operatorname{rank}(H_X) - \operatorname{rank}(H_Z)$,
   - Exact max row weight $w_X, w_Z$ and max column weight (qubit degree),
   - Exact logical operator witnesses of weight $d_X, d_Z$ + exact low-weight exhaustion certificate!

## Step 3: Standalone `Lean 4.37.1` (`import Init`) Formal Certification + `leanchecker --fresh`
Build a clean standalone `Init`-only Lean 4.37.1 package inside `local3_qldpc_records/deliverable/lean/` proving:
- General CSS orthogonality + group-algebra antipode orthogonality theorem (for general group rings $\mathbb{F}_2[G]$ / bivariate polynomial ideals),
- Concrete machine-checked verification of the winning code's exact orthogonality $H_X H_Z^\top = 0$, exact row/column weights $w$, exact dimension $k$, and explicit logical operator witnesses!
Verify with `lake build --wfail`, `#print axioms` (ONLY standard axioms `propext`/`Classical.choice`/`Quot.sound` or 0 axioms), AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`)!

## Step 4: Deliverable & Receipt
Write a PR-ready `deliverable/` folder with `README.md`, `FINDINGS.md`, `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK), exact parity-check matrices (`json`/`npz`/compact generator spec), C++ + dual Python oracles, Lean 4.37.1 proofs, and a concise receipt at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/ASTRA_LOCAL3_RECEIPT.md`
(Include exact parameters `[[n, k, d]]`, weight `w`, `kd^2/n`, exact comparison vs Unitary Foundation leaderboard, exact oracle receipts, Lean + `leanchecker` RC=0 receipts, `SOP-27` Why-Peel, and honest `N0/N1/N2` verdict!).
