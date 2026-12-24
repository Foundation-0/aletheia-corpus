# Astra Build 2 (`PRODUCTION_SYSTEM`): Hone-X v3 24-Byte Persistent Non-Erasable State & Dormant Stability Controller Ablations

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Moissanite-Labs/hone#11 (feat/hone-x-v3) reproducing and curing the 9-byte ABCDEFGIL state-erasure vulnerability via a 24-byte persistent non-erasable state architecture with torch.compile 0-graph-break parity, plus falsifiable matched-null CPU ablations of delta-3 depth-jerk braking and Ashby ultrastable double-loop regime-shift control.
WHY_FRONTIER_ULTRA: Constructing a compact 24-byte byte-stream state transition algebra that provably resists minimal adversarial suffix erasure while remaining PyTorch Inductor compile-clean and beating generic recurrent/window baselines by >=10 points at <=15% latency overhead requires deep dynamical systems, semigroup/automaton memory theory, and PyTorch compiler expertise.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; directly cures an empirically discovered live erasure vulnerability in the published Hone-X v3 production architecture and tests two dormant control mechanisms under strict falsifiable kill-gates.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Branch (IN-PLACE CONDENSED PR):** `[REDACTED_SECRET:unix_home_path]/Projects/hone-v3` on branch `feat/hone-x-v3` (`Moissanite-Labs/hone#11`). First check `gh pr view 11 --repo Moissanite-Labs/hone --json state`: if `OPEN`, push cleanly in-place to `feat/hone-x-v3` (do NOT open a second PR!). Only if `#11` is already `MERGED`, create ONE clean branch off `origin/main` and open ONE condensed PR.
- **CPU-ONLY & TIGHT RAM (`< 1.5 GiB`):** Local RTX GPU has Xid 119 — set `CUDA_VISIBLE_DEVICES=""` on ALL commands and NEVER call CUDA! Keep peak RAM strictly `< 1.5 GiB` (use compact byte-level synthetic benchmarks and model slices, NOT full 50M-param multi-GB training). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/pytest.
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`HWI-*`/`Track S*`), natural `apros` prose on commits/PR/docs.
- **Reference Context:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_ASTRA_F9_RUT_BREAKOUT_HISTORIA_DEC12.md` (Hone-X v3 `ABCDEFGIL` erasure section) and inspect `[REDACTED_SECRET:unix_home_path]/Projects/hone-v3`.

## Core Technical Deliverables
1. **Reproduce & Cure the 9-Byte `ABCDEFGIL` State-Erasure Vulnerability (`Hone-X v3` -> 24-Byte Persistent State):**
   - Reproduce the exact minimal 9-byte `ABCDEFGIL` erasure witness on stationary `HX03` as an automated failing-on-legacy / passing-on-repaired regression test (showing explicitly why `99.12%` 128-byte address coverage still allowed total state erasure in 9 bytes!).
   - Design, mathematically characterize, and implement the **24-byte persistent non-erasable state** architecture (e.g., orthogonal/partitioned persistent slots + write-gated/conservative retention invariants or dual-timescale algebraic state — choose the cleanest mathematically exact design that fits in 24 bytes per state!).
   - **Inductor / `torch.compile` Cleanliness:** Preserve all existing F7 Inductor compatibility fixes (`where` guard, zero Dynamo in-place STE alias bug, `0` graph breaks under `torch.compile(..., backend="inductor")` on CPU, matching eager forward & backward gradients to `< 1e-6`).
   - **Falsifiable Kill-Gate Benchmark (Matched Nulls & Generic Controls):**
     - Evaluate the 24-byte persistent state against generic controls (legacy `HX03` 9-byte-erasable state, rolling-window byte baseline, and matched-parameter standard recurrent/EMA control) on long-context recall under adversarial distractor bursts (including `ABCDEFGIL` and random/adversarial suffix attacks) AND matched shuffled/null controls:
       - **Long recall:** target **`>= 90%`**,
       - **Margin over generic controls:** target **`>= +10` percentage points**,
       - **Latency overhead:** target **`<= 15%`** per step vs legacy state,
       - **Adversarial erasure resistance:** `ABCDEFGIL` and length-`<= 64` adversarial suffix attacks MUST NOT collapse persistent prefix memory!

2. **Falsifiable Ablation of Two Dormant Stability Mechanisms (Strict Honesty — Keep Only Winners!):**
   - **Mechanism A — Third-Difference ($\Delta^3$) Depth-Jerk Braking:**
     - Implement and benchmark $\Delta^3 h_t = h_t - 3 h_{t-1} + 3 h_{t-2} - h_{t-3}$ depth-jerk braking across recurrent/layer depth iterations on high-frequency Nyquist ping-pong / oscillatory instability stress tests, compared directly against matched controls (undamped residual, first-difference $\Delta^1$ friction, second-difference $\Delta^2$ acceleration damping, and EMA).
     - Quantify oscillation energy reduction, ping-pong suppression factor, and clean non-oscillatory accuracy/convergence overhead. Wire into optional/default `Hone-X` path ONLY if it cleanly beats matched $\Delta^1/\Delta^2$/EMA controls; otherwise document the exact obstruction/tradeoff honestly!
   - **Mechanism B — Ashby Ultrastable Double-Loop Slow Controller:**
     - Implement a fast operational loop paired with a slow essential-variable homeostatic step-function controller that re-parametrizes step/gain/gate parameters only when essential stability variables breach bounds under abrupt regime shifts.
     - Benchmark against single-loop adaptive / gradient / EMA baselines under sudden synthetic distribution shifts (measure shift-recovery steps — kill-gate: `<= 0.5x` recovery steps with matched-null no-shift stability check!). Again, promote ONLY if it genuinely beats matched controls; report exact numbers honestly either way!

3. **Full Verification & In-Place Shipping:**
   - Run the complete existing + new test suite in 3 isolated modes (`CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest ...`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library modules).
   - Verify `torch.compile` CPU `0` graph breaks + eager-vs-compiled grad parity + existing backward compatibility on `Hone-X v3` tests.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
   - Push cleanly in-place to `Moissanite-Labs/hone#11` (`feat/hone-x-v3`, or 1 condensed PR if `#11` is already merged).

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B2_HONEX_PERSISTENT_STATE_DEC12.md` with: PR URL + commit SHA, exact 24-byte persistent state benchmark table (recall, control margin, latency overhead, erasure resistance, `torch.compile` parity), honest matched-null verdicts for $\Delta^3$ depth-jerk braking & Ashby double-loop control (WIN vs OBSTRUCTION with exact numbers), and 3-mode + `audit-check` verification receipts.
