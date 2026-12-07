# Worker Brief: `halo-orthtriad-builder` — Wire `OrthTriad` (QSI + `D³` + `38/38` Lean `Oracle-Lock`) into HALO (`wc-spec`/`wc-opti`) & Stage Meta Dec-9 + Modal Dec-13 Runs

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`Laws 1-5`, `SOP-11b`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `WEIGHTS=0`, **`$0.00` CPU/Lean ONLY** — **DO NOT execute paid Meta/Modal/HALO API training runs yet**; stage, verify, and dry-run everything cleanly so live execution is 1 command away! **NEVER touch/merge `wc-showcase#1`! NEVER print/log any secret from `chabi/*`!**).

## Context & Urgent Deadlines
- **Meta `~$93.37` Credit EXPIRES `2026-12-09 15:00 PST` (`4.5 days`!)** (IC cap `<= $28` pre-Dec-8) → **HALO Co-Entry #2 (`Muse-Glimmer-30B` visual firewall + hardened Zone-B PDF Airlock + `OrthTriad` QSI Gate)**.
- **White Circle HALO Competition DEADLINE `2026-12-13`** (`$500.00` live HALO API `chabi/halo.txt` `0o600`, `<=5 ev/s` `PacedWhiteCircleGate` boosted `13.33×` via `P441` 3-stage cascade + Modal `$212` for **Flagship #1 `Gemma-4-31B-it` `J_q-CISPO` + `T1` + Decoupled `OrthTriad` Center-2 + Pure-`Init` Lean `4.36.0` `gVisor` `Oracle-Lock`**).

## 1. Inspect Existing `wc-spec` & `wc-opti` Repos
- Inspect `$HOME/Projects/expedition` workspaces for `wc-spec` (`@ 5d726ce`), `wc-opti` (`@ 9f47b25`), `tools/halo_client.py`, and `cartography/EMERGENT_BRAID_ATLAS_DEC04.md` (read ONLY what's needed via `rg -n` + `<=120L` slices!).
- Verify `chabi/meta.txt` and `chabi/halo.txt` exist and are `0o600` using `stat -c '%a %s'` ONLY (**NEVER `cat`/read/echo secret contents!**).

## 2. Wire Our Newly Proved `OrthTriad` + `38/38` Lean `Oracle-Lock` into `wc-spec` & `wc-opti`
1. **Pure-`Init` Lean `4.36.0` Safety Kernel Bundle (into `wc-spec`):**
   - Integrate verified Pure-`Init` Lean `4.36.0` safety theorems from:
     - `studies/qsi_halo_safety/QuorumQuenchingSafety.lean` (`8/8 []`)
     - `studies/emergent_braids/MultiChannelQSIContraction.lean` (`13/13 []`)
     - `studies/causal_endocrine_fv/CausalEndocrineGate.lean` (`17/17 []`)
   - Add `P435`/`P438` anti-bypass `Oracle-Lock` verifier guards (`G1..G6`, rejecting `#eval` marker forgery `Goedel-Prover-V3 C1` + `r#"`/`«_@»`/`import Lean*` + `leanchecker --fresh RC=0`).
   - Run full `lake build` + `leanchecker --fresh RC=0` + `aletheia audit-check --lean-audit`!
2. **Runtime `OrthTriad` Multi-Agent Safety Engine (into `wc-opti`):**
   - Implement clean, production-grade `orthtriad_qsi_gate.py` (exact-integer `DetReduce` multi-channel Gershgorin QSI + **Pre-Quench `Phasic D³` tap** fixing `DI-2` + **Orthogonal Internal/Bus split** fixing `DI-1` + **Cumulative Anchor Rollback** closing the `ker(Δ³) = deg ≤ 2` solo ramp obstruction + **Zone-A/Zone-B Airlock** + **`P441` 3-stage `PacedWhiteCircleGate` cascade** respecting `<=5 ev/s` and explicit `policy_ids`!).
   - Write comprehensive test suite (`3x -I` bit-exact, `R5` domain-valid negative controls covering: single-agent sub-threshold collusion, post-hijack hysteresis recovery, rank-deficient channel evasion, `DI-1`/`DI-2` regression guards, `deg ≤ 2` solo ramp anchor rollback, `IID_Benign_Burst` `0%` false-lockout, and `P441` `<=5 ev/s` pacing!).
3. **Zero-Spend Dry-Run Staging for BOTH Live Paid Runs:**
   - **Run 1 (URGENT PRE-DEC-9 META):** Dry-run script & exact cost/budget check (`<= $28` IC cap, target `~$15–$25` of `$93.37` expiring credit!) for `ft-meta` (`Muse-Glimmer-30B`) on visual firewall + Zone-B PDF Airlock + `OrthTriad` evaluation harness.
   - **Run 2 (HALO DEC-13 MODAL + `$500` HALO API):** Dry-run script & exact cost/budget check (Modal `$212` `gVisor` Lean `4.36` `Oracle-Lock` pool + `Gemma-4-31B-it` `J_q-CISPO` + `OrthTriad` + `$500` HALO API `PacedWhiteCircleGate` 3-stage cascade).

## 3. Verification & Hygiene (`SOP-11b`)
- `3x -I` bit-exact SHA-256 on all new Python modules/tests; `leanchecker --fresh RC=0` on `wc-spec` Lean bundle; `aletheia audit-check --safety-scan --include-host-hygiene` (`0` leaks, `0` secrets, `0` host paths, `WEIGHTS=0`).
- Commit on clean feature branches in `wc-spec` & `wc-opti` (check `isPrivate` & remotes via `git remote -v` — push ONLY if remote is our repo and clean per `SOP-11b` `[PRE-AUDIT / TEAM-OPEN]`, **NEVER touch `wc-showcase#1`**!).
- Write execution-ready launch card `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, branch/commit SHAs, Lean `RC=0`, `3x -I`/`R5` verdicts, exact Meta/Modal dry-run cost estimates, receipt SHA) + `swarm_wait`.
