# Pure-Neon Dual Verification & PR Staging Brief: Wave 5B (`cloud3_w5` Synchronizing Automata Thresholds + `cloud4_w5` Four-Orbit Super-Vandermonde $p$-Adic Lifting)

You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematical verifier, SOP-27 prover, and PR stager.

## Two Breakthroughs to Verify, SOP-27 Upgrade & Stage Locally (DO NOT PUSH!)

### Track 1: `cloud3_w5` — Exact Reset Thresholds under Arbitrary Forward Interval Maps & Bounded Rotations $\operatorname{rt}(n,k,d) = 1 + \lfloor(n-2)/k\rfloor(1 + (n-k)/d)$
- Sources:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w5_cerny_synchronizing_automata/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w5_cerny_synchronizing_automata/PART2_PYTHON.md`
- Verify Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, `leanchecker -v` & `--fresh` PASS, axioms `⊆ [propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`).
- Run `3x R4` exact Python (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, 0 floats, positive + negative controls).
- Quick SOP-27 peel: verify the $k=d=1$ Černý reduction $\operatorname{rt}(n,1,1) = (n-1)^2$ explicitly in Lean if not already named, and inspect sharpness when $d \nmid (n-k)$!
- Stage `/tmp/pr_math0_synchronizing_interval_automata` (`branch: feat/synchronizing-interval-rotation-reset-thresholds`, under `studies/synchronizing-interval-automata/`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `apros` voice, ZERO leaks, ZERO `.olean`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w5_cerny_synchronizing_automata/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.

### Track 2: `cloud4_w5` — Four-Orbit Super-Vandermonde Theorem & All-Depth $p$-Adic Lifting Classification ($D_q(X) = q^{10}abcd\Delta(X)R_q(X)$)
- Sources:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w5_hankel_wronskian_padic_cubic/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w5_hankel_wronskian_padic_cubic/PART2_PYTHON.md`
- Verify Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, `leanchecker -v` & `--fresh` PASS, axioms `⊆ [propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`).
- Run `3x R4` exact Python (0 bare `assert`s, 0 floats, positive + negative controls including both $p=5$ boundary witnesses $(5,40)$ and $(15,30)$).
- Quick SOP-27 peel: check the 5-adic / $p$-adic lifting wall when $p=2$ or $p=3$ and verify the general positive Hankel specialization!
- Stage `/tmp/pr_math0_four_orbit_super_vandermonde` (`branch: feat/four-orbit-super-vandermonde-padic-lifting`, under `studies/four-orbit-super-vandermonde/`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `apros` voice, ZERO leaks, ZERO `.olean`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w5_hankel_wronskian_padic_cubic/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.

## Final Turn
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for both PR bodies. Validate both `HEADLINER_ENTRY.json` against `build_site.check_records` if present. Call `post_message` (`<=8L`, `<=1500 B`) starting with `@coordinator [done]` with exact theorem counts, axiom status, SHA-256s, staged paths/branches/commits, and `LPI174_ESCALATE: YES/NO`, then call `swarm_wait`.
