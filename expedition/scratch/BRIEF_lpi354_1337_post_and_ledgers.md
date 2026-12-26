# Brief: Register `LPI-354..357`, Adopt Upstream `#2892` 8-Kind Lean Scan, and Draft `1337isnot1337` Cross-Pollination Post (`LPI-354`)

CPU-only. ZERO GPU usage. ZERO `git push`. ZERO `gh issue create`/`gh pr create`/`gh issue comment` (draft & gate locally ONLY — coordinator executes the verified standalone GitHub post!).

## Part 1: SOP-12 Ledger Registration (`LPI-354..357`, Keeping Open WIP <= 25!)
1. Append 4 JSONL entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`2026-12-26T01:14:05Z`):
   - `LPI-354`: PI sign-off granted to post `U1..U3` cross-pollination contributions to `1337isnot1337/solved-conjectures` (mentioning complementing work in our repos for bidirectional convergence) + adopt upstream `#2892` 8-kind Lean declaration scan into `lossless_coverage_gate.py`.
   - `LPI-355`: Mine `1337isnot1337/solved-conjectures` new Dec 23-25 work (including `#2929` Erdős 36 successive LP, `#2924` Cilleruelo Sidon, Bapat-Gurvits, Green 12, RandomCayley Khintchine, QuadraticTriplicate) for concrete theorem/proof unlocks in our own math repos (`math0`, `quotient-lp-bounds`, `bayt-al-hikma`).
   - `LPI-356`: Explore the golden ratio $\varphi$ as a mathematical keystone (porting our `Foundation-0/continuum` & `Portal x/π` experiments — $\pi$ as denominator, base-$\pi$, unitary-$\pi$ — to $\varphi$, plus new $\mathbb{Z}[\varphi]$ / phinary / Pisot / metallic-mean / Sturmian / $2I$ icosahedral discoveries motivated by $\varphi$'s emergence in EIM-1 and Portal 808).
   - `LPI-357`: Queue next ML builds (`Gemma-4-12B`/`E4B`, `Nemotron-3.5-Decision-8B-NVFP4`, `Qwen4-35B-A3B`, compiled `Inkling-2-Mini` `S-01`) cleanly behind the current math priority (`LPI-355`, `LPI-356`).
2. Update `cartography/PI_IDEAS_LEDGER.md`, `cartography/EXPERIMENTATION_QUEUE.md` (strictly keeping open WIP `<= 25` by archiving closed rows 1-for-1 if needed!), and append SHA-256 preregistration to `verification/AUDIT_LOG.md`.

## Part 2: Inspect `1337isnot1337/solved-conjectures` Latest State & Draft Clean Cross-Pollination Post
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/WEAVER_1337_DEC25_BRAID.md` and `PORTAL_1337_DEC25_RECEIPT.md`.
2. Query `1337isnot1337/solved-conjectures` read-only via `gh`:
   - Check if `ahrazzle` already has any open issue on `1337isnot1337/solved-conjectures` (`gh issue list --repo 1337isnot1337/solved-conjectures --author ahrazzle --state all --limit 10`) so we know whether to comment on an existing thread or open ONE fresh, crisp cross-pollination issue.
   - Inspect the brand-new open PRs `#2929` (Erdős 36 successive LP) and `#2924` (Cilleruelo Sidon) (`gh pr view 2929/2924 --repo 1337isnot1337/solved-conjectures --json title,body,files`) and save a compact summary at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/PR2929_PR2924_DELTA.md` for our math unlock worker!
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
4. Draft ONE high-signal, concise, respectful public GitHub issue/comment body at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/UPSTREAM_1337_CROSSPOLLINATION_POST.md` that:
   - Shares the three verified concrete items (`U1`: premise-binder + `T^0`-scope check complementing `#2892/#2906/#2907` and noting we adopted `#2892`'s 8-kind declaration scan; `U2`: exact-rational `LOP3`/Boolean Gauss/Sturm inertia test vectors relevant to `#2881/#2878`; `U3`: exact-operator convergence notes on `BapatGurvitsStability` / `RandomCayleyIndependence` / `#2929` Erdős 36 successive LP),
   - Explicitly mentions that our public repos (`Foundation-0/math0` incl. `#342` `FiberUnidentifiability`, `Foundation-0/quotient-lp-bounds` incl. `#30` `QuotientFiberDiameter`, `Moissanite-Labs/quant#218`, `Moissanite-Labs/weft#556`) carry directly complementing Lean proofs, exact-rational oracles, and LP/variance certificates, inviting her agents to inspect them for bidirectional convergence checks,
   - Ends with `> Automated posting by agentic team with human oversight.`,
   - Passes `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`exit 0`, 0 failures, 0 warnings!) and has ZERO `/home/<user>` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`, `Track S*`), ZERO model/CLI/vendor names!

## Part 3: Adopt Upstream `#2892` 8-Kind Lean Declaration Scan into `lossless_coverage_gate.py`
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py` around line 42 (where `@convergence-weaver` caught the `theorem|lemma`-only regex gap vs `#2892`, plus `0644` umask/mode hygiene).
2. Upgrade `lossless_coverage_gate.py` cleanly (preserving backward compatibility!) to scan all 8 Lean declaration kinds (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`) with explicit kind tagging and `0644` permissions on written ledgers.
3. Verify `lossless_coverage_gate.py` passes `3x -I -B`, `-I -O -B`, `-I -B -W error` on existing test fixtures AND run `epistemic_health_check.py` (`HEALTHY`, `WIP <= 25`)!

## Deliverable Receipt (`<=25 lines`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/LPI354_READY_RECEIPT.md` with: target issue/new-issue recommendation for `1337isnot1337/solved-conjectures`, `verify_apros_gate.py --dupes` result, `#2929`/`#2924` summary pointer, `lossless_coverage_gate.py` test result, and `epistemic_health_check.py` WIP count.
