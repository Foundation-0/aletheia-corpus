# Full Portal, Author-Graph & Interposition Excavation: `cameronfreer/vc-simpler` & `elliotglazer/astra-6-3-math`

Execute a complete, zero-skim Aletheia portal excavation (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-23`, `K-11`, Laws 1–5) on BOTH newly submitted portals AND both authors' full public GitHub/HF/web portfolios.

## Strict Discipline Rules
- **ZERO skimming (`K-11`):** Read the highlighted files AND the entire repositories completely (do not stop at READMEs or line ranges!).
- **Prompt naming discipline (`LPI-108`):** Name your main report **`REPORT_FREER_GLAZER_PORTALS.md`** (NEVER `SOP27_WHY_PEEL_*.md`), and do NOT run `--mark-peeled`, so `LPI-108` automatically triggers an independent post-discovery `SOP-27` Why-Peel on any verified `N1` breakthrough you unlock!
- **HOST GUARD (`K-06`):** **ZERO `lake build`s** (host RAM is tight; inspect Lean 4 files, `lakefile`, `lean-toolchain`, axioms, and `sorry`s statically + write standalone Python exact-$\mathbb{Z}/\mathbb{Q}$ verifiers for any mathematical claims!).
- **HYGIENE & PRIVACY:** Public repos only (`isPrivate==false`), HTTPS clones under `$HOME/.cache/aletheia-work/portal_fg_*` and **`rm -rf` ALL temp clones before exiting**, **ZERO** 3rd-party PRs opened without PI sign-off (`SOP-23`: log upstream candidates in `cartography/UPSTREAM_PR_QUEUE.md` only!), `0` bare `assert`s, `0` `[REDACTED_SECRET:unix_home_path]` path leaks in public/checked files.

## Output Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer/`

## Step 1 — Deep Highlight & Full-Repository Excavation (`SOP-9` + `K-11`)
1. **Portal 1 — `https://github.com/cameronfreer/vc-simpler`**
   - Clone `https://github.com/cameronfreer/vc-simpler.git` into `$HOME/.cache/aletheia-work/portal_fg_vc_simpler`.
   - Enumerate ALL branches (`git branch -a`), tags, recent commits, and ALL open PRs / issues (`gh api` — `SOP-9`).
   - Read **`VCSimpler/FO/DecidableFirstOrderCounterexample.lean`** IN FULL (paying special attention to **lines 27–40** — explain exactly what lives on L27–L40, why it's remarkable, what theorem/counterexample it proves, and how it works!).
   - Read EVERY other `.lean`, `.md`, `.py`, and config file in `vc-simpler` (audit every `sorry`, `axiom`, `native_decide`, `Classical`, vacuity/guard condition, `lean-toolchain`, and `Mathlib` dependency!).
2. **Portal 2 — `https://github.com/elliotglazer/astra-6-3-math`**
   - Clone `https://github.com/elliotglazer/astra-6-3-math.git` into `$HOME/.cache/aletheia-work/portal_fg_astra_math`.
   - Enumerate ALL branches (`git branch -a`), tags, recent commits, and ALL open PRs / issues (`SOP-9`).
   - Read **`smoothings-and-vaught/`** IN FULL (every `.tex`, `.md`, `.lean`, `.py`, `.pdf` — extract text if PDF exists — capture exact theorem statements, proof structure, open questions, and computational verifiers!).
   - Read EVERY OTHER problem/directory in `elliotglazer/astra-6-3-math` IN FULL (`K-11` zero-skim — list every problem, claimed status, verification level, and open obstruction!).

## Step 2 — Full Author-Graph & Nested-Link Excavation (`SOP-10` + `SOP-18`)
1. **Author Graph — `cameronfreer`:**
   - Enumerate ALL public repos (`gh api users/cameronfreer/repos --paginate` filtered `private==false`), non-`main` branches, open PRs, and notable recent activity.
   - Check public Hugging Face (`cameronfreer` if any) and outbound arXiv/web/paper links in `vc-simpler` and top sibling repos (depth 1 -> 2, cycle-safe, public-only, 0 CAPTCHA bypass).
   - Read the highest-signal sibling math/Lean/logic repos (e.g., Lean formalizations, combinatorics, model theory, VC/Sauer–Shelah, computability) cleanly!
2. **Author Graph — `elliotglazer`:**
   - Enumerate ALL public repos (`gh api users/elliotglazer/repos --paginate` filtered `private==false`), non-`main` branches, open PRs, and notable recent activity (e.g., Erdős problems, Lean formalizations, analysis/logic repos).
   - Trace outbound arXiv/paper/website links (depth 1 -> 2, cycle-safe) and read the highest-signal sibling repos in full!
3. Save structured inventories to:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer/AUTHOR_GRAPHS.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer/LINK_DAG.json`

## Step 3 — Turn-0 Domain-Stripped 7-Pillar Interposition (`SOP-19`, `SOP-16`, Law 5)
1. Strip domain labels (`Stage A -> B`) on BOTH highlights AND top sibling repos from both authors to raw mathematical operators (e.g., finite-model decidable counterexamples / Sauer–Shelah shattering / VC-class forbidden submatrices / hypergraph packing / Delsarte-LP duality; Vaught / smoothings / Polish orbit quotients / continuous-vs-discrete bifurcation / analytic-vs-descriptive complexity / Erdős-problem operators).
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` across all 7 Aletheia pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`) for:
   - `cameronfreer/vc-simpler` (`DecidableFirstOrderCounterexample.lean`)
   - `elliotglazer/astra-6-3-math/smoothings-and-vaught`
   - Top 2–3 high-signal sibling findings from `elliotglazer/astra-6-3-math` and both author graphs.
   Save interposition outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer/interpositions.json`.
3. Enforce **Law 5 strictly** (ZERO vocabulary smuggling! Reject false analogies honestly; keep ONLY typed exact-operator transfers, genuine shared obstructions, or concrete mathematical attacks!).

## Step 4 — Stage-1 Exact-$\mathbb{Z}/\mathbb{Q}$ Verification, Sharpening & Contribution Probes (`Laws 2, 3, 4` + `SOP-23`)
1. Audit BOTH highlights (`DecidableFirstOrderCounterexample.lean` & `smoothings-and-vaught`, plus any sibling results in `astra-6-3-math`) for:
   - Any missing edge case, unproved lemma/`sorry`, finite-model bound sharpening, smaller counterexample, exact-$\mathbb{Z}/\mathbb{Q}$ verification gap, or concrete exact-operator bridge to our `Foundation-0/*` work (e.g., finite VC / forbidden-pattern / trifference / quotient-LP / Černý / Riesz / Lean Pure-`Init` counterexample synthesis!).
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer/verify_freer_glazer_probes.py` (`0` bare `assert`s, exact integer/`Fraction` arithmetic, emitting `FREER_GLAZER_PROBES_CERT.json` with SHA-256) to independently verify EVERY finite/combinatorial/exact-$\mathbb{Q}$ claim you test — pass ALL THREE `3× -I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`) AND `$HOME/.local/bin/aletheia audit-check`!
3. Log every genuine `SOP-23` upstream contribution candidate (bugs, sharpenings, filled `sorry`s, smaller counterexamples) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (status `LOGGED_AWAITING_PI_SIGNOFF` — do NOT open 3rd-party PRs!).

## Step 5 — Report, Disk-Backed Ledgers & Cleanup (`SOP-7`)
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer/REPORT_FREER_GLAZER_PORTALS.md` covering:
   - Exact breakdown of `DecidableFirstOrderCounterexample.lean#L27-L40` + full `vc-simpler` audit + `cameronfreer` author graph.
   - Exact breakdown of `smoothings-and-vaught` + EVERY other folder in `elliotglazer/astra-6-3-math` + `elliotglazer` author graph.
   - Domain-stripped 7-pillar interpositions (with honest `N0`/`N1` Law-4 tags & rejected analogies).
   - Exact-$\mathbb{Z}/\mathbb{Q}$ probe findings, sharpest next frontier attacks (concrete steelmanned targets with kill gates!), and `SOP-23` upstream candidates.
2. Append concise portal entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/CONVERGENCE_WEAVES.md`.
3. Run `$HOME/.local/bin/aletheia audit-check` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer/`.
4. Remove ALL temp clones under `$HOME/.cache/aletheia-work/portal_fg_*`.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_freer_glazer_receipt.txt` (`<=32` lines) summarizing: what `DecidableFirstOrderCounterexample.lean#L27-L40` & `smoothings-and-vaught` contain, full repo & author-graph counts (`repos`, `branches`, `open PRs`, `link DAG nodes`), top interpositions & exact-$\mathbb{Z}/\mathbb{Q}$ probe results (with Law-4 `N0`/`N1` tags), `VERIFY_3X_I=PASS`, `CERT_SHA256`, `AUDIT_CHECK=PASS`, top `SOP-23` candidates, and `CLEANUP_OK`.
