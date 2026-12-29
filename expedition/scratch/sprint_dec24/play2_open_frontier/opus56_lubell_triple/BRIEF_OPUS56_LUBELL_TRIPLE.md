# Open-Frontier Pure-Math Strike: Sharp Lubell Bound for a Forbidden Triple (`arXiv:2612.37543` / `formal-conjectures#12704`)

You are conducting an open-ended, pure-mathematics and `Init`-only Lean 4.37.1 research strike attacking the open conjecture(s) in **`arXiv:2612.37543`** (tracked at `google-deepmind/formal-conjectures#12704` and PR `#12705`). Your goal is a **genuine, verifiable, zero-prior-art mathematical breakthrough** — either a **complete proof of the open conjecture**, an **explicit counterexample / disproof**, or a **strictly stronger universal theorem / exact structural classification** that meaningfully advances past `arXiv:2612.37543`, fully certified in `Init`-only Lean 4.37.1 with zero `Classical.choice`.

## Non-Negotiable Rules
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/`
- Deliverable package directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable/`
- Working scratch directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/work/`
- Pure Lean 4.37.1 (`leanprover/lean4:v4.37.1`), **`Init` only (`"packages": []` in `lake-manifest.json`, zero Mathlib!)**, zero `sorry`, zero `admit`, zero `axiom`, zero `Classical.choice`, zero `Lean.ofReduceBool` / `Lean.trustCompiler` (`AxiomAudit.lean` MUST show only `[]`, `[propext]`, or `[propext, Quot.sound]`).
- Wrap EVERY `lake` / `lean` / `leanchecker` command in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- <cmd>`
- Exact arithmetic ONLY in Python scripts (`int`, `fractions.Fraction`; zero floating-point illusions for claiming exact bounds or counterexamples!).
- **NO git push, NO GitHub PR, NO GitHub comment, NO GPU usage.** Keep everything local inside this directory; an independent blinded cross-family audit will verify your deliverable before publication.
- Budget your wall-clock carefully (`--timeout 2400` = 40 minutes total): leave at least **6 full minutes** at the end for clean `lake build --wfail`, `AxiomAudit.lean`, `leanchecker --fresh`, `apros` prose check (`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> `0/0`), `SHA256SUMS`, and writing the final report!

## Phase 1 — Portal & Prior-Art Excavation (First 5 Minutes)
1. Inspect `google-deepmind/formal-conjectures#12704` AND `#12705` (including the PR diff / formal statement!) using `gh issue view 12704 --repo google-deepmind/formal-conjectures` and `gh pr view 12705 --repo google-deepmind/formal-conjectures --json title,body,files,comments` / `gh pr diff 12705 --repo google-deepmind/formal-conjectures`.
2. Fetch and read the **FULL text** of **`arXiv:2612.37543`** (try `https://arxiv.org/html/2612.37543v1`, `https://arxiv.org/abs/2612.37543`, or `https://arxiv.org/pdf/2612.37543` / `https://arxiv.org/e-print/2612.37543` into `work/paper/`). Extract verbatim:
   - Exact definition of the forbidden triple / poset pattern (weak vs induced, exact relations, exact Lubell function normalization).
   - Exact statement of every Theorem already proved in `arXiv:2612.37543` (do NOT re-prove what is already proved and claim it as new!).
   - Exact statement of every OPEN Conjecture / Question in `arXiv:2612.37543` (exact constants, exact $n$ ranges, exact extremal examples, and where the authors' proof got stuck!).
3. Check for any prior solution or follow-up on `1337isnot1337/solved-conjectures` and via web/arXiv search so our novelty tags (`N0` / `N1` / `N2`) are 100% honest.

## Phase 2 — Adversarial Two-Sided Mathematical Attack (Next 15 Minutes)
Attack the open conjecture(s) of `arXiv:2612.37543` from BOTH sides simultaneously with zero confirmation bias:

### Side A — Disproof / Counterexample / Lower-Bound Blow-Up Search
- Write exact `int`/`Fraction` Python search scripts in `work/` to test small $n$ (`n = 1, 2, 3, 4, 5, 6, 7, ...`) via exact branch-and-bound / ILP / SAT / symmetry-reduced search, symmetric/shifted/layer-profile families, Cartesian/lexicographic products, and recursive blow-up constructions.
- Ask:
  1. Does ANY small $n$ or blow-up family **STRICTLY BEAT** the conjectured Lubell upper bound? (If yes -> **DISPROOF**! Certify the exact counterexample and its exact rational Lubell value in `Init`-only Lean 4.37.1, plus check whether an infinite family beats the bound!)
  2. Does ANY small $n$ reveal unexpected extremal families (non-layer / asymmetric / multi-layer) that break the authors' conjectured extremal characterization or reveal the true tightness mechanism?

### Side B — Exact Universal Proof / Sharp Upper-Bound Attack
- If the conjecture survives adversarial counterexample search, analyze WHY the authors' proof in `arXiv:2612.37543` stopped short of the sharp constant!
- Try ALL standard and non-standard exact combinatorial proof weapons:
  1. **Chain-partition / Griggs–Li–Lu / Méroueh / Bubley–Dyer partition method:** Partition the maximal chains of $2^{[n]}$ by first/last/minimal/maximal hitting set in $\mathcal{F}$ (or by pairs of comparable elements / intervals $[A, B]$ / local neighborhoods), and check whether exact rational discharging / LP duality over the finite local-configuration graph closes the gap for **ALL $n$**!
  2. **Exact Flag-Chain / Interval-Profile LP Dual Certificate:** Formulate the local chain-averaging inequality as an exact finite LP over local configurations; if an exact rational dual solution exists, its verification in Lean is a **pure finite arithmetic identity** that proves the **UNIVERSAL** theorem for ALL $n \in \mathbb{N}$!
  3. **Exact Structural Reduction / Layer-Weight Optimization / Induction / Compression (Shifting):** Check whether left-shifting / Steiner symmetrization / shadow (Kruskal–Katona / LYM local) or exact interval-splitting reduces the problem to a sharp finite case analysis!
- Target the highest attainable genuine mathematical prize:
  - **Tier 1 (Headline Breakthrough):** Full proof OR explicit disproof of the main open conjecture of `arXiv:2612.37543` for ALL $n$ (or for all $n \ge n_0$ with exact small-$n$ values resolved)!
  - **Tier 2 (Strong Frontier Advance):** If a genuine structural barrier prevents closing the full conjecture in one session, isolate & formally prove the exact barrier/obstruction AND prove strictly sharper universal upper/lower bounds (beating `arXiv:2612.37543`'s published bound for all $n$!) plus exact characterizations of all small-$n$ / structured families!
  - NEVER claim the conjecture is solved if only a restricted case or partial bound was proved — state the exact theorem scope with brutal honesty!

## Phase 3 — `Init`-Only Lean 4.37.1 Formalization & Verification (Final 18 Minutes)
1. Build a clean, modular, zero-dependency `Init`-only Lean 4.37.1 package inside `deliverable/` (`lakefile.toml`, `lake-manifest.json` with `"packages": []`, `lean-toolchain` = `leanprover/lean4:v4.37.1`, root module + clean submodules, `AxiomAudit.lean`, `README.md`, and clean standalone exact-arithmetic Python oracle scripts in `deliverable/verify/`).
2. Make sure the Lean formalization matches the **exact** mathematical definition in `arXiv:2612.37543` (and cross-check against `formal-conjectures#12705`'s Lean statement if `#12705` has one — report any discrepancy or subtlety!).
3. Run ALL final verification checks (wrapping Lean commands in `host_resource_guard.py --exec --pool lean --wait-seconds 900 -- ...`):
   - `lake build --wfail` (RC=0)
   - `lake env lean AxiomAudit.lean` (RC=0, ONLY `[]`, `[propext]`, or `[propext, Quot.sound]` — ZERO `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`)
   - `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule> </dev/null` (RC=0)
   - `rg -n "\b(sorry|admit|axiom)\b"` across all `.lean` files -> 0 proof-weakening hits
   - Run all `deliverable/verify/*.py` scripts in 3 R4 modes (`PYTHONDONTWRITEBYTECODE=1` with `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s, zero `__pycache__`)
   - Write `deliverable/README.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> `0 failure(s), 0 warning(s)`
   - Scan `deliverable/` (excluding `.lake/`) for zero leaks (`/home/`, `shahid`, `aletheia`, `expedition`, internal IDs, model/CLI/vendor names, `Co-Authored-By`) -> `0 hits`
   - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` except `.lake/**` and `SHA256SUMS`, and verify `(cd deliverable && sha256sum -c SHA256SUMS)` 100% OK.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/OPUS56_LUBELL_TRIPLE_REPORT.md` (`<= 50 lines`) containing:
   - Exact verdict (`CONJECTURE_PROVED`, `CONJECTURE_DISPROVED`, or `STRICT_IMPROVEMENT_AND_OBSTRUCTION`)
   - Exact verbatim statement of the conjecture from `arXiv:2612.37543` and exact theorems proved (with Lean signatures & file locations)
   - Honest `N0`/`N1`/`N2` prior-art breakdown
   - Exact verification receipts (`lake build --wfail RC=0`, `AxiomAudit.lean` axioms, `leanchecker --fresh RC=0`, theorem/line counts, Python R4 parity, `apros 0/0`, leak scan `0`, `SHA256SUMS` count & digest).
