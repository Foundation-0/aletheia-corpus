# Brief: Ship `OreStrong` (`arXiv:2612.15484` Conjecture 1.1) PR to `Foundation-0/math0` + Post Technical Comment on `google-deepmind/formal-conjectures#12716`

## Role & Standing Approvals
You are an independent engineering shipping agent with full git/`gh` access (standing PI approval for `Foundation-0/math0` PRs and `google-deepmind/formal-conjectures#12716` technical comments).
- **Author identity:** `git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`. ZERO `Co-Authored-By` lines.
- **Task-local fast sparse clone ONLY (NEVER `/tmp`):**
  ```bash
  mkdir -p [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/ship_work
  git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Foundation-0/math0.git \
    [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/ship_work/math0
  cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/ship_work/math0
  git sparse-checkout set studies/cycle-wilf-q71
  ```
- **Mandatory Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR body and `#12716` comment. Run:
  ```bash
  python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>
  ```
  EVERY public markdown file, PR body, and GitHub issue comment MUST pass `0 failure(s), 0 warning(s)` (zero em dashes, Raz's direct causal prose, zero hype/stock intros, zero internal IDs).
- **Zero Leaks / Zero Internal IDs / Zero Model Names:** ZERO `[REDACTED_SECRET:unix_home_path]`, `aletheia`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`, `N0`/`N1`/`N2`, `opus`, `claude`, `astra`, `glm`, `hy4`, `codex`, `Co-Authored-By`.

## Source Deliverable (DO NOT MUTATE SOURCE!)
- Source directory (already 7/7 blinded-audit PASS):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/deliverable/`
  Contains 16 listed files + `SHA256SUMS` (17 files total; zero `.lake/`).
- Optional reference for why-peel insights (do NOT copy internal files into the PR):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/SOP27_WHY_PEEL_ORESTRONG.md`

## Step 1: Ship `Foundation-0/math0` PR (`studies/ore-strong-chromatic-index/`)
1. Inspect `studies/cycle-wilf-q71/` briefly to match repo layout conventions cleanly.
2. Create branch `study/ore-strong-chromatic-index` from `main`.
3. Copy all 17 files (the 16 listed files + `SHA256SUMS`) verbatim from `deliverable/` into `studies/ore-strong-chromatic-index/` inside `ship_work/math0`. Do NOT modify the Lean files or `README.md` (they already passed 7/7 blinded audit, `leanchecker --fresh OreStrong`, `16/16 SHA256SUMS`, and `apros 0/0`!).
4. Verify inside `ship_work/math0/studies/ore-strong-chromatic-index/`:
   - `sha256sum -c SHA256SUMS` -> `16/16 OK`
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict README.md` -> `0/0`
   - Single batched leak grep over `studies/ore-strong-chromatic-index/` -> `0` hits for `[REDACTED_SECRET:unix_home_path]`, `aletheia`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `Co-Authored-By`, `opus`, `claude`, `astra`, `glm-5`, `hy4`.
5. Commit cleanly (author `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By`), verify `git archive HEAD studies/ore-strong-chromatic-index/` extracts with `16/16 SHA256SUMS OK`, push branch `study/ore-strong-chromatic-index` to `origin`, and open PR via `gh pr create` with a crisp, `apros 0/0` PR body summarizing:
   - Scope honesty: Conjecture 1.1 of `arXiv:2612.15484` remains open; this study provides formal universal structural results and exhaustive search evidence rather than a proof of the conjecture.
   - `Init`-only Lean 4.37.1 (`"packages": []`, 381 constants, 253 theorems, axioms strictly `[propext, Quot.sound]`, zero `Classical.choice`, `lake build --wfail` RC=0, `leanchecker --fresh OreStrong` RC=0).
   - Universal blow-up theorem `L_exact (a b c d k : Nat) : StrongColorable (L a b c d) k ↔ (a + c) * (b + d) ≤ k`, `noncomplete_extremal_all_theta` (for every `θ ≥ 4`, connected bipartite non-complete-bipartite extremal graph with `2θ` vertices, `2⌊θ²/4⌋` edges, `ore = θ`, exact `χ'_s = ⌊θ²/4⌋`), general covering pullback `strong_coloring_pullback`, `IsCover.oreBound` / `IsCover.oreBound_of_connected`, and the formalized counterexample `oreBound_needs_surj` (`C₅ → C₅ ⊔ K_{1,4}`).
   - Exhaustive search evidence (`1,572,464` connected bipartite graphs with `θ ≤ 7, n ≤ 15`, `170,158` SAT-tested at `θ = 7, δ ≥ 2, m ≥ 13`, zero counterexamples; extremal censuses for `θ = 4..7`).
6. Verify live PR body passes `verify_apros_gate.py --dupes --strict` (`0/0`) and record initial CI checks (`gh pr checks <num> --repo Foundation-0/math0`, wait up to 60s for checks to register/finish).

## Step 2: Inspect & Post Technical Comment on `google-deepmind/formal-conjectures#12716`
1. First inspect issue `#12716` and ALL existing comments:
   ```bash
   gh issue view 12716 --repo google-deepmind/formal-conjectures --comments
   ```
   Check carefully if any peer has already posted partial results, constructions, or formalizations — if so, acknowledge and credit them explicitly! Also verify `#12716` is indeed `arXiv:2612.15484` Conjecture 1.1 (if the issue number differs or is closed, check carefully and report in receipt instead of posting to a wrong issue!).
2. Draft a concise, humble, technically substantive comment (~14–22 lines) in Raz's voice (`apros 0/0`, zero em dashes, zero internal IDs, zero overclaims):
   - Explicitly open by stating that Conjecture 1.1 of `arXiv:2612.15484` remains open and sharing partial structural results and verification data that may help anyone working on a formalization or proof.
   - Present the exact universal non-complete extremal family $L(a,b,c,d)$ ($C_8$ blow-up with weights $(a,b,c,d,a,b,c,d)$): for every $\theta \ge 4$, taking $(1, 1, \lfloor \theta/2 \rfloor - 1, \lceil \theta/2 \rceil - 1)$ gives a connected bipartite graph that is not complete bipartite, has $2\theta$ vertices, $2\lfloor\theta^2/4\rfloor$ edges, uniform edge degree-sum $\theta$, and exact $\chi'_s = \lfloor\theta^2/4\rfloor$ (with double-cover mechanism doubling both $|E|$ and $\alpha(L(G)^2)$ simultaneously).
   - State the covering-pullback theorem ($\chi'_s(G) \le \chi'_s(H)$ unconditionally for graph covering maps; $\text{OreBound}$ transfers whenever the cover is edge-surjective, in particular whenever $H$ is connected, and fails without surjectivity via $C_5 \to C_5 \sqcup K_{1,4}$).
   - Summarize the computational boundary (`1,572,464` connected bipartite graphs with $\theta \le 7, n \le 15$, `170,158` SAT-tested at $\theta=7, \delta \ge 2, m \ge 13$, zero counterexamples; and the exact extremal lists for $\theta=4,5,6,7$ up to $n=12..16$).
   - Link the live `Foundation-0/math0` PR (`Init`-only Lean 4.37.1, 253 theorems, `[propext, Quot.sound]` only, `leanchecker --fresh` clean).
3. Verify the draft passes `verify_apros_gate.py --dupes --strict` (`0/0`) BEFORE posting via `gh issue comment 12716 --repo google-deepmind/formal-conjectures --body-file ...`, then fetch the live posted comment and verify it ALSO passes `apros 0/0`!

## Step 3: Cleanup & Receipt
- Delete `ship_work/` completely once all live checks pass.
- Write a compact receipt (<= 30 lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/SHIP_ORESTRONG_RECEIPT.md`
  Include: `math0` PR URL, head commit SHA, CI status, `#12716` comment URL, `SHA256SUMS` counts (working tree & `git archive`), leak grep `0`, and `apros 0/0` on `README.md`, live PR body, and live `#12716` comment.
