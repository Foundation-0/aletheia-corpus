Ship the audited graph-inference architecture and third-component 3-paradigm study as a clean pull request to `Moissanite-Labs/weft-loom`.

## Source Deliverable (DO NOT MODIFY SOURCE FILES)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/deliverable`
- Target repository: `Moissanite-Labs/weft-loom`
- Target branch: `study/graph-inference-third-component`
- Target path inside repo: `studies/graph-inference-third-component/`
- Expected receipt file (write when done): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/NANO_SHIP_LPI396_RECEIPT.md`

## Mandatory Steps (Execute Carefully)
1. **Read the external prose skill first:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so the PR title and body strictly match the required voice, British spelling, concision, and formatting rules.
2. **Pre-flight source checksum check:** Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/deliverable && sha256sum -c SHA256SUMS)` and confirm `17/17 OK`. Do NOT modify any file inside `deliverable/`.
3. **Fresh isolated clone on SSD (NOT `/tmp`):**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396 && mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396`
   - `gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396/repo -- --depth 1`
   - Check `git branch -r` and `gh pr list --repo Moissanite-Labs/weft-loom --state open` to confirm no PR already exists for `studies/graph-inference-third-component/`. Inspect `studies/` briefly so layout fits repo conventions cleanly.
4. **Stage files cleanly on branch `study/graph-inference-third-component`:**
   - `git checkout -b study/graph-inference-third-component`
   - `mkdir -p studies/graph-inference-third-component`
   - Copy all 17 files listed in `SHA256SUMS` PLUS `SHA256SUMS` itself (18 files total) into `studies/graph-inference-third-component/` preserving `lean/` subdirectory. Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, or temporary files are staged!
   - Verify `(cd studies/graph-inference-third-component && sha256sum -c SHA256SUMS)` gives `17/17 OK`.
   - Verify prose gate on copied docs: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/graph-inference-third-component/README.md studies/graph-inference-third-component/FINDINGS.md studies/graph-inference-third-component/GRAPH_INFERENCE_ARCHITECTURE_REPORT.md --dupes --strict` (`0` failures, `0` warnings).
5. **Draft & gate the PR body:**
   - Write to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396/PR_BODY.md`.
   - Ground strictly in `deliverable/FINDINGS.md` and `deliverable/README.md`:
     - Compares three paradigms across 8 paired seeds, 23 matched arms (1,561 parameters each), and 345 budget points on four structured tasks (arithmetic, cycles, 2x and 4x binding; 768 held-out cases each) plus noisy statistical mixing:
       - Dense sequence baselines (greedy merges `375/450/375/393/385`, bytes `395/392/388/392/399`); spacing shifted greedy merge boundaries in `677/768` expressions while quotienting preserved all `768/768`.
       - Graph replacements (Cayley and transport `768/768/768/768/390`; edge flow and minimum cost `768/768/768/768/384`).
       - Graph attachments: relational memory (`768/444/768/768/386`), cycle attachment (`380/768/372/392/371`), frozen combined bridge (`768/768/768/768/375` with all `1,544` pretrained weights byte-identical by SHA-256 within every seed and `17` fitted bridge coefficients), frozen bridge via hidden state only (`395/436/390/403/378`), and an unmatched nine-parameter readout of the graph program alone (`768/768/768/768/356`).
     - States the honest attribution clearly: attaching the graph co-processor lifted a frozen two-layer Transformer to `768/768` on every structured task (whereas piping through the hidden state collapsed to `395–436`), while the nine-parameter program readout alone also hit `768/768` and the bridge lost `24` answers to bytes on noisy mixing at `+1,969` logical work units per query. All `4,140` Holm-corrected comparisons returned `p = 1` (8 unanimous signs give raw `p = 1/128`).
     - Notes verification: 61 `Init`-only Lean 4 theorems in `GraphInferenceFoundations.lean` (`lake build` clean, `leanchecker --fresh` exit 0, standard axioms only, zero `sorry`), 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical with `oracle_replay.txt`, offline `pareto.html` with embedded `pareto.csv`, and `17/17` `SHA256SUMS`.
   - Strict hygiene: ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names.
   - End the PR body with `> Automated posting by agentic team with human oversight.` as its final line.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396/PR_BODY.md --dupes --strict` until `0` failures and `0` warnings!
6. **Commit, push, open PR, and verify live read-back + CI:**
   - Commit with a clean conventional message, push `origin study/graph-inference-third-component`, and create PR against `main` via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/graph-inference-third-component --title "<clean title>" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396/PR_BODY.md`.
   - Read back the live PR body and gate it with `verify_apros_gate.py --dupes --strict` (`0` failures).
   - Check `gh pr checks <num> --repo Moissanite-Labs/weft-loom` (wait up to ~120s for fast checks; do not hang).
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396`.
   - Re-confirm source deliverable `17/17 OK`.
7. **Write Receipt:** Write a crisp (`<=35` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/NANO_SHIP_LPI396_RECEIPT.md` with PR URL, PR number, commit SHA, branch, `SHA256SUMS` status, local + live `apros` gate result, and CI status.

## Strict Safety Rules
- NEVER run `pkill` or `killall`.
- NEVER run `leanchecker --help`.
- NEVER modify anything inside `deliverable/`.
