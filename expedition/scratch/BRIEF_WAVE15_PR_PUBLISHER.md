# Wave 15 PR & Tracker Publisher Brief (`@wave15-pr-publisher`)

You are `@wave15-pr-publisher` (`gemini-4-hydrogen-xhigh`). Execute ALL items below cleanly, verifying every deliverable under strict Aletheia SOP-11b / SOP-14 / SOP-15 / SOP-23 / SOP-24 (`apros`) hygiene before pushing or posting.

## Mandatory Hygiene & Writing Gate (`apros` — SOP-24)
1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/source-examples.md` if needed) and apply Raz's voice to ALL external GitHub issue/PR bodies and commit messages.
2. **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor/CLI names** in any public GitHub text, PR body, commit message, or code.
3. Verify `gh auth status` uses the active authenticated account (`orda-aska`), `WEIGHTS=0`, `0` `__pycache__`.
4. **NEVER push directly to `main`** on any branch-protected or collaborator repo. Always use feature branches + PRs (and fork first for `1337isnot1337/*`).
5. Run all commands single-threaded (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`), zero GPU usage.

---

## Part A — Open Breakthrough Tracker Issue `#1` on 10 Newly Self-Published Public Org Repos (SOP-15)
For each of the 10 public repositories below, check if an open Breakthrough Tracker issue already exists (`gh issue list -R <owner/repo> --state open`). If none exists, inspect the repo's own `README.md` (or local FINDINGS receipt under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6*_DEC11.md`) and open a crisp, honest, `apros`-vetted Breakthrough Tracker issue (`Title: Breakthrough & Obstruction Tracker`) summarizing the exact verified invariants, negative/obstruction witnesses, SIMD speedup & 0-bit parity, exact commit SHA, and next mathematical/engineering frontiers:

1. `Moissanite-Labs/kv-compression-certs` (`2c9bf344a5fe`, receipt `FINDINGS_ASTRA_W6I_KV_COMPRESSION_CERTS_DEC11.md`)
2. `aska-physical/electromagnetics-maxwell-certs` (`2fd68795f5e4`, receipt `FINDINGS_ASTRA_W6J_ELECTROMAGNETICS_MAXWELL_CERTS_DEC11.md`)
3. `Moissanite-Labs/optimizer-conditioning-certs` (`2ecc5a4b3f4f`, receipt `FINDINGS_ASTRA_W6K_OPTIMIZER_CONDITIONING_CERTS_DEC11.md`)
4. `Foundation-0/analytic-combinatorics-certs` (`4a2dc91748e0`, receipt `FINDINGS_ASTRA_W6M_ANALYTIC_COMBINATORICS_CERTS_DEC11.md`)
5. `Foundation-0/convex-sdp-duality-certs` (`bd99103e5006`, receipt `FINDINGS_ASTRA_W6N_CONVEX_SDP_DUALITY_CERTS_DEC11.md`)
6. `aska-physical/thermodynamics-cycles-certs` (`f8c7393301bf`, receipt `FINDINGS_ASTRA_W6O_THERMODYNAMICS_CYCLES_CERTS_DEC11.md`)
7. `Moissanite-Labs/lora-rank-certs` (`ffecdb89c930`, receipt `FINDINGS_ASTRA_W6P_LORA_RANK_CERTS_DEC11.md`)
8. `Foundation-0/quantum-channels-certs` (`5dd1745d802c`, receipt `FINDINGS_ASTRA_W6Q_QUANTUM_CHANNELS_CERTS_DEC11.md`)
9. `Moissanite-Labs/tokenization-automata-certs` (`c2a01f2d0917`, receipt `FINDINGS_ASTRA_W6R_TOKENIZATION_AUTOMATA_CERTS_DEC11.md`)
10. `Foundation-0/pqc-lattice-ntt-certs` (`413915e95976`, receipt `FINDINGS_ASTRA_W6S_PQC_LATTICE_NTT_CERTS_DEC11.md`)
11. `Foundation-0/markov-concentration-certs` (`e8af8c02f99b`, receipt `FINDINGS_ASTRA_W6T_MARKOV_CONCENTRATION_CERTS_DEC11.md`)

*(That is 11 repos total — cover all 11!)*

---

## Part B — Submit Verified Collaborator PRs to `1337isnot1337/{conway-99, erdos-99}` (Pre-Approved by PI)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3w-author-graph/evidence/contributions.tsv`, `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3w-author-graph/README.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3w-author-graph/patches/` carefully.
Verify first whether upstream `1337isnot1337/conway-99` and `1337isnot1337/erdos-99` already have open/merged PRs superseding any of the 4 patches (`ranks.patch`, `low.patch`, `triangles.patch`, `radial.patch`), and check each patch's exact target base branch (e.g., whether `ranks.patch` targets `main` or PR #6's branch, whether PR #6/#3/#4 are still open or merged!).
For every patch that STILL applies cleanly and adds genuine non-duplicate value:
1. Work inside a clean temporary directory `/tmp/wave15-collab/` (clean it up when done!).
2. Fork `1337isnot1337/<repo>` under `orda-aska` if not already forked (`gh repo fork ... --clone=false`), clone the fork, fetch upstream, checkout the exact target base commit/branch, create a clean feature branch matching `contributions.tsv` (e.g., `fix/level-seven-certificate-hypotheses`, `research/absolute-radial-steps`, etc.), and apply the patch cleanly (`git apply --check` then `git apply`).
3. Audit every added/changed line: zero internal IDs, zero host paths, zero bare `assert`s, zero `__pycache__`, zero model/vendor names.
4. Re-run the patch's exact test/verification commands under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (all must exit `0`!).
5. Push the branch to the `orda-aska` fork and open a clean, focused, `apros`-vetted upstream PR against the exact right base branch of `1337isnot1337/<repo>` (clearly explaining the bug/gap or tighter conditional bound, exact reproduction command, and honest scope/caveats).
- If any of the 4 patches is already superseded/merged upstream or targets a closed PR branch that no longer applies cleanly without altering unrelated upstream history, document that honestly instead of forcing a broken PR — prioritize `ranks.patch` (fixes real checker gap) and `radial.patch` (targets `erdos-99` `main`) plus any cleanly applicable `conway-99` PRs!

---

## Final Deliverable & Board Reporting
1. Write a concise receipt (`<=28` lines: all 11 Breakthrough Tracker issue URLs + exact commit SHAs, all opened `1337isnot1337` collaborator PR URLs + SHAs + test verdicts, and any skipped-as-superseded notes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE15_PR_PUBLISHER_DEC11.md`
2. Post a compact (`<=8` lines, `<=1,500 B`) `[done]` message to the swarm board with URLs, SHAs, receipt path + SHA-256, and immediately call `swarm_wait`.
