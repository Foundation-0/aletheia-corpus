# Brief: `wave9-pr-publisher` (New Public Org Repos Batch 2 — 9 Standalone Repos)

**Profile:** Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory for ALL external writing: repo descriptions, README edits if needed, Breakthrough Tracker issues).
**Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), **0 Lean builds**, **0 GPU usage**, **0 overlap with `wave8-pr-publisher`** (which owns `stepanov`, `ramanujan`, `positivity`, `flash-kv`, `tropical`, `hyperbolic` + `siliquant#147` + `solved-conjectures#1668`), verify `gh auth status` is `orda-aska`. Keep context lean (`<=120L` slices, compact outputs, `0` full-tree dumps).

## Mission — Publish 9 Brand-New Public Org Repositories (`SOP-11b` / `SOP-14` / `SOP-15`)
For EACH of the 9 already-verified local repositories below:
1. Run quick hygiene + integrity gate on the local repo (DO NOT modify verified math/C11/Python code unless a hygiene leak is found):
   - Verify `git status --short` clean, `sha256sum -c SHA256SUMS` passes 100%, `WEIGHTS=0`, `0` secrets, `0` `/home/` paths, `0` internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `Wave *`, `#7xxx`), `0` AI/model/vendor/CLI names in tracked files (`README.md`, code, comments).
   - Run `$HOME/.local/bin/aletheia audit-check <repo_dir>` (1 path argument only, no `-I` flag!).
   - If `README.md` has any hygiene leak, internal ID, or un-`apros` prose, polish it cleanly in Raz's grounded technical voice (`apros`), regenerate `SHA256SUMS`, verify `sha256sum -c SHA256SUMS`, and commit cleanly on `main`.
2. Create the public GitHub repo (check first with `gh repo view <org>/<repo>` in case it already exists — never overwrite!):
   - `gh repo create <org>/<repo> --public --description "<concise apros 1-line description>"`
   - Add `origin` remote (`https://github.com/<org>/<repo>.git`), push `main` (`git push -u origin main`).
   - Open 1 concise Breakthrough Tracker issue (`SOP-15`, `apros` prose, Law-4 novelty tag `N0`/`N1`, exact SHA-256 & key verified invariants — zero internal IDs or model names).

**The 9 Repos (Batch 2 — Strictly Disjoint from `wave8`):**
1. `Foundation-0/diophantine-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4n-diophantine-certs` (`8dade834cb87`, MIT)
2. `Foundation-0/lattice-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4u-lattice-certs` (`ea03f318e106`, MIT)
3. `Foundation-0/matroid-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4s-matroid-certs` (`3b32cfc3bc2c`, MIT)
4. `Foundation-0/knot-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4r-knot-certs` (`218e03d05742`, MIT)
5. `Foundation-0/error-codes-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4v-error-codes-certs` (`0e376ff08c96`, MIT)
6. `Foundation-0/symplectic-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4t-symplectic-certs` (`ecbef4a51590`, MIT)
7. `Moissanite-Labs/speculative-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4y-speculative-certs` (`fc1bd44f564c`, Apache-2.0)
8. `Foundation-0/spectral-flow-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4x-spectral-flow-certs` (`30ce2244cc8f`, MIT)
9. `Foundation-0/transport-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5b-transport-certs` (`506faa261d99`, MIT)

## Deliverable & Exit Protocol (`SOP-17`)
- Write compact receipt (`<=30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE9_PR_PUBLISH_DEC11.md` with exact live repo URLs, commit SHAs, tracker issue URLs, and `aletheia` verdicts for all 9 repos.
- Post `<=8L` / `<=1,500 B` `@coordinator [done]` summary to the swarm board with receipt path & SHA-256, and call `swarm_wait` in the same final turn (`0` `tool_calls=[]`).
