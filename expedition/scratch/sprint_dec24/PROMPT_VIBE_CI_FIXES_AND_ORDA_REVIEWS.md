# Batched GitHub Housekeeping, CI Fix, V7 PR Ship & Cross-Silicon x86_64 PR Reviews (Dec 27)

You are an autonomous engineering and verification worker. Execute ALL 3 tasks cleanly, verify every single check, and gate EVERY external GitHub PR body, README, and comment strictly through `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0`) BEFORE posting AND on live read-back!

**MANDATORY EXTERNAL WRITING RULES (READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!):**
- Zero internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`, `R1`/`R2`/`R4`, `V1`/`V2`/`V7`).
- Zero `/home/` or local workspace paths in any committed file, PR body, or GitHub comment.
- Zero em-dashes (`—`, U+2014). Use commas, colons, parentheses, or ` - ` if needed.
- Once-per-thread footer: append `> Automated posting by agentic team with human oversight.` ONLY if not already present in that thread; never duplicate it.
- Keep multiprocessing `<= 4` cores and do NOT touch GPU (`CUDA_VISIBLE_DEVICES=""`).

---

## Task 1 — Fix CI Float Mismatch on `[REDACTED_SECRET:private_org_ref]#39` (`study/gfm-grid-sync-cert`)
- PR: `https://github.com/[REDACTED_SECRET:private_org_ref]/pull/39`
- Root cause of `run-all` / `run-all-optimized` failure on GitHub Actions:
  `run_all.py:58`: `ValueError: adversarial mismatch at .unfiltered_steps[0][3]: 4.08969 vs 4.11169`.
  Every exact cert (`46/46`), fault trajectory (`196/196`), negative control (`40/40`), checksum, and `-W error` check passed; only the chaotic *unfiltered* floating-point trajectory in `gfm_kernel.c` diverged by `0.022` between local Raptor Lake and GitHub Actions runner due to FMA/libm rounding!
- Steps:
  1. Clone/checkout `[REDACTED_SECRET:private_org_ref]` branch `study/gfm-grid-sync-cert` into a clean temp dir under `/tmp/ci_fix_def39`.
  2. Inspect `run_all.py` around line 58 and how `gfm_kernel.c` is compiled.
  3. Fix cleanly at the root:
     - Compile `gfm_kernel.c` with `-O2 -ffp-contract=off -fno-fast-math` (reproducible IEEE-754 across x86_64 CPUs), AND/OR verify why `unfiltered_steps` diverged so sharply at step `[0][3]` (check if chaotic sensitivity amplifies `1e-16` libm `sin`/`cos` delta by `1e14` -> if so, verify the unfiltered chaotic divergence invariant quantitatively, e.g. both exceed instability threshold / match within bounded Lyapunov envelope, rather than bit-exact float equality on an exponentially diverging chaotic orbit!).
     - Re-run `run_all.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (all must exit `0`!), refresh `SHA256SUMS` cleanly, verify `sha256sum -c SHA256SUMS`, commit and push to `study/gfm-grid-sync-cert`.
     - Wait briefly / poll `gh pr checks 39 --repo [REDACTED_SECRET:private_org_ref]` to verify CI turns GREEN!

## Task 2 — Ship Sealed Desalination Second-Law Study (`V7` R2) to `[REDACTED_SECRET:private_org_ref]`
- Source deliverable (already independently verified & sealed `17/17 SHA256SUMS`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable/`
- Steps:
  1. Inspect the files in `deliverable/` (and check `sha256sum -c SHA256SUMS`).
  2. Check for any internal IDs, `/home/` paths, bare `assert`s, or em-dashes in all markdown/text files; also verify all Python scripts run cleanly under `-I -B`, `-I -O -B`, `-I -B -W error` with `RC=0`.
  3. Clone `[REDACTED_SECRET:private_org_ref]` `main` into `/tmp/ship_v7_def`, create branch `study/desalination-second-law-bounds`, add under `studies/desalination-second-law-bounds/` (matching existing `studies/*` layout and CI expectations in `[REDACTED_SECRET:private_org_ref]` — inspect `.github/workflows/` first so our new study passes ALL repo CI checks on the first push!).
  4. Gate `README.md`, `FINDINGS.md`, and the PR body through `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS).
  5. Push branch, open PR on `[REDACTED_SECRET:private_org_ref]`, read back the live PR body via `gh pr view --json body` and re-verify `verify_apros_gate.py --dupes --strict` (`0/0` PASS), and record the PR URL + SHA + CI check status.

## Task 3 — Cross-Silicon x86_64 Independent Review of 3 New `orda-aska` M1 Max PRs
Independently check out, execute, verify on x86_64, and post a crisp `apros 0/0` cross-silicon verification reply on EACH of these 3 PRs:
1. **`[REDACTED_SECRET:private_org_ref]#38`** (`studies/definition-depth-spectrum/`): replay scripts/Lean (if pure-`Init` Lean available locally via `$HOME/.elan/bin/lake` or `lean`), verify checksums & claims, post concise `apros 0/0` review comment.
2. **`Foundation-0/math0#365`** (`studies/spherical-sdp-obtuse-phase/`): run independent verification scripts under `-I -B` / `-I -O -B` / `-I -B -W error`, verify `SHA256SUMS`, confirm exact forced-clique cutoff $m_{\text{cut}} = \lfloor d/k \rfloor + 2$ and 3-pt SDP transition on x86_64, post concise `apros 0/0` review comment.
3. **`Moissanite-Labs/kernels#63`** (`studies/banked-sram-gather-threshold/`): run the exact combinatorial/Python verification of $\min W(f)=k \iff h \le qd+\gcd(h,d)$ (`5,501` triples) and non-affine `g16`/`g256` maps on x86_64 (note Metal GPU kernel cannot run on Linux — verify all CPU/exact-combinatorics/checksums and note explicitly that the combinatorial threshold theorem transfers cleanly to Ampere shared-memory LUT4 gather!), post concise `apros 0/0` review comment.

For EVERY GitHub comment:
- Check existing comments in the thread first so you never duplicate the automation footer.
- Run `verify_apros_gate.py <draft> --dupes --strict` (`0/0`) BEFORE posting AND on the live fetched comment AFTER posting!

## Deliverable Receipt
Write a concise receipt (`<= 50` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/VIBE_HOUSEKEEPING_DEC27_RECEIPT.md`
covering:
- Task 1 (`definition#39` commit SHA, fix summary, CI status)
- Task 2 (new `definition` PR URL, commit SHA, `apros 0/0`, CI status)
- Task 3 (exact x86_64 verification results + live comment URLs + `apros 0/0` on `definition#38`, `math0#365`, `kernels#63`).
Clean up temporary `/tmp/ci_fix_def39`, `/tmp/ship_v7_def`, and any `/tmp/review_*` directories when finished.
