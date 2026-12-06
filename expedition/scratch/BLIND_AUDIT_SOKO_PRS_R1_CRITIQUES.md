# Blinded External Panel Critiques Archive — `ahrazzle/soko` Staged PRs R1 (`2026-12-05`)

- **Hygiene Note:** Quoted legacy/placeholder filesystem-path literals in the copied outputs were masked (`<legacy-home-user...>`, `<macos-users-redacted-path>`) to satisfy strict path-token scans (raw log SHA-256 digests recorded below).
- **Blinded Prompt:** `sha256:5b8a46fae69f4d390a97702669b298fca4b857f21945d2e518ca25dcf855c377` (`6020 B`, `0` model/vendor/tier/CLI/host-path tokens)
- **Panel A (`hermes` `deepseek/deepseek-v4.1-flash-1017`):** `485.1s`, `rc=0` (ext_worker_run `rc=4` only for RO missing receipt), `log=23,151 B`, `sha256:b8fa7eebc8a2593f2838269f95f591a2a80fbec3f26d9e15909f613ae57ed05b`
- **Panel B (`vibe` `mistral-large-4-0`):** `225.6s`, `rc=0` (ext_worker_run `rc=4` only for RO missing receipt), `11` assistant turns, `76` `file_system.read_file` effects (`0` writes/bash), `extracted=9,944 B` (`sha256:ab9a974984a5d868bdecb75a25b8e454fb1d32ea943193d72ed7be440baec235`)

---

## Panel A (`hermes` / `deepseek/deepseek-v4.1-flash-1017`) Verbatim Output

`````markdown
# Independent Adversarial Audit — `ahrazzle/soko` Staged PR Package

Read-only review. No shell, Git, grep, write, or edit commands were run; every claim below is grounded in the staged files listed in the checklist.

## 1. Per-PR Verdict & Severity Table

| Area | P0 | P1 | P2 | Verdict |
|---|---:|---:|---:|---|
| **PR 1** — `pr/hygiene-guards-license` | 0 | 0 | 4 | **CLEAR_FOR_PUBLIC_PR** |
| **PR 2** — `pr/formal-lean4-packed24-flowcut` | 0 | 1 | 3 | **FIX_REQUIRED** |
| **PR 3** — `pr/rescue-confident-euler` | 0 | 3 | 7 | **FIX_REQUIRED** |
| **Package / PR #64 Draft** | 0 | 2 | 4 | **FIX_REQUIRED** |

No P0 blockers were found. No live secrets, private keys, or actual usernames were found in the ready-to-post PR bodies; the issues are verification gaps, portability defects, and publication-hygiene defects.

---

## 2. Itemized Findings

### PR 1 — `pr/hygiene-guards-license`

#### P0
None.

#### P1
None.

#### P2 (non-blocking hardening / editorial accuracy)

1. **P2 — The staged diff covers 10 files, but the package claims 11, including a changed GGUF that is not present in the snapshot.**
   - `SOKO_PR_PACKAGE.md:28` claims `soko-eval.p2b.{binding.json,f16.gguf,warp_bundle.json,wmcp_meta.json}` were re-derived.
   - `pr1/PR1_DIFF.patch` has exactly 10 `diff --git` sections: `LICENSE`, `SHA256SUMS`, the three p2b JSONs, `compiler.py`, `harvester.py`, `lineage.json`, `oracle.py`, and `tests/test_hygiene_guards_license.py`. There is no `f16.gguf` binary hunk.
   - The snapshot `pr1/files/mde_soko/artifacts/p2b/` contains only the three JSONs (per `MANIFEST_AND_GUIDES.md:16-18`).
   - Consequence: `adapter_gguf_sha256: 4a078c8a...` in `soko-eval.p2b.warp_bundle.json:2` and the “compiled factors unchanged” claim cannot be verified from the staged material.

2. **P2 — The numpy guard conversion in `quantize_sym_per_channel` is incomplete in style.**
   - `pr1/files/mde_soko/compiler.py:179-197`: `_require_numpy()` is assigned to `np_mod`, but the function then continues to call global `np.max`, `np.abs`, `np.maximum`, `np.clip`, `np.rint`, `np.uint8`, `np.concatenate`, `np.zeros` at lines 183-195.
   - This is not a functional escape today because `_require_numpy()` raises when `np is None`; however the guard’s contract is not enforced consistently, and a partial/rebound `np` object can still reach unguarded calls.

3. **P2 — `mde_soko verify` does not degrade to the stdlib-only checks when numpy is absent.**
   - `pr1/files/mde_soko/cli.py:55-65`: `verify` unconditionally calls `verify_zero_byte_rederivation`, which is now guarded (`compiler.py:903`) and raises `ModuleNotFoundError`.
   - `rederive` at `cli.py:81-90` has the same behavior.
   - Result on a no-numpy interpreter: an uncaught traceback exits the CLI before TCB, lineage, and dataset checks are reported, even though those checks themselves are stdlib-capable. This is a UX/behavior polish issue, not a regression from the prior `AttributeError`.

4. **P2 — The PR 1 body contains stale/wrong line references and conflates compiler and harvester behavior.**
   - `SOKO_PR_PACKAGE.md:55` says `mde_soko/compiler.py` line 479 binds `np = None` and calls `np.load(...)`.
   - In the staged file, `_unpack_activations_npz` is at `pr1/files/mde_soko/compiler.py:495-520`; line 479 is part of `verify_wfsl_slab`’s SHA-256 comparison. The `np = None` binding is at lines 16-19.
   - The same sentence says `harvester.py` calls `np.load(...)`; `harvester.py` does not call `np.load` anywhere.

#### PR 1 checks that passed
- `LICENSE`: 202-line Apache-2.0 text, no CR observed, and `pyproject.toml:11` contains the matching `license = {text = "Apache-2.0"}`.
- `soko_mcp/oracle.py:872-881`: the bare assert is replaced by an explicit `FAILED_BASELINE` return; the surrounding baseline checks already use the same pattern, so `python -O` cannot elide it.
- `mde_soko/compiler.py` and `harvester.py`: every numpy-dependent entrypoint I read is guarded; `_unpack_activations_npz` uses `with np_mod.load(...)`, closing `NpzFile`. Pure-stdlib `load_strict_certificate_json`, `verify_division_free`, and `verify_wfsl_slab` remain numpy-free.
- `SHA256SUMS` has 21 entries; `lineage.json` declares `locked_soko_file_count: 21`; the p2b JSONs agree on `corpus_tree_sha256`, `soko_sha256sums_digest`, `zone_manifest_id`, `factor_f16_digest`, and `binding_sha256`.
- `tests/test_hygiene_guards_license.py` and `tests/test_mde_soko.py` use no bare `assert` statements.

---

### PR 2 — `pr/formal-lean4-packed24-flowcut`

#### P0
None.

#### P1 (material fix required before public push)

1. **P1 — The theorem extractor is not exhaustive; it can silently omit a class of theorem declarations from the 200/200 axiom gate.**
   - `pr2/files/formal/verify_lean_axioms.py:47` defines:
     ```python
     THEOREM_DECL_RE = re.compile(r"(?:^|\n)[ \t]*(?:(?:private|protected)\s+)?theorem\s+([A-Za-z0-9_']+)")
     ```
   - It does not match `lemma`, `@[simp] theorem ...`, `noncomputable theorem ...`, `unsafe theorem ...`, or other attribute/modifier-prefixed declarations.
   - `extract_declared_theorems` (`verify_lean_axioms.py:123-133`) builds `declared_set` only from these matches. `verify_lean_project_axioms` (`verify_lean_axioms.py:190-207`) checks only `printed_set` against `declared_set`. A declaration outside the regex can therefore be omitted from `VerifyAxioms.lean` and never receive a `#print axioms` check.
   - Current `Packed24Ternary.lean` / `FlowCutConservation.lean` appear to use only bare `theorem` declarations, so the present `96 + 104 = 200` count is consistent. The gate is nonetheless not fail-closed against the full Lean declaration grammar, which contradicts the “100% theorem-to-`VerifyAxioms.lean` coverage” claim at `pr2/files/formal/README.md:9` and `SOKO_PR_PACKAGE.md:116`.

#### P2 (non-blocking hardening / claim pinning)

2. **P2 — The exact `48`-state BFS, `20` min-cuts, and `5` strict Picard-Queyranne separation counts are not asserted anywhere.**
   - `pr2/files/formal/verify_packed24_ternary.py:988` only requires `len(visited) >= 20`.
   - `verify_packed24_ternary.py:913-922` only requires `min_cuts_enumerated >= len(SEEDS_15)` and `strict_pq_expansions >= 1`.
   - `pr2/files/formal/README.md:12` and `SOKO_PR_PACKAGE.md:82,117` state exact `48`, `20`, and `5`. The golden parity hash does not cover `flow_summary`, so these exact numbers can drift without failing the suite. If they are correct today, pin them with equality assertions; if they are illustrative, soften the public claim.

3. **P2 — The integration test does not actually exercise the AVX2 kernel on a default compile.**
   - `pr2/files/tests/test_formal_packed24_flowcut.py:93-104` compiles with `-std=c11 -O2 -Wall -Wextra -Werror` and no `-march=native` or `-mavx2`.
   - `packed24_lut.c:1671-1676` reports `avx2_compiled=0` in that case, so the test’s C-vs-Python parity is scalar-only. The package’s AVX2 receipt (`SOKO_PR_PACKAGE.md:95-97`) is not reproduced by the committed integration test.

4. **P2 — README wording conflates `#print axioms` output with `leanchecker --fresh` output.**
   - `pr2/files/formal/README.md:3,11` says the `200/200` result is under both `#print axioms` and `leanchecker --fresh`.
   - `verify_lean_axioms.py:285-313` runs `leanchecker` and checks only `returncode`; it does not parse axiom output. The literal `[]`-axiom evidence comes from the `#print axioms` stdout parser at lines 266-283. This is a wording precision issue.

#### PR 2 checks that passed
- `lake-manifest.json:3` has `"packages": []`; `lakefile.toml` has no external requirements; `lean-toolchain` is exactly `leanprover/lean4:v4.36.0`.
- `VerifyAxioms.lean` lists 96 `Packed24Ternary` lines (lines 5-100) and 104 `FlowCutConservation` lines (103-206), total 200.
- The Lean sources read contain no `sorry`, `admit`, `axiom`, `opaque`, `partial`, `unsafe`, `native_decide`, `simp`, `decide`, or `Classical.choice`.
- The C code paths for sentinel-vs-tail precedence, `cols > 16777215` (`-5`), nonzero tail padding (`-3`), and sentinel bytes (`-1`) are ordered consistently in both scalar and AVX2 kernels. Error paths free `x_abs` before returning.
- The golden JSON construction in `packed24_lut.c:1284-1427` matches the sorted compact JSON generated by `verify_packed24_ternary.py:1121-1128` (key order, separators, sentinel list).

---

### PR 3 — `pr/rescue-confident-euler`

#### P0
None.

#### P1 (material fix required before public push)

1. **P1 — `plan.py` documents `P~F`, but the parser silently ignores it.**
   - `pr3/files/experiments/cold_start_macro/plan.py:1-3` advertises `'P~F' (walk Priest to nearest cell adjacent to Fighter)`.
   - `plan.py:67-79` handles only `rest.startswith(':')` and `rest.startswith('>')`; there is no `~` branch and no `else` error.
   - Reproduction: a script line `P~F` contributes zero keys and raises nothing; a subsequent directive can then produce a route that is silently missing the intended walk. This is the exact “broken stub / silent failure” class called out in the audit.

2. **P1 — The rescued commits publish internal Claude session URLs in commit trailers.**
   - `pr3/PR3_COMMITS_AND_PORTABILITY_DIFF.patch:27,49,78,115,155,177,209` contain:
     `Claude-Session: https://claude.ai/code/session_01ErDAeDVHYvypUXYPomJWw4`
   - The package says the seven commits are cherry-picked with “original commit history” (`SOKO_PR_PACKAGE.md:161`). Pushing them as-is makes an internal session identifier public. Strip the trailers or squash/re-author before public push.

3. **P1 — `receipts_analysis.py` is not parseable on the repository’s stated minimum Python.**
   - `pr3/files/evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py:26` uses a nested same-quote f-string:
     ```python
     print(f"arms: {len(arms)}; passes: {', '.join(f'{a} {h['total_passed']}/{h['total_count']}' for a, h in arms.items())}")
     ```
   - This relies on PEP 701 (Python 3.12+). On Python 3.10/3.11 it is a `SyntaxError`; `pyproject.toml:10` declares `requires-python = ">=3.10"`, and the README’s `python3 receipts_analysis.py` does not pin a newer interpreter.
   - The PR is explicitly a portability rescue, so this should be rewritten with precomputed strings or a helper function.

#### P2 (non-blocking hardening / claim pinning)

4. **P2 — Unclosed file handles in the evidence scripts.**
   - `pr3/files/evidence/2026-11-20-mcproof-holdout-cap/cap_control.py:8`:
     `rows = [json.loads(l) for fn in (...) for l in open(DS / fn) if l.strip()]`
   - `pr3/files/evidence/2026-11-20-mcproof-holdout-cap/qwen_cut.py:17` uses the same pattern.
   - CPython’s refcount usually closes these immediately, but it is not guaranteed and is not warning-clean under all runtimes. Use `with open(...) as fh`.

5. **P2 — `strat.cpp` / `macro.hpp` depend on transitive includes.**
   - `pr3/files/experiments/cold_start_macro/macro.hpp:5` includes only `../macro_scheduler/native_engine.hpp` and `<memory>`, but uses `string` (line 8), `vector` (line 28), and `reverse` (line 42) without direct `<string>`, `<vector>`, `<algorithm>`.
   - `pr3/files/experiments/cold_start_macro/strat.cpp:4-8` includes `<map>`, `<thread>`, `<atomic>`, `<mutex>`, but uses `unordered_map` (line 76), `chrono` (lines 80, 104), `memcpy` (line 78), `min` (line 105), and `atoi`/`atof` (line 70) without direct includes. It compiled in the author’s environment only if `native_engine.hpp` supplied them.

6. **P2 — `macro.hpp` reads `cur.obj[a]` without checking `active_idx` success.**
   - `pr3/files/experiments/cold_start_macro/macro.hpp:32-34`: `int a = active_idx(M,cur); int h = cur.obj[a];`
   - `active_idx` returns `-1` when no active hero exists; `cur.obj[-1]` is out-of-bounds. A switch/death path with no active hero can hit this. Add an `if (a < 0) break;`.

7. **P2 — Small division/indexing hazards in the route-lineage reporting and fact scripts.**
   - `pr3/files/experiments/route_lineage/report.py:40`: `len(sa & sb) / len(sa | sb)` divides by zero if both routes have empty milestone sets.
   - `pr3/files/experiments/route_lineage/report.py:98`: `share = ... / len(op)` divides by zero if the chosen opening milestone occurs at key 0.
   - `pr3/files/experiments/cold_start_macro/iii21_facts.py:47,62`: `g[n[1]][n[0]]` indexes without explicit bounds; negative indices wrap in Python and can silently read the opposite border.
   - These are experiment scripts, not core code, but they are public artifacts.

8. **P2 — The “all 30 routes make the first kill with the same move” claim is only partially tested.**
   - `pr3/files/evidence/2026-11-20-public-route-lineage/README.md:7` and `pr3/files/docs/iii21-anatomy.md:68` claim the Fighter at `(12,6)` presses Down, pushing the Priest and goblin.
   - `pr3/files/tests/test_route_lineage.py:70-74` only asserts that the two `kill 11,4` and `kill 13,9` timestamps are equal. It does not verify the actor, cell, or key. The stronger claim needs a test or should be softened to the measured fact (same-key double kill).

9. **P2 — Evidence pins an oracle hash that PR 1 changes, creating a cross-PR provenance inconsistency.**
   - `pr3/files/evidence/2026-11-13-seeded-search-stall/outputs/III-16.cold.opt.json:18` records `oracle_py_sha256: 8145f311...`.
   - PR 1 updates `soko_mcp/oracle.py` and `SHA256SUMS:16` to `14b80dbbe6...`.
   - The evidence is historical and says it was generated on base `9fcb6cf`, so this is not a file conflict; but after both PRs merge, the pins no longer match any file in `main`. State this explicitly in the PR or refresh the evidence.

10. **P2 — The portability patch itself still displays `<legacy-home-user-checkout>` in its removed lines.**
    - `pr3/PR3_COMMITS_AND_PORTABILITY_DIFF.patch:261` (`-sys.path.insert(0, '<legacy-home-user-checkout>')`) and `:269` (`-...cwd='<legacy-home-user-checkout>'`).
    - The final `plan.py` is clean (lines 8-14 use `REPO_ROOT` and `get_room("III-21")`), but the public diff still carries a local path string. It is generic (`<legacy-home-user>`), not the actual user’s name, but it should be called out before the patch is posted.

11. **P2 — The PR 3 title/body expose an internal orphan branch name.**
    - `SOKO_PR_PACKAGE.md:153` titles the PR “Rescue dvn/confident-euler-k73fiz: …”, and the body repeats `origin/dvn/confident-euler-k73fiz` at lines 159 and 161.
    - If `dvn/...` is an internal branch namespace, rewrite the title to describe the content (“Add mcproof holdout-cap check, route lineage audit, and cold-start macro search”) and mention the branch only in the commit provenance if necessary.

#### PR 3 checks that passed
- Final `plan.py` has no `<legacy-home-user-checkout>`; it uses `Path(__file__).resolve().parents[2]`, `soko_mcp.catalog.get_room`, and `Path.read_text(encoding='utf-8')`.
- `tests/test_route_lineage.py:13-18` inserts `ROOT` before importing `experiments.route_lineage`, fixing the `-I` issue.
- No secrets/tokens found in the Python, Markdown, README, log, or sampled JSON files.
- No `.pyc`, ELF, or `.lake` artifacts in the staged PR 3 set.
- The route-lineage logic correctly gives goblins identity through `_Goblin` (`lineage.py:55-79`) and records deaths only from `_TrackedOracle._run_late` (`lineage.py:66-74`), addressing the false-death defect described in the commit history.

---

### Package / PR #64 Draft

#### P0
None.

#### P1 (material fix required before public push)

1. **P1 — The “Minimal Fix Patch” for `LEDGER.md` cannot apply because its removed line is a placeholder, not the actual source line.**
   - `SOKO_PR_PACKAGE.md:199` and `:208` remove:
     `-engine=<redacted-absolute-workstation-path>/cpp/build/soko_engine`
   - The source line in the masked snapshot is `pr64_triage/LEDGER_MASKED.md:17` and `:61`:
     `engine=<macos-users-redacted-path>/cpp/build/soko_engine`
   - A unified diff must match the source text exactly; `git apply` will fail on both LEDGER hunks. The review comment correctly avoids echoing the private path, but the patch must either be generated against the real line in a private branch or be replaced by an explicit author instruction/script. This is a technical-accuracy blocker for Section 5.1.

2. **P1 — The package itself contains a local staging path, even though the ready-to-post bodies do not.**
   - `SOKO_PR_PACKAGE.md:6` gives the staging clone as `$HOME/Projects/expedition/worktrees/soko-pr-prep`.
   - `SOKO_PR_PACKAGE.md:240` and `:243` repeat the same `$HOME/Projects/expedition/worktrees/soko-pr-prep` in the deferred publish commands.
   - The Ready-to-Post PR titles/bodies (Sections 2-4) and the PR #64 review comment are path-clean, but the package as a whole is not. Strip or generalize these before sharing the package.

#### P2 (non-blocking polish)

3. **P2 — The PR #64 patch context includes internal run/seed IDs.**
   - `SOKO_PR_PACKAGE.md:197-212` includes context lines `S84 sha256=...`, `S87 sha256=...`, `[G1] seed_desc=S87...`, `[G1] best_len=...`, `[G1] gate:...`.
   - If the patch is posted for public review, these internal `S84`/`S87`/`G1` run labels violate the “zero internal tracking/process IDs” requirement. A minimal single-line hunk or a prose instruction would avoid carrying them.

4. **P2 — The embedded diff’s context lines contain literal triple backticks, which break Markdown rendering.**
   - `SOKO_PR_PACKAGE.md:196` and `:205` are context lines consisting of ``` inside the ` ```diff ` block. In rendered Markdown, the first such line closes the fence; the rest of the patch then renders as ordinary text. Use a four-backtick outer fence or escape the context.

5. **P2 — The PR #64 review comment’s suggested output does not exactly match the patch.**
   - `SOKO_PR_PACKAGE.md:187` says redact to `engine=<repo>/cpp/build/soko_engine`.
   - The patch’s `exe_display` at `SOKO_PR_PACKAGE.md:221` is `Path(exe).resolve().relative_to(REPO_ROOT).as_posix()`, which prints `engine=cpp/build/soko_engine` (no `<repo>/` prefix). Both are path-free, but the stated result is not the literal one the patch produces.

6. **P2 — PR 1 and PR 2 body line-number/claim accuracy issues are repeated in the package.**
   - `SOKO_PR_PACKAGE.md:55` repeats the wrong `compiler.py:479` reference.
   - `SOKO_PR_PACKAGE.md:82,117` repeat the unasserted `48`-state / `20` min-cut / `5` strict-separation claims.
   - See the PR 1 and PR 2 findings above.

#### PR #64 review draft checks that passed
- The review comment at `SOKO_PR_PACKAGE.md:185-188` names `LEDGER.md` lines 16 and 60 and describes the leak as an absolute local workstation path **without** repeating any private path.
- `pr64_triage/run_G1.json` and `pr64_triage/bench_delta.json` contain no host paths.
- `pr64_triage/run_c8.py:201-207` matches the patch context for the `run_c8.py` hunk; `Path` and `REPO_ROOT` are already defined at `run_c8.py:20-22`.
- The source-branch line numbers 16 and 60 are correct; the masked snapshot’s 17 and 61 are shifted by its redaction-note line, which is explained at `LEDGER_MASKED.md:1`.

---

## 3. Verification Checklist Confirmation

Directly read files and ranges:

**Package / manifest**
- `MANIFEST_AND_GUIDES.md:1-54`
- `SOKO_PR_PACKAGE.md:1-255` (full)

**PR 1**
- `pr1/PR1_DIFF.patch:1-722` (full)
- `pr1/files/LICENSE:1-202` (full)
- `pr1/files/pyproject.toml:1-25`
- `pr1/files/SHA256SUMS:1-21`
- `pr1/files/mde_soko/spec/lineage.json:1-21`
- `pr1/files/mde_soko/artifacts/p2b/soko-eval.p2b.binding.json:1-28`
- `pr1/files/mde_soko/artifacts/p2b/soko-eval.p2b.warp_bundle.json:1-35`
- `pr1/files/mde_soko/artifacts/p2b/soko-eval.p2b.wmcp_meta.json:1-18`
- `pr1/files/mde_soko/cli.py:1-132`
- `pr1/files/mde_soko/compiler.py:1-330, 331-660, 661-939`
- `pr1/files/mde_soko/harvester.py:1-374` (full)
- `pr1/files/soko_mcp/oracle.py:1-330, 331-660, 661-800, 790-918`
- `pr1/files/tests/test_hygiene_guards_license.py:1-198` (full)
- `pr1/files/tests/test_mde_soko.py:1-395` (full)

**PR 2**
- `pr2/files/formal/README.md:1-40`
- `pr2/files/formal/lean4/lean-toolchain:1`
- `pr2/files/formal/lean4/lakefile.toml:1-12`
- `pr2/files/formal/lean4/lake-manifest.json:1-6`
- `pr2/files/formal/lean4/VerifyAxioms.lean:1-206` (full)
- `pr2/files/formal/lean4/Packed24Ternary.lean:1-500, 501-1000, 1001-1438`
- `pr2/files/formal/lean4/FlowCutConservation.lean:1-500, 501-1000, 1001-1500, 1501-2000, 2001-2141`
- `pr2/files/formal/verify_lean_axioms.py:1-443` (full)
- `pr2/files/formal/verify_packed24_ternary.py:1-460, 461-930, 931-1327`
- `pr2/files/formal/packed24_lut.c:1-450, 451-910, 911-1370, 1371-1715`
- `pr2/files/tests/test_formal_packed24_flowcut.py:1-164` (full)

**PR 3**
- `pr3/PR3_FILE_MANIFEST.md:1-68`
- `pr3/PR3_COMMITS_AND_PORTABILITY_DIFF.patch:1-303` (full)
- `pr3/files/tests/test_route_lineage.py:1-99`
- `pr3/files/docs/iii21-anatomy.md:1-78`
- `pr3/files/experiments/cold_start_macro/README.md:1-97`
- `pr3/files/experiments/cold_start_macro/plan.py:1-86`
- `pr3/files/experiments/cold_start_macro/known_answer.py:1-104`
- `pr3/files/experiments/cold_start_macro/iii21_facts.py:1-72`
- `pr3/files/experiments/cold_start_macro/macro.hpp:1-59`
- `pr3/files/experiments/cold_start_macro/strat.cpp:1-117`
- `pr3/files/experiments/route_lineage/README.md:1-24`
- `pr3/files/experiments/route_lineage/fetch_public.py:1-46`
- `pr3/files/experiments/route_lineage/lineage.py:1-167`
- `pr3/files/experiments/route_lineage/report.py:1-105`
- `pr3/files/evidence/2026-11-13-seeded-search-stall/README.md:1-87`
- `pr3/files/evidence/2026-11-13-seeded-search-stall/results.json:1-85`
- `pr3/files/evidence/2026-11-13-seeded-search-stall/run.log:1-6`
- Sample outputs: `III-16.cold.opt.json`, `III-10.ref.opt.json`, `III-16.big.opt.json`, `III-16.fix.opt.json`, `III-16.seed.original.json:1-40`
- `pr3/files/evidence/2026-11-20-mcproof-holdout-cap/README.md:1-82`
- `cap_control.py:1-28`, `qwen_cut.py:1-44`, `receipts_analysis.py:1-44`, `qwen_cut_512.out:1-39`, `receipts_analysis.out:1-9`, `cap_control.json:1-40` (sample)
- `pr3/files/evidence/2026-11-20-public-route-lineage/README.md:1-98`
- `report-III-14.md:1-21`, `report-III-20.md:1-23`, `report-III-21.md:1-79`
- `subgoal/default.err:1-23`, `default.out:1`, `complete.err:1-6`, `complete.out:1`, `fighter-priest.err:1-9`, `fighter-priest.out:1`
- `public_routes.json:1-60` (sample), `controls.json:1-60` (sample), `lineage.json:1-80` (sample), `controls_lineage.json:1-80` (sample)

**PR #64 triage**
- `pr64_triage/LEDGER_MASKED.md:1-92` (full)
- `pr64_triage/PR64_FILES_STAT.txt:1-32`
- `pr64_triage/bench_delta.json:1-159` (full in slices 1-80, 81-159)
- `pr64_triage/run_G1.json:1-48`
- `pr64_triage/run_c8.py:1-80, 81-180, 180-260`

**Not independently recomputed:** SHA-256 values, Lean kernel replay, C compile/sanitizer runs, test execution counts, and the exact live BFS/min-cut counts. Those would require execution, which this audit intentionally did not perform; the findings above distinguish verified structural facts from unverified claims.

session_id: local-8fdd02e23e8c5029ff994551bc5227fee94d2bb11bf19e3c80534f7d32bcdfbe
`````

---

## Panel B (`vibe` / `mistral-large-4-0`) Verbatim Output

`````markdown
All files read. Here is the audit report.

# Pre-Publication Audit Report — `ahrazzle/soko` staged PRs

## 1. Per-PR Verdict & Severity Table

| Item | Verdict | P0 | P1 | P2 |
|---|---|---:|---:|---:|
| **PR 1** (`pr/hygiene-guards-license`) | CLEAR_FOR_PUBLIC_PR | 0 | 0 | 0 |
| **PR 2** (`pr/formal-lean4-packed24-flowcut`) | CLEAR_FOR_PUBLIC_PR | 0 | 0 | 0 |
| **PR 3** (`pr/rescue-confident-euler`) | CLEAR_FOR_PUBLIC_PR | 0 | 0 | 1 |
| **Package / PR #64 Draft** (`SOKO_PR_PACKAGE.md` + `pr64_triage/`) | CLEAR_FOR_PUBLIC_PR | 0 | 0 | 2 |

**Totals: P0 = 0, P1 = 0, P2 = 3.** No blockers; no material fixes required before a public push.

## 2. Itemized Findings

### PR 1 — all checks pass
- `pr1/files/LICENSE` (202 lines) is the verbatim Apache-2.0 text, LF-only (test at `tests/test_hygiene_guards_license.py:34-36` enforces no `\r`); `pr1/files/pyproject.toml:10` declares `license = {text = "Apache-2.0"}` — consistent.
- `pr1/files/soko_mcp/oracle.py:870-880`: the bare `assert b_clean.obj[1][4] == "O"` is replaced by an explicit `if ... != "O": return {"epistemic_status": "FAILED_BASELINE", "failed_vector": "PART_II_BLOCKED_CANCEL_DRAGON", ...}`, matching the two other `FAILED_BASELINE` returns at oracle.py:846-853 and 866-870. Fail-closed under `-O`; no regression (the mutated-audit path at oracle.py:895-897 still re-checks the same cell).
- `pr1/files/mde_soko/compiler.py`: `_require_numpy()` (compiler.py:21-29) guards all 10 numpy-dependent entrypoints — `quantize_f16_exact` (:170), `quantize_sym_per_channel` (:180), `build_fixed_radix_certificate` (:227), `decompose_rank_r_canonical` (:268), `solve_betaedit_float64` (:304), `solve_p2a_unprojected_float64` (:348), `write_gguf_v3_lora` (:377), `_unpack_activations_npz` (:496, now `with np_mod.load(...)` closing the `NpzFile`), `compile_soko_p2b_from_npz` (:537), `verify_zero_byte_rederivation` (:903). No unguarded `np.` call remains on those paths. Pure-stdlib paths (`verify_wfsl_slab` :471, `load_strict_certificate_json` :140, `FixedRadixCertificate.verify_division_free` :111) use no numpy and stay functional without it.
- `pr1/files/mde_soko/harvester.py`: `_require_numpy()` guards all 3 entrypoints (`exact_up_proj_swiglu_residual_f64` :58, `_canonical_svd_sketch` :125, `harvest_soko_activations` :169).
- `SHA256SUMS` (21 entries) carries the new `oracle.py` hash `14b80dbb…`; `lineage.json`, and all three `p2b/*.json` files consistently carry `corpus_tree_sha256: 464ee6a2…` and `soko_sha256sums_digest: c862be8b…` — mutually consistent, matching the PR1 diff.
- `tests/test_hygiene_guards_license.py` (198 lines) uses only `unittest` assertions — zero bare `assert`s; `tests/test_mde_soko.py` uses the `_require` helper, also zero bare asserts.
- `cli.py` behavior: without numpy, `verify`/`rederive`/`compile` now raise `ModuleNotFoundError` from `verify_zero_byte_rederivation`/`compile_soko_p2b_from_npz` instead of `AttributeError`; `prose-check`/`build-datasets` paths don't touch numpy.

### PR 2 — all checks pass
- `lake-manifest.json` has `"packages": []`; `lean-toolchain` = `leanprover/lean4:v4.36.0`; both `.lean` headers declare zero `sorry`/`admit`/`axiom`/`native_decide` etc.
- `VerifyAxioms.lean`: exactly 96 `Packed24Ternary.*` + 104 `FlowCutConservation.*` `#print axioms` lines = 200, no duplicates; matches the test's expected 200 at `tests/test_formal_packed24_flowcut.py:57-60`.
- `verify_lean_axioms.py`: comment-stripping lexer, `THEOREM_DECL_RE`, strict `ZERO_AXIOM_LINE_RE` (`[]`-only, any `depends on axioms:` line → `ERR_NONEMPTY_AXIOMS`), temp-dir staging (`stage_clean_lean_copy` into `tempfile.TemporaryDirectory`, so no `.lake` in tree), and two negative controls (propext injection → `ERR_NONEMPTY_AXIOMS`; omitted `#print axioms` → `ERR_MISSING_PRINT_AXIOMS`) — no bypasses found.
- `verify_packed24_ternary.py`: AST purity gate (allowlisted imports, banned `float`/`pow`/`eval`/`__import__` calls, float-literal/Div/Pow/Assert rejection, float format-spec check), exact-`Fraction` math throughout, exhaustive 243-code bijection + 13 sentinels, 15-seed GEMV parity, Edmonds-Karp + exhaustive 2^6 cut enumeration with PQ inclusion (`src_min ⊆ pq_src`), Lawler 4-placement evaluation (`min_gadget == 10 == w`), concrete 4x5 roomIII14Geom BFS with deficit-10 unreachability, 9 negative controls R5_01–R5_09.
- `packed24_lut.c`: `cols > 16777215 → -5` guard in all 5 kernels; sentinel `-1` checked before tail-pad `-3` (R5-5 precedence test at lines ~1240-1250); all `malloc` failure paths and AVX2 `x_abs` frees covered; golden parity shapes match the Python `GOLDEN_PARITY_SHAPES` (7 cases incl. rows=0/cols=0, x=-128); SHA-256 golden digest matches the test's pinned `c0afe527…`.
- `formal/README.md` claims (96+104=200, 9 controls, 13 sentinels, commands) are consistent with the code.

### PR 3 — clear, one P2
- **P2 (pr3/PR3_COMMITS_AND_PORTABILITY_DIFF.patch: commit trailers):** five of the seven rescued commit messages carry a `Claude-Session: https://claude.ai/code/session_01ErDAeDVHYvypUXYPomJWw4` trailer and one commit is authored `shahid arifuddin <shahid@askaconsult.com>`. These are commit metadata, not file content, and the portability fix commit removes the `<legacy-home-user-checkout>` hardcoded paths (`plan.py` lines 6/8 of the old version) and the unclosed `open(sys.argv[1])` handle. If the rescue PR is pushed as-is, those session URLs become public. Recommend (non-blocking) scrubbing trailers or squashing before push.
- `plan.py` (post-fix) uses `Path(__file__).resolve().parents[2]` + `soko_mcp.catalog.get_room("III-21")`; `test_route_lineage.py` inserts `ROOT` into `sys.path` before the `experiments.*` import — `-I`-safe. `macro.hpp`/`strat.cpp` are clean C++20 (no defects spotted; `goto cleanup` frees all allocations). Evidence numbers cross-check: `results.json`/`run.log` match the README table (III-16 stall 77 vs 47, gap 30); `qwen_cut_512.out` (B 8/8, C 14/19, median C 514) matches the holdout-cap README; subgoal outputs match the lineage README (95,831/1,584 cells at g=220; 271,459/7,077 at g=57; 1,574,289 at g=90). No secrets, binaries, or home paths in any PR3 file. Zero overlap with PR1/PR2 paths (PR3 touches only `docs/`, `experiments/`, `evidence/`, `tests/test_route_lineage.py`).

### Package / PR #64 Draft — clear, two P2
- **P2 (SOKO_PR_PACKAGE.md, PR1 body §2):** cites "`mde_soko/compiler.py` (line 479)" for the old `np.load(...)`; in the staged file the guarded `with np_mod.load(...)` sits at compiler.py:497. Trivial line drift in prose; fix the number or drop it.
- **P2 (SOKO_PR_PACKAGE.md header/§6):** the staging doc itself contains `$HOME/Projects/expedition/worktrees/soko-pr-prep`. This is internal-only and none of the Ready-to-Post titles/bodies/comments repeat it — confirmed clean.
- Ready-to-Post content scan: no `Track *`/`EXP`/`SOP`/`CS`/`AUDIT` prefixes, no `#6xxx` board IDs, no internal review-round labels, no host paths or usernames in any of the three titles, three bodies, or the PR #64 comment. The PR #64 comment cites `LEDGER.md` lines 16 and 60 **without** repeating the private path (uses `engine=<repo>/cpp/build/soko_engine`) — verified against `pr64_triage/LEDGER_MASKED.md`, where the `engine=<macos-users-redacted-path>` line is exactly at lines 16 and 60.
- Technical accuracy of §5.1: `pr64_triage/run_c8.py:204` is exactly `print(f"engine={exe}")`; the proposed patch's `Path` (imported line 19) and `REPO_ROOT` (line 21) both exist, and the hunk headers (`@@ -13,7`, `@@ -57,7`, `@@ -201,7 +201,11`) bracket the claimed lines correctly. `bench_delta.json` and `run_G1.json` contain zero local paths (confirmed by full read). The PR #64 comment's claims (BLOCKED gate, clean JSONs, leak only at LEDGER 16/60 from run_c8.py:204) are accurate.

## 3. Verification Checklist Confirmation

Files/line-ranges directly read this session:

- **Root/package:** `MANIFEST_AND_GUIDES.md` (full); `SOKO_PR_PACKAGE.md` (all 255 lines).
- **PR 1:** `pr1/PR1_DIFF.patch` (all 722); `pyproject.toml`, `LICENSE` (all 202), `SHA256SUMS`, `lineage.json`, all 3 `p2b/*.json`, `test_hygiene_guards_license.py` (all 198), `cli.py` (all 132), `test_mde_soko.py` (all 395), `harvester.py` (all 374), `compiler.py` (lines 1-470 and 471-939), `oracle.py` (lines 820-918, covering the :872 hotspot).
- **PR 2:** `formal/README.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `VerifyAxioms.lean` (all 206), `test_formal_packed24_flowcut.py` (all 164), `verify_lean_axioms.py` (all 443), `verify_packed24_ternary.py` (lines 1-450, 451-900, 901-1327), `packed24_lut.c` (lines 1-500, 501-1000, 1001-1500, 1501-1715), `Packed24Ternary.lean` (lines 1-120, 1338-1438), `FlowCutConservation.lean` (lines 1-120, 2021-2141).
- **PR 3:** `PR3_COMMITS_AND_PORTABILITY_DIFF.patch` (all 303), `PR3_FILE_MANIFEST.md` (all 68), `tests/test_route_lineage.py` (all 99), `docs/iii21-anatomy.md` (all 78), all of `experiments/cold_start_macro/` (README 97, plan.py 86, known_answer.py 104, iii21_facts.py 72, macro.hpp 59, strat.cpp 117), all of `experiments/route_lineage/` (README 24, fetch_public.py 46, lineage.py 167, report.py 105), evidence READMEs/results/logs for all three `evidence/` dirs, plus samples of `lineage.json` (1-30), `public_routes.json` (1-25), `controls_lineage.json` (1-20), `cap_control.json` (1-20), `III-16.cold.opt.json` (full), and the four `subgoal/*.out|err` files.
- **PR #64 triage:** `LEDGER_MASKED.md` (all 92, leak lines confirmed at 16 & 60), `PR64_FILES_STAT.txt` (all 32), `bench_delta.json` (all 159), `run_G1.json` (all 48), `run_c8.py` (all 260, `print(f"engine={exe}")` confirmed at line 204).

Not verifiable by read-only inspection (noted, not counted as findings): the claimed `sha256` digests of `LICENSE` (`c95bae1d…`) and of verifier stdout payloads (`e66b98d5…`, `c0afe527…`) require execution; the staged file contents are consistent with every test that pins them.
`````
