# REPORT — `1337isnot1337/cops` Recovery + Portal Excavation (LPI-205)

**Date:** 2026-12-20 · **Repo:** `1337isnot1337/cops` · **Clone:** `scratch/portals/ml_wave_dec20/cops_repo` @ `34836e7`
**Governing SOPs:** SOP-9 (portal read), SOP-18 (interposition), SOP-19 (Turn-0 domain-stripped), plus the LPI-196 claim-issue-first protocol.

---

## MISSION 1 — Forensic hunt for an unposted `cops` PR / draft / analysis

### 1.1 Local filesystem evidence (exact searches)

```text
$ find "$HOME/Projects/expedition/scratch" -iname '*cops*'
.../scratch/collab_pulse_iter4/census/1337isnot1337/cops.json
.../scratch/erdos_portal/collab_sweep_evidence/1337isnot1337/cops/{tree.json,census.json,sources/...}
.../scratch/portal_wave_lpi145_147/cops_README.md
.../scratch/portal_wave_lpi145_147/cops_repo/            (read-only clone @ 8c3717b, clean, only main)
.../scratch/portal_wave_lpi145_147/cops_contrib/{DESIGN.md,lean_outline_prototype.py}
.../scratch/portals/ml_wave_dec20/subq_cops_recovery.log  (prior incomplete run; no report emitted)
```

```text
$ rg -in '1337isnot1337/cops|\bcops\b' cartography/ verification/AUDIT_LOG.md
cartography/PI_INBOX.jsonl:147  LPI-146  "cross-pollinate and push relevant improvements back to 1337isnot1337/cops"
cartography/PI_INBOX.jsonl:148  LPI-147  "Audit & stage high-signal upstream contributions ... 1337isnot1337/cops"
cartography/PI_INBOX.jsonl:194  LPI-193  standing approval to post verified work to 1337isnot1337/*
cartography/PI_INBOX.jsonl:196  LPI-196  claim-issue-first anti-collision protocol
cartography/PI_INBOX.jsonl:207  LPI-205  this recovery task
cartography/PI_IDEAS_LEDGER.md:1342,1353,1409-1411  same directives
verification/AUDIT_LOG.md:9723,9734  same directives
```

No PR body, patch, diff, branch, or commit for `cops` exists anywhere else in the workspace. The broad content search for `cops_contrib|lean-outline|lake-build` returns only the Dec-18 staging pack plus unrelated Lean/Mathlib logs.

The only substantive local draft is the Dec-18 pack:

| File | Content |
|---|---|
| `scratch/portal_wave_lpi145_147/cops_contrib/DESIGN.md` | §1 drafted (never posted) license-clarification issue; §2 design for Lean 4 support: commands 100 `lean-outline`, 101 `lean-read`, 102 `lean-slice`, 103 `lake-build`, JSON 600–603 |
| `scratch/portal_wave_lpi145_147/cops_contrib/lean_outline_prototype.py` | 300-line clean-room, regex-based standalone prototype (no cops code copied) |
| `scratch/portal_wave_lpi145_147/UPSTREAM_STAGING_REPORT.md` | LPI-146B section with the same design and quarantine checklist |

The earlier `subq_cops_recovery.log` is only a tool-call transcript from an interrupted run of this same prompt. It contains no assistant text and no final analysis.

### 1.2 GitHub state (live, read-only)

| Check | Result |
|---|---|
| `gh api repos/1337isnot1337/cops` | default `main`; Python; description "Compact OPerationS: one-token shell commands for coding agents"; license now **PolyForm Noncommercial 1.0.0** (`LICENSE.md` + `NOTICE`); no topics |
| `CONTRIBUTING.md` / CLA | **absent** — no contributor guide, no CLA |
| `gh pr list --state all` (203 PRs) | **every PR authored by `1337isnot1337`** except **#14 `mettavector`** (`fix/pytest-long-diagnostics`, merged). **Zero PRs by `ahrazzle`. Zero `ahrazzle` branches.** |
| Open PRs | #202 `feat/outline-bodies` (28 -x multiple bodies), #203 `test/checked-cli` (test harness reuse) — both owner-authored |
| `gh api repos/ahrazzle/cops` | **HTTP 404 — fork does not exist** (while `ahrazzle` does have forks of `bsd-further`, `solved-conjectures`, `formal-conjectures` etc.) |
| Upstream branches | `main`, `feat/outline-bodies`, `test/checked-cli`, `bench/frame-tomlkit`, `perf/workloads` |
| Issues | #10, #13, #16 all **CLOSED**; no open issues |
| Commit authors (last 100) | 100% `Cinna Davis` |

### 1.3 Verdict for Mission 1

**No unposted PR/draft exists on GitHub**, and no local patch/branch/commit was ever prepared. What exists is an unposted **design + prototype + issue draft** from Dec 18. It was never submitted because the repo then had no license (quarantine under SOP-23) and needed PI sign-off.

**Does it still apply to current `main`?** There is no diff to apply, but the proposal is **substantially stale**:

- Local clone `8c3717b` is **268 commits behind** `34836e7`.
- **Command ID 100 is now taken** by `pr inspect` (`src/cops_codes.py`), so the prototype's `100 lean-outline` collides. Free IDs today: 101–109, 127–129, 134–139, 148–149, 155–169.
- A basic Lean search **already landed**: `112 text lean` matches column-one `theorem|lemma|def|abbrev|structure|inductive` in `src/cops_local_reads.py` and native `native/text.inc`.
- The **license question is resolved** (PolyForm Noncommercial 1.0.0), so the drafted license issue is obsolete; but the licence is non-OSI/noncommercial and needs PI review before contributing.
- Issue #10 items (macOS pytest capture, Python 3.11 startup check, Mac `make` message, `cops/output` pruning) are all fixed or answered by the maintainer.
- The **Lean outline/body/slice/`lake build` ideas remain unaddressed** and are still viable if re-scoped to current IDs and the current `src/` layout.

**Gaps before posting:** re-scope IDs, rebase onto `34836e7`, pass the licence gate, open an `apros` claim issue first (LPI-196), create the `ahrazzle/cops` fork (does not exist), and re-run the native/Python parity tests.

---

## MISSION 2 — Deep portal excavation of `1337isnot1337/cops`

### 2.1 Repo shape

`777` tracked files. Core Python: `13,448` lines across 29 modules in `src/` (largest: `cops_core.py` 1,513, `cops_reads.py` 1,170, `cops_source.py` 1,055, `cops_tokens.py` 1,040, `cops_brief.py` 1,240). Native C17 accelerator in `native/` (`cops.c` + many `.inc`), tests in `tests/` (24k+ lines), benchmarks/replay corpora in `benchmarks/`, docs in `docs/{reference,portable,checked-tasks}.md`, one CI workflow `.github/workflows/portable.yml`, `SHORTCUTS.md` (137 commands), `prompts/cops-rules.md`, `llms.txt`.

Fully read in this pass: `README.md`, `SHORTCUTS.md`, `llms.txt`, `LICENSE.md`, `NOTICE`, `pyproject.toml`, `.github/workflows/portable.yml`, `Makefile`, `prompts/cops-rules.md`, `src/cops_codes.py`, `src/cops_local_reads.py` (relevant region), `src/cops_source.py` (language/dispatch regions), `src/cops_reads.py` (`text_match`), `src/cops_verify.py` (diagnostic parser), `native/text.inc` (text-preset fast path), and the source/text test families. The benchmark replay corpus was inspected structurally, not replayed.

### 2.2 SOP-19 Turn-0 domain-stripped interposition

Command (domain labels stripped to primitives):

```text
PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/portal_ingest_interpose.py \
  --title "1337isnot1337/cops" \
  --text "single-token command names dispatching shell operations for coding agents; compact bounded output; token budget; source declaration indexing; test failure grouping; stable decimal command registry; portable interpreter; native accelerator; git and github reads" --json
```

Full JSON: `scratch/portals/ml_wave_dec20/SOP19_COPS_INTERPOSE.json`.

Result: `7` pillars scored, **1 hit** (`verification_swarm`, score 1) via primitive `multi_agent_collective_ladder` (term: "token budget"); required action `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION`. The RAG top hits are all `rejected_smuggles` / `REJECTED_LEXICAL_SMUGGLE` (e.g. "SQ4_E8Y CUDA upgrade", "KV compression certificates", "Tropical min-plus certificates"). **No exact-operator collision** with our verified SiliQuant/Math0/continuum work; the only overlap is the generic agent/token-budget primitive. Per the Law-5 guard, nothing here justifies forcing a math transfer into a Python CLI project.

### 2.3 Top PR-ready opportunities (non-colliding)

#### OPP-1 (recommended) — Make `112` a real Lean declaration search, with semantic tests

**Evidence (reproduced):**

```text
$ python3 cops.py 112 /tmp/opencode/sample_cops_lean.lean
13:def multiline
# 10 declaration-ish column-one lines; 9 missed:
# @[simp] theorem, private lemma, noncomputable def, protected theorem,
# class, instance, axiom, opaque, example
```

On real Math0 files (current `112 -n 1000` vs a conservative extended regex that keeps column-one matching, allows leading `@[...]` and modifiers, and adds `class|instance|axiom|opaque|example`):

| File | Current `112` | Extended | Missed |
|---|---:|---:|---:|
| `PaperLib/Analysis/SequenceSpace/CopsonInequality.lean` (935 lines) | 18 | 28 | 36% |
| `PaperLib/Optimization/SumOfSquares/CopSOSConvex.lean` (1,467 lines) | 43 | 91 | 53% |

**Why it is real:** the pattern `^(theorem|lemma|def|abbrev|structure|inductive) ` appears twice and must stay in sync: `src/cops_local_reads.py:210-213` and native `native/text.inc:333-344` + `:385`. The native fast path returns "no match" for `@[`, `private`, etc. before ripgrep is consulted, so a Python-only change would silently disagree with the native build. Existing coverage (`tests/test_native_text.py:56-78`) only asserts native/Python *parity* on a fixture containing exactly the six bare keywords; it does not assert that real Lean declarations are found.

**Patch sketch:** extend both matchers to `^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|scoped|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|example)\b`; add a semantic test fixture with attributes/modifiers/multiline names in `tests/test_native_text.py` (and a portable assertion in `tests/test_source.py`); update `SHORTCUTS.md:182`. Small, self-contained, no open-PR collision.

#### OPP-2 (high value, larger) — Bring `.lean` into the declaration engine (`28`, `29`, `114 -s`, `10 -S`)

**Evidence:**

```text
$ python3 cops.py 28 CopSOSConvex.lean
cops: .../CopSOSConvex.lean: unsupported source type (use match for plain text)
$ python3 cops.py 29 IsNonnegOrthantQMod CopSOSConvex.lean
cops: .../CopSOSConvex.lean: unsupported source type (use match for plain text)
$ python3 cops.py 114 -s CopSOSConvex.lean:55
cops: .../CopSOSConvex.lean: unsupported source type
```

`LANGUAGES` in `src/cops_source.py:9-14` lists Python, C, header, C++, JS/TS/TSX, Java, Go, Rust, C#, Ruby, Bash — **no Lean**. So the compact declaration engine, enclosing-scope reads and `10 -S` cannot see Lean at all; only the one-line `112` regex can. This is the natural place to transfer our Lean tooling experience: a dependency-free Lean scanner (namespace/section awareness, attributes, modifiers, `where`/`mutual`, `class`/`instance` fields) feeding `source_document()`/`searched_scopes()`, with `.lean` added to `SOURCE_TYPES`. More work than OPP-1, but it unlocks the whole `28/29/114/10 -S` family for Lean repos and is untouched by any open PR.

#### OPP-3 (small) — Scope the text presets to their languages, or document the generic behaviour

**Evidence:** `python3 cops.py 112 src/cops_codes.py` returns 10 Python `def`s as "Lean declarations"; `python3 cops.py 111 sample.lean` returns Lean `class`/`def` lines as "Python declarations". The three presets are bare regexes over any text (`text_match`), and the native `text_prefix` has no extension filter. Fix: when explicit file paths are given, restrict 110/111/112 to `*.md`/`*.py`/`*.lean` respectively (keep stdin and directories generic), or explicitly document that they are pattern searches, not language filters. `SHORTCUTS.md:180-182` currently promises language-specific answers, so either code or docs should change.

### 2.4 Collision / process gate

- Open PRs #202/#203 touch `src/cops_source.py` + `native/symbols.inc` + `tests/test_source.py` (outline bodies) and `tests/portable_cli.py` + `tests/test_portable_checked_task.py` (harness). **None touch the Lean/text-preset paths.** Branches `bench/frame-tomlkit` and `perf/workloads` are unrelated.
- No open issues at present.
- Licence is **PolyForm Noncommercial 1.0.0**: upstream contribution is permitted for noncommercial purposes, but this is not an OSI licence and needs PI sign-off. There is no CLA or CONTRIBUTING file.
- Per LPI-196, open a concise `apros` claim issue naming the exact files/command before starting; reference `Closes #N` in the PR. There is no `ahrazzle/cops` fork yet, so one must be created for the PR branch.

**Recommended next action:** ship OPP-1 first (small, testable, clear bug), then re-evaluate OPP-2 once the Lean scanner from our prototype is rebased onto `34836e7`.
