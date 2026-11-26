# External & Deterministic Delta-1 Audit — `aletheia` `CS-26` Context Lifecycle & Cache Hygiene (`#4156`)

- **Audit ID / Priority Item:** `AUDIT-ALETHEIA-CONTEXT-HYGIENE` (`#4156`, Delta-1 post-Fix-1)
- **Target Repo & Branch / Commit:** `publish/aletheia-context-lifecycle` (`feat/context-lifecycle-hygiene @ 65218995823358a50e7ddfd8d9d66afa743cbee4`, parent `origin/main @ 49abcbac6641328f8a980690ee4dbbe05008a779`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `DIRTY=0`, `PYC=0`, exact `26` changed files, `0` remaining `CS-15` references across all Context-Lifecycle files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Prior Delta-1 Review (`claude 2.1.332`, `NEEDS-FIX`, `HIGH 0 · MED 2`) surfaced `CS-15` ID collision and missing cached input read cost `+ c_hit * L` on compaction; Delta-1 fixes authored cleanly via `muse`, then re-audited end-to-end below.
  - Disjoint External Collaborator (from D1 `claude 2.1.332` and D1-fix author `muse`): **`vibe 3.1.4` (`mistral-large-4-0`, `--thinking medium`, read-only `read_file` on `/dev/shm/cr_cs26_d1`)** (`6,437 B` / `52` lines, `RC=0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `26/26` repo-vs-archive SHA-256 match, `aletheia audit-check . --no-isolated --strict-ancestors --strict-unseeded --scripts tests/test_context_hygiene_r5.py` (`PASS`), `aletheia safety-scan` delta vs `origin/main` (`0` new findings), `3× -I` CLI `--self-test --json` parity, `34/34` R5 ×3, `10/10` spec count binding, `299/299` full `tests/run_all.py` (`13/13` mutation self-check, `0` bare asserts), `55/55` dual `aletheia mutate`, and `0/0` AST `BoolOp` check
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 1` non-blocking traceability nit)

---

## 1. Audited Artifact SHA-256 Manifest (`26` Changed Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `.agents/plugins/aletheia-research/rules/AGENTS.md` | `806ac22a6f9ecd326b8b1250a33cad1a98ce7e3a7b958fa2729125a5a32277bf` |
| `.agents/plugins/aletheia-research/skills/aletheia-research/SKILL.md` | `b1a74a3eb8fa9964a34af3ea7222d9495b4604e9fba7d1f0fe485a890f1978db` |
| `.agents/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md` | `74b33b01de046e121779c9b6ef55c653432ced8b945dc930bb453faf4b7e59de` |
| `AGENTS.md` | `e146cb80393821022dfa7d85c8bcdd2935e1a277cbfc3c2b9ac21abbccc8b568` |
| `README.md` | `f800c5d51d532f799ed0c52d16ba0a3cba7369803c41e3d3af9abf000c320db9` |
| `adapters/antigravity/README.md` | `17dacb417c318391ca855d32cc637dde4e92bc1a4e15da8620f55c7baecbd66a` |
| `adapters/claude-code/CLAUDE.md` | `33ec17172e5633d8f8ec2d1bc2dbe002d6528a393e0dbd9c3f5ff372720ebf24` |
| `adapters/claude-code/commands/aletheia.md` | `0559f939fb00f0ea1ec57223099c4e657175fa8928819e1d9d1cfed17ca419fc` |
| `adapters/codex/AGENTS.md` | `55e991fec510fe0d39767ba6b855380463e59fa14f51d2f2afb1f7716a2a7a80` |
| `adapters/cursor/.cursor/rules/aletheia-research.mdc` | `2fe35d433edea1387c128b42a72231d5c0cd4c83ee1a4aef92490ed0645c6823` |
| `adapters/gemini-cli/GEMINI.md` | `a8cb417aee2e8a73da00f93c8ead94f3a2bbdbe6691fa22680bbcc41d667061f` |
| `adapters/generic-llm/SINGLE_AGENT_LOOP.md` | `895cde83e253db1392e524e60c51997a6bd6f04183827f54ef0c0910001f9ec` |
| `adapters/generic-llm/SYSTEM_PROMPT.md` | `05214dac79361ec05c3d15ad8457bf8ca431fecfb39a14a948dcb5a121168672` |
| `aletheia/__init__.py` | `daa59720d8a2de4ca4f06f7378839e6b3742d315b53c83c3acb1018bdc7b97af` |
| `aletheia/cli.py` | `a497fc4625d9d0bd0e37bafd5a363fbba37eac4250a1d0b5ba8f9e526ffaf7dc` |
| `aletheia/context_hygiene.py` | `9fef28548dd33f37b243b4f7d066c67aee2690c2d79eeb388d2252f74a6e0c12` |
| `aletheia/scaffold.py` | `712e1e4a55970a14d21d8f4ad6b1c1e5260cf73e98d107841655a93a5cee6fce` |
| `prompts/coordinator.md` | `ae9cbeb3de52259e467cddd94797bb5953e862f26b950703c67dbbbe8b889fbb` |
| `prompts/domain-probe.md` | `3a086170a63d84594ff2188f8c933fcec9f7b4def8d1e0ec6cace3901d3c362c` |
| `prompts/peer-weaver.md` | `eddf3c2071c74baa2a570c6ee329789a118af842317837d0ae7cc5e03a04f5c7` |
| `prompts/portal-keeper.md` | `37ae49c21192771e7d74a8d768d3466d1843f2f290f6d3b3d5db8bdb8e029a38` |
| `prompts/single-agent-loop.md` | `49f030c7dbd4faef8c09c42f5469f27c501836f02434967ea960ababf135d86b` |
| `prompts/synthesizer.md` | `d3abd84583cac4c2e8a74902b7724f3dca7391910b655704bf60f1565f476f10` |
| `prompts/verifier-tomography.md` | `c05ce0bed4038a631f34f67d0e257a2b8e9c8dbfd0ef239e4223990b4ecebdb7` |
| `spec/proposals/CONTEXT_LIFECYCLE_AND_CACHE_HYGIENE.md` | `6f2f95a29c8b9529e3aacb795275f7c26bc49f9b77d09294c542a6a96b6c44fc` |
| `tests/test_context_hygiene_r5.py` | `7fc370ff0827472f704672e4277c0c5d123e2d41d2ad980131e7c397de2dabd8` |

---

## 2. Deterministic, Mutation, & Full-Suite Matrix (`100% PASS`)

| Gate | Scope / Command | Observed Result |
|---|---|---|
| Git Topology & Cleanliness | `git merge-tree --write-tree origin/main HEAD`; `26/26` repo == `/dev/shm/cr_cs26_d1` SHAs; `CS-15` scan | **`RC=0`**, **`26/26` match**, **`0` `CS-15` hits**, `DIRTY=0`, `PYC=0` |
| `aletheia audit-check` & `safety-scan` | `audit-check . --no-isolated --strict-ancestors --strict-unseeded --scripts tests/test_context_hygiene_r5.py`; `safety-scan .` vs `origin/main` | **`PASS`** (`763` files, `0` leaks/bare-asserts/path); `safety-scan` **`48 == 48`** (**`0` new findings** vs `origin/main`) |
| `3× -I` CLI & Suite Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`main(['context-hygiene','--self-test','--json'])` via `sys.path.insert(0, repo)` & `tests/test_context_hygiene_r5.py`); `test_spec_count_binding.py` | Bit-identical stdout SHA-256 `2e389c127c1831c6880559ce84afa925b8bf7d1eaeab213cc15eb4a9fbcdb6c0` ×3; R5 **`34/34 OK ×3`** (`0.472s`, `0.467s`, `0.437s`); spec binding **`10/10 OK`** (`0.073s`) |
| Full Repository Test Run | `PYTHONPATH=. python3 -B tests/run_all.py` | **`299/299 OK`** (`102.872s`, `failures=0`, `errors=0`, `13/13` internal mutate, `self_audit_r1_r4 passed=True`, `0` bare asserts) |
| Dual `aletheia mutate` & `BoolOp` | `mutate aletheia/context_hygiene.py --work-root . --add-cwd --max-mutants 0 --timeout 30` (`default` & `--guards require_ok`); whole-file AST `BoolOp` check | **`55/55 = 100.0%` KILLED** (`default`) & **`55/55 = 100.0%` KILLED** (`require_ok`), `0` survived; **`0/0` `BoolOp` nodes** (module AST purity checked by `test_32`) |

---

## 3. Closure of Prior Delta-1 Findings & Coordinator Ruling (`vibe` `mistral-large-4-0`, `PASS`)

1. **Prior MED-1 (`CS-15 -> CS-26` Rename, `NONE`):** `CS-26` owns Context Lifecycle cleanly across `spec/proposals/CONTEXT_LIFECYCLE_AND_CACHE_HYGIENE.md:1,5`, `aletheia/context_hygiene.py:2`, `aletheia/cli.py:16,231-232`, `tests/test_context_hygiene_r5.py:2`, and all agent/prompt files (`0` remaining `CS-15` references). `spec/proposals/SERENDIPITY_AND_UNMERGED_PR_MINING.md` cleanly keeps `CS-15` (`Merged-Only Tunnel Vision`); `tests/test_spec_count_binding.py:120-121` (`10` gates, `R1-R7`) and `spec/twin_contract.json` align cleanly.
2. **Prior MED-2 (`summarize_and_compact_cost` Cached Input Read Term, `NONE`):** `evaluate_reactivation_policy` (`aletheia/context_hygiene.py:209-280`) defaults `c_hit = Fraction(1, 10)` (`:218`), computes exact `compact_cost = hit * ctx + out * summary + miss * (system + summary)` (`:235`), sets `crossover = _frac_div(out * summary + miss * (system + summary), miss - hit)` iff `miss > hit` else `None` (`:236-238`), and matches `CONTEXT_LIFECYCLE_AND_CACHE_HYGIENE.md` §3 as well as `test_03`/`test_05`/`test_06` and `run_context_hygiene_self_test` (`compact_cost = "98000/1"`, `crossover = "780000/29"`).
3. **Exception Mapping, Zone-B Hygiene, & `test_34` R5 Coverage (`NONE` + `1 LOW` nit):**
   - `RecursionError` maps deterministically to `CONTEXT_HYGIENE_JSON_DEPTH` in `_loads_strict_exact` (`aletheia/context_hygiene.py`).
   - `tests/test_context_hygiene_r5.py:605-641` (`test_34_json_depth_recursion_surrogate_key_relative_path_and_dual_oversize`) proves mocked `RecursionError`, depth-100 recursion under `sys.setrecursionlimit(20)`, lone UTF-16 surrogate key rejection, relative `"board_rel.jsonl"` / `"sym_rel.jsonl"` (`anchor="."`), and dual-oversize single-message deduplication (`2` findings, `oversize_messages == 1`).
   - Pure-Q AST purity (`0` `Div`/`float`/`assert`/`BoolOp`, `test_32`), `O_DIRECTORY | O_NOFOLLOW` ancestor walk, `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` FIFO refusal, closed-pipe `EPIPE -> RC=2`, and CLI/proposal parity all pass cleanly.
   - **LOW-1 (non-blocking nit):** `aletheia/errors.py` does not exist separately (`AletheiaError` lives in `strict_io.py` and `CONTEXT_HYGIENE_*` codes are inline string literals, noted purely for doc traceability).

---

## 4. Verdict

**`PASS`** — All `#4156` coordinator ruling items and prior `claude` Delta-1 MED findings are closed (`vibe` `mistral-large-4-0` `PASS`, `HIGH 0 · MED 0 · LOW 1`), `299/299` `tests/run_all.py` + `34/34 OK ×3` + `55/55` dual `mutate` + `0` new `safety-scan` hits, and `merge-tree RC=0` — ready for PR push/ship.
