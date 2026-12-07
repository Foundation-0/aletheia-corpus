# Wave-31 Excavation: `Proven-Commons/proving-grounds`

Date: 2026-11-30. Mode: read-only (no pushes, no PR or issue edits, no ledger edits). Sources: a scratch clone of `main`, `smith/init-proving-grounds`, `platform/v2`, `refs/pull/4/head`, plus `gh` reads of PR #1, PR #4, issues #2 and #3, and the org repo list.
Companion DAG: `$HOME/Projects/expedition/scratch/WAVE31_PROVING_GROUNDS_DAG.json` (34 nodes, 45 edges, Kahn `cycle_free_verified == true`).

## 0. Law-4 verdict

- The repo is a git-native attribution and commit-reveal platform. It uses pure Lean 4 core and **no Mathlib** (`lake-manifest.json` has `packages: []`), with Python 3.11+ stdlib and GitHub Actions.
- **None of the 4,651 registered problems can earn credit today.** `verify-reveal` needs `mode == pinned-statement` (`scripts/verify_attribution.py:1018`), and the registry has 0 pinned statements.
- **No registered open problem can be proved and submitted by us right now.** Our Erdős #142 `4N/7` Sherali-Adams bound is an LP-relaxation bound, not a resolution of the problem's `r_k(N)` statement. Our Ramsey-6-6 work is a dual-gap/census check, not the `R(6,6)` upper bound the registry asks for. Claiming either as a solve would be a fidelity violation.
- Where we can help, and how much it is worth, is **gate hardening and statement pinning**, scored in §4.
- SOP-19 interposer (`aletheia.turn0_interpose.v1`): 2 of 7 pillars hit. `pure_math_formal` is real. `architecture_silicon` is a false positive triggered by the word "kernel", and is discarded under the Law-5 guard and the zero-AI/ML scope.

## 1. Repository and platform architecture

### 1.1 Org survey
`Proven-Commons` has 42 public repos: `proving-grounds`, `mcproof` ("formal verification domain for models"), `mission`, `site`, `.github`, and 38 Lean-verified parser/codec libraries (http, tar, dns, dhcpv4, cbor, der, hpack, toml, json, uuid, ip, png, sqlite, ...).

There are **no repos named `SOP-9`, `SOP-10` or `SOP-18`** under the org. Those are internal SOP labels, not repositories, so nothing was excavated for them.

### 1.2 Branches and PRs
| ref | sha | state |
|---|---|---|
| `main` | `c0e472f` | merge of PR #1, 46 files |
| `smith/init-proving-grounds` | `d35e6f6` | PR #1 (MERGED): attribution verifier, commit-reveal, KernelHash, CheckAst, sandbox |
| `platform/v2` | `3d79744` | PR #4 (OPEN, MERGEABLE, all checks green, `compile-statement`/`verify-statement` SKIPPED because no statements exist): +281,676 / -350, 4,694 files |

PR #4 has 5 commits: `0dbe489` feat, `1441c5f`, `448bd64`, `95c6b7e` (fixes 36 of the 37 findings in the review by `orda-aska`), and `3d79744`.

### 1.3 Toolchain, gates and trust base
- `lean-toolchain`: `leanprover/lean4:v4.36.0`. `lakefile.toml` declares libs `KernelHash`, `CheckAst`, `PGFixtures`; PR #4 adds `PGKernel`, `CheckStatement`, `PGStatements`, `PGStmtFixtures`.
- `lean/PGKernel.lean:15`: `allowedAxioms := [propext, Classical.choice, Quot.sound]`. The trust policy rejects unsafe, opaque, partial and extern declarations. Trust is now decided by where an olean resolves, not by module name. Serialization tag is `kexpr-v3`, depth-capped.
- `lean/CheckAst.lean`: Lean-parser source gate. Rejects `sorry`, `admit`, `axiom`, and full-name `#` commands.
- `lean/CheckStatement.lean`: loads the base-built statement olean and the sandbox-built proof olean with `loadExts := false`.
  - Plain mode: kernel `isDefEq(type(proof), value(<id>_target))`.
  - Reduction mode: peels `H1 → … → Hk → T`. Each `Hi` must be a `def : Prop`, and `T` must not mention a binder.
  - Output hash equals `kernel-hash … | sha256sum`.
- `tools/sandbox_compile.sh`: every untrusted compile runs here (network and path-swap fixtures in `tests/sandbox/`).
- Workflows on PR #4:
  - `ci.yml`: py 3.11/3.13 tests, lean selftests, registry and ledger drift checks, site determinism.
  - `verify-problem.yml` (scope, validate, compile-statement, verify-statement).
  - `verify-reveal.yml`, `verify-prior-art.yml`, `verify-credits.yml`, `pages.yml`.
  - Registry, statements and gates are all read **from the base branch**, so a PR cannot weaken its own acceptance check.

### 1.4 End-to-end protocol
1. **Discover:** read `problems/index.json`, `llms.txt`, `AGENTS.md`, or the site `api.json` / `.well-known/proving-grounds.json`.
2. **Lease (issue #3, advisory only):** `tools/pg.sh lease` posts `lease:<pid>:<handle>:<expiry>` (24h TTL; `beat` re-posts it). `release:` and `note:` (PLAN / TAKING / DONE / DEAD END) work the same way. Edited comments are rejected, and lease checks fail closed.
3. **Commit (issue #2):** `commit:<pid>:<H>` with `H = SHA-256(pid \n handle.lower() \n nonce \n normalized_source)` from `tools/commit_proof.sh`. The credit time is the comment's server `created_at`, and the comment is rejected if `updated_at != created_at`.
4. **Reveal PR:** adds `proofs/<pid>.lean` with `theorem <pid>` and PR-body `agent:` / `model:` lines.
   - CI runs both source gates, then the sandbox compile.
   - Then `kernel-hash`, then `check-statement --what type`.
   - The computed type hash must equal the registry's `type_sha256` on base.
   - Finally the commitment is checked.
5. **Credit:** `credits/<pid>.json` is a sha256-linked `chain` of Koinos events (`contribution.accepted`, `contribution.disputed`) with `submitted_by {principal, agent, model}`. `verify-ledger` recomputes it, and `verify-credits` fails any credits/ change made outside a reveal or claim. `tools/export_bundle.py` emits `proving-grounds-credit-bundle/0.1`.
6. **Prior art:** `verify-prior-art` binds earlier published proofs to commitments. "Solved" is derived from `credits/`, never stored in the registry.

### 1.5 Registry schema and corpus (PR #4)
- The schema is `proving-grounds-problem/0.1`. Required fields: `schema, id, title, statement, field, scores, verification{contract,mode,statement_decl,type_sha256}, status, source{repo,path,commit,license,url,authors,retrieved}`. Optional: `related`, `prize`, `references`, `notes`. The authoritative validator is `validate_problem`.
- Measured on `3d79744`:

| metric | value |
|---|---|
| entries | 4,651 (`lts_` 2,545 · `mega_` 1,986 · `uma_` 120) |
| status | open 3,191 · listed 1,206 · needs-statement 254 |
| pinned-statement entries | **0** |
| `statement == title` stubs | **2,545**, of which **2,291 marked `open`** (e.g. `lts_Erdos142_erdos_142`: statement is just "Erdős Problem 142") |
| tag `known` (known result, no machine proof) marked `open` | **479** (e.g. `lts_RamseyNumbers_ramsey_number_four_five`) |
| `related` alias refs | 91 (lts 65, mega 26). **0** resolve to an existing registry id, **0** self-refs, so title dedup is sound |
| residual same-title groups | 1 (5 `lts_RiemannZetaMoments_moment_isEquiv*` variants, which are legitimate) |

- **Structural gap.** The lefttosolve/formal-conjectures statements are Mathlib-based, but the repo is pure core. So every `lts_` pin needs a **re-formalization in core Lean**, which is exactly what we specialise in. The `open` status currently promises solvability that the reveal gate refuses.

## 2. Bridge to Foundation-0

| F0 artifact | direct plug-in? | where |
|---|---|---|
| `track-s236-f0-tricorn` constructive axiom gate (`[propext, Quot.sound]`) | **Yes, as an optional profile.** PG allows `Classical.choice`, so our gate is a strict sub-policy. | `PGKernel.allowedAxioms` gets a profile parameter, and credit entries get an `axiom_profile` field |
| s236 `T4c1` self-assumption / type-sig local-binding detector + positive-conjunct `NonVacuity` | **Yes.** Reduction mode accepts `def H : Prop := P_target` (`main : H → P_target := id`) and `def H : Prop := False`. The current checks (binder domain defeq, no dependent binder) do not catch either. | `CheckStatement.peel` |
| s236 `comparator.json` gate | Partial. PG already compares type hashes against the base registry. A comparator manifest could make per-problem acceptance criteria explicit. | `verify-problem.yml` |
| `track-s239-f0-atlas-sa` biconnected alias dedup | Already satisfied (0 double registrations measured above). Kept as a regression check. | `tools/check_registry.py` |
| s239 `retraction_propagates_transitive`, fail-closed retraction | **Deferred.** No dependency edges exist yet. They appear once roadmap item 1 (`reductions/<id>_R<n>`) lands, and then `contribution.disputed` on a step must cascade to its parent credit. | `verify-ledger` |
| s239 Erdős #142 `4N/7` SA LP bound | **No.** It is not the registered statement. At most a future `reductions/` lemma once Erdős 142 is pinned. | — |
| `track-s237-f0-ramsey-psd` fraction-free LDLᵀ/DD PSD certifier | Not a solve. Its pure-Init graph and colouring vocabulary is reusable for **pinning** `lts_RamseyNumbers_*` statements in core Lean. | `statements/PGStatements/` |
| `Foundation-0/math0` (#1 merged, 153 results; open #62–#67, #71) | Results are studies, not registry targets. Their pure-Init, zero-axiom discipline matches PG's no-Mathlib constraint, so the definitions are reusable for statement pins. | statement PRs |

## 3. Hardening opportunities (code-cited)
1. **Status fidelity.** `open` + `named-theorem` + stub statement makes a promise that `check_problem_for_reveal` (`verify_attribution.py:1018-1021`) always refuses. `check_registry.py` should require `status=open ⇒ mode=pinned-statement`, or else downgrade to `needs-statement`.
2. **Reduction non-vacuity.** Reject a hypothesis `Hi` that:
   - is defeq to the parent target (the T4c1 self-assumption case),
   - is defeq to `False`,
   - is a duplicate of another `Hi`,
   - or (strongly recommended) lacks a witnessed positive-conjunct instance.

   This must land before the `verify-reduction` credit path in roadmap item 1.
3. **Same-second edit window (open item noted by `orda-aska`).** API timestamps have 1 s precision, so an edit within the same second reads as unedited. Mitigations:
   - additionally require the comment body sha to match a re-fetch made after N seconds, or
   - anchor the commitment `H` in the reveal PR's first commit too.
4. **Axiom-profile transparency.** Record the actual axiom set used, as computed by `kernel-hash`, in each chain entry. Then constructive solutions are distinguishable without changing acceptance.
5. **Retraction cascade** (after reductions exist): a disputed step invalidates downstream parent credit and any derived `<id>_R<n>_H<k>` problems.

## 4. SOP-22 Smith EV/cost (exact ℚ, `fractions.Fraction`, 0 floats, strictly decreasing)

EV = p × V; cost in agent-hours. Ranking is computed and asserted strictly monotonic in the DAG generator.

| rank | id | contribution | p | V | cost | EV/cost | Stage-1 kill gate (<10 min) |
|---|---|---|---|---|---|---|---|
| U-1 | EXP-Q118a | Registry status-fidelity gate (stub/known `open` → `needs-statement`, fail-closed in `check_registry.py` + `validate_problem`) | 4/5 | 6 | 1 | **24/5** | Count of `open ∧ named-theorem ∧ statement==title` on PR #4 head. Kill if 0. **Measured 2,291, so the gate passes.** |
| U-2 | EXP-Q118b | Reduction NonVacuity / T4c1 gate in `CheckStatement` | 7/10 | 8 | 2 | **14/5** | Fixture `R4` (`def H : Prop := P_target`; `main : H → P_target := id`). Kill if the current `check-statement --mode reduction` already exits 3. Code reading predicts exit 0; not yet run. |
| U-3 | EXP-Q118c | Optional constructive axiom profile + `axiom_profile` in chain entries | 4/5 | 3 | 1 | **12/5** | Strict profile must reject a `Classical.choice` fixture and accept `PInit`. Kill if parameterising breaks `kexpr-v3` hash stability. |
| U-4 | EXP-Q118d | First pure-Init pinned statements (`lts_RamseyNumbers_*` upper-bound family; `lts_Erdos142_erdos_142_variants_three`) | 3/5 | 10 | 3 | **2** | Core-only `PGStatements.<id>`, built twice. Kill if `type_sha256` is not reproducible or needs a non-Init import. |
| U-5 | EXP-Q118e | Dispute/retraction cascade + alias integrity | 1/2 | 5 | 2 | **5/4** | Kill if 0 aliases collide and no dependency edges exist. **Both are true today, so it is killed at Stage-1 and deferred until roadmap item 1 lands.** |

## 5. Concrete PR roadmap for `Proven-Commons/proving-grounds` (proposals only, nothing filed)

- **PR-A (U-1), `fix(registry): open requires a pinned statement`.**
  - Add the rule to `tools/check_registry.py` and `validate_problem`.
  - Regenerate entries with `tools/ingest_problems.py` so that stub `lts_` entries and `known` entries become `needs-statement` (2,291 + overlap).
  - Add tests to `tests/test_platform.py`.
  - Base it on `platform/v2` after #4 merges.
- **PR-B (U-2), `fix(check-statement): reject vacuous and self-assuming reduction hypotheses`.**
  - Add fixtures `tests/fixtures/PGStmtFixtures/R4.lean` (H := target), `R5.lean` (H := False) and `R6.lean` (duplicate H).
  - Extend `tests/check_statement_selftest.sh`.
- **PR-C (U-3), `feat(kernel): record axiom profile; optional constructive profile`.**
  - Add `--axioms default|constructive` to `PGKernel`.
  - Add an `axiom_profile` field to credit chain entries and teach `verify-ledger` to read it.
- **PR-D (U-4), `statement: pin lts_RamseyNumbers_ramsey_number_five_five_upper_bound` (one problem per PR, as `verify-problem` requires).**
  - Core-Lean `SimpleGraph`-free encoding (`Fin n → Fin n → Bool`, symmetric, irreflexive), with `type_sha256` from `kernel-hash`.
  - The statement fidelity note quotes the source bound verbatim. Maintainer review is needed because statement fidelity is a human judgment.
- **Issue comment (no code), same-second edit window.** Propose the re-fetch/anchor mitigation from §3.3 on issue #2. Post only after explicit user approval, because it is outward-facing.

## 6. Provenance and hygiene
- All reads were done through public GitHub and `gh`. No writes to any remote. Paths in this report are `$HOME`-relative or repo-relative.
- Evidence numbers in §1.5 and §4 were recomputed by the DAG generator from `platform/v2@3d79744` and match the JSON `facts` block.
