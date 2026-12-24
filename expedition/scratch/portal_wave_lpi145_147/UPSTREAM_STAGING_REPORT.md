# Wave 3B Upstream Staging & Design Report

**Date:** 2026-12-18 (UTC) · **Mode:** strictly read-only vs all remote repos. Zero `git push`, zero `gh pr create`, zero `gh issue create`. All contributions staged locally for PI sign-off per SOP-23.
**Governing SOPs:** SOP-9, SOP-10, SOP-18, SOP-19, SOP-20, SOP-23.
**Voice:** all external prose drafted per `apros` skill (composed research register).

---

## LPI-147 — `google-deepmind/formal-conjectures` Upstream Staging Pack

### Repo facts (verified via `gh api`, read-only)

| Field | Value |
|-------|-------|
| License | Apache-2.0 (clean) |
| Lean toolchain | `leanprover/lean4:v4.34.1` (pinned) |
| Mathlib | v4.34.1 |
| CLA | Google CLA required |
| Our existing PR | #10780 (OEIS/54767, OPEN, ahrazzle) — zero other ahrazzle PRs |
| CONTRIBUTING | Statement-only formalisations welcome; solved variants of open conjectures in scope; new solved problems out of scope |
| PROOFS.md | Long proofs hosted externally via `formal_proof` attribute; Palomar registry preferred for `research solved` |

### FC ErdosProblems files fetched (verbatim copies in `fc_statements/`)

| File | Lines | Key declarations | `of_abc` variant? |
|------|-------|-----------------|-------------------|
| `936.lean` | 61 | 4 open variants (powerful numbers) | **No** — all 4 parts are `research open` |
| `373.lean` | 110 | `erdos_373`, 5 variants | Yes: `of_limit`, `of_lower_bound`, `of_abc` |
| `935.lean` | 151 | `parts.i/ii/iii`, 4 variants | Yes: `parts_i_of_abc`, `parts_iii_of_abc` |
| `977.lean` | 105 | `erdos_977`, 5 variants | Yes: `factorial_of_abc` |
| `393.lean` | 440 | `HasWidth`, `f`, test theorems | (large file, test-heavy) |
| `367.lean` | 219 | `B r n`, 8+ variants | Yes: `higher_full_parts_abc_two` |
| `208.lean` | 62 | 3 open parts (squarefree gaps) | No |

### Collision check

| Candidate | FC target file | Exists? | Collision? |
|-----------|---------------|---------|------------|
| OEIS A357583 | `FormalConjectures/OEIS/357583.lean` | **No** | None — new file |
| Erdős #616/#644 | `FormalConjectures/ErdosProblems/{616,644}.lean` | **Yes** (statement-only, `sorry`) | Partial — our regime closures are *new variants*, not replacements |
| Fuss–Catalan A355350/A355360 | `FormalConjectures/OEIS/{355350,355360}.lean` | **No** | None — new files |
| Weierstrass–Eisenstein p² | (new OEIS or Erdos file) | **No** | None — new file |
| Erdős #936 `of_abc` | `FormalConjectures/ErdosProblems/936.lean` | **Yes** (4 open variants, no `of_abc`) | None — we add a *new* `of_abc` variant alongside existing open ones |

### Toolchain compatibility: Lean v4.34.1 (FC) vs v4.36.0 (math0)

**Gap:** math0 proofs are built on Lean 4.36.0 (pure-`Init`). FC pins v4.34.1.

**Compatibility assessment:**
- Pure-`Init` proofs (no mathlib) are **mostly forward-compatible** — `Init` is stable across 4.34→4.36.
- **Risk areas:** `omega` tactic improvements, `decide +kernel` behaviour, `module` system syntax (introduced ~4.34), `set_option` defaults.
- **Action required:** each candidate proof must be re-checked against v4.34.1 before PR submission. A CI job or local `lake build` with `leanprover/lean4:v4.34.1` toolchain override is the gate.

### Candidate 1: OEIS A357583 — Kurkov/Bell row polynomials

- **Source:** math0 `lean/Math0/Frontier/OEIS/A357583.lean` (144 lines, commit `66d355b`)
- **Result:** Both parts of Kurkov's conjecture proved — row polynomials of convolution triangles equal `x*R(n,1)` for Bell numbers and arbitrary integer sequences.
- **Axioms:** standard only (`propext`, `Classical.choice`, `Quot.sound`), verified by `#math0_settles`.
- **FC target:** New file `FormalConjectures/OEIS/357583.lean`
- **Pattern:** Follow PR #10780 — statement with `by sorry` in FC, external `formal_proof` link to immutable commit.
- **Status:** READY_TO_STAGE (pending v4.34.1 compat check + Google CLA).

### Candidate 2: Erdős #616 & #644 regime closures

- **Source:** math0 `studies/erdos-open-progress/erdos-616-644/lean/Erdos616And644.lean` (2330 lines, commit `0bbf57d`, branch `feat/erdos-616-644-lean-theorems`, math0 PR #188 OPEN)
- **Result:** 13 theorems in pure-Init Lean 4.36.0. Complete unconditional closure of ALL 4-intersecting hypergraphs (`11*t ≤ 2*r + 9`), exact m=4 Farkas bounds, alpha≥1/2 closure for #644.
- **FC target:** `FormalConjectures/ErdosProblems/616.lean` and `644.lean` already exist with `sorry` statements. Our contribution adds **new `variants.*` theorems** (regime closures), not replacements.
- **Status:** READY_TO_STAGE (pending v4.34.1 compat check).

### Candidate 3: All-r Fuss–Catalan quasimodular A355350/A355360

- **Source:** math0 `results/oeis-all-r-fuss-catalan-quasimodular/` (commits `b4ae088`, `d012f2d`, `bb2f250`; branch `palomar/all-r-fcq`)
- **Result:** Master Formula polynomial hierarchy across all columns k≥1 and all r∈ℚ. Sharp k=13 Ramanujan Δ onset. Lagrange–Burgers flow.
- **Scale:** ~800KB of Lean across 9 modules. This is a **large** contribution.
- **FC target:** New files `FormalConjectures/OEIS/355350.lean` and `355360.lean` (statement + `formal_proof` link to external repo, per PROOFS.md long-proof policy).
- **Status:** READY_TO_STAGE (statement-only in FC; proof hosted externally).

### Candidate 4: Weierstrass–Eisenstein all-primes p² cusp congruence

- **Source:** math0 `results/oeis-all-r-fuss-catalan-quasimodular/AllRFussCatalan/WeierstrassPadic.lean` (8247 lines, commit `98cc62a`)
- **Result:** Exponential identity, closed non-recursive master formula, all-primes p≥5 modulo-p² cusp-form congruence, verified exact witnesses.
- **Axioms:** strictly `[]` or `[propext]` (purest tier).
- **FC target:** New file or variant within Fuss–Catalan OEIS entries.
- **Status:** READY_TO_STAGE.

### Candidate 5: Erdős #936 — all 4 parts `of_abc`

- **FC existing file:** `FormalConjectures/ErdosProblems/936.lean` has 4 `research open` variants (powerful numbers: `2^n±1`, `n!±1`).
- **Our contribution:** Add `erdos_936.variants.*_of_abc` theorems — conditional proofs that `ABC.abc` implies each of the 4 parts.
- **Pattern:** Exactly mirrors existing FC patterns in `373.lean` (`of_abc`), `935.lean` (`parts_i_of_abc`), `977.lean` (`factorial_of_abc`), `367.lean` (`higher_full_parts_abc_two`).
- **Import needed:** `public import FormalConjectures.Wikipedia.ABC` (already used by 373/935/977/367).
- **Status:** NEEDS_PROOF — the conditional `AbcConjecture → Erdos936` proof must be written and verified before staging. This is a **new proof obligation**, not an existing math0 result.

### Draft PR proposals (apros-voiced, for PI sign-off)

---

**PR-A: OEIS A357583 — Kurkov row polynomial recursion**

> **Title:** `feat(OEIS/357583): formalize Kurkov's row polynomial recursion`
>
> **Body:**
>
> Adds a statement-only formalisation of [OEIS A357583](https://oeis.org/A357583): Mikhail Kurkov's conjecture that the row polynomials of a convolution triangle equal `x*R(n,1)` where `R` satisfies his recursion. Both the Bell-number case and the general integer-sequence case are stated.
>
> The statement keeps its `by sorry` body per PROOFS.md. A complete, sorry-free Lean 4 proof (~144 lines, standard axioms only) is hosted externally and linked via the `formal_proof` attribute.
>
> Proof (immutable commit): [link to be inserted at submission time]
>
> Verified locally: `lake build` exits 0, `#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
>
> AI assistance: prepared with an AI coding assistant; the linked proof was built and axioms-checked locally before linking.

---

**PR-B: Erdős #616/#644 — regime closure variants**

> **Title:** `feat(ErdosProblems/616,644): add machine-checked regime closure variants`
>
> **Body:**
>
> Adds new `variants.*` theorems to the existing Erdős #616 and #644 files, recording machine-checked regime closures that complement the open conjectures:
>
> - **#616:** Complete unconditional closure of all 4-intersecting hypergraphs (`11*t ≤ 2*r + 9`), exact m=4 Farkas bounds, universal Helly-order cases.
> - **#644:** Sharpened Fano static killing lemma, alpha≥1/2 closure matching Erdős's conjectured constant 3/4.
>
> The original open conjectures are untouched. Each new variant is a `research solved` statement with a `formal_proof` link to an externally hosted, sorry-free Lean 4 proof (13 theorems, pure-Init, standard axioms only).
>
> Proof (immutable commit): [link to be inserted at submission time]
>
> AI assistance: prepared with an AI coding assistant; proofs built and axioms-checked locally.

---

**PR-C: OEIS A355350/A355360 — Fuss–Catalan quasimodular hierarchy**

> **Title:** `feat(OEIS/355350,355360): formalize all-r Fuss-Catalan quasimodular hierarchy`
>
> **Body:**
>
> Adds statement-only formalisations of Paul D. Hanna's bilateral triangular-number equations ([A355350](https://oeis.org/A355350) at r=0, [A355360](https://oeis.org/A355360) at r=1) and their quasimodular column structure.
>
> The statements keep `by sorry` bodies per PROOFS.md. The complete proof — a Master Formula polynomial hierarchy across all columns k≥1 and all rational r, with the sharp k=13 Ramanujan Δ onset — is hosted externally (~800KB Lean, pure-Init 4.36.0, zero mathlib) and linked via `formal_proof`.
>
> Proof (immutable commit): [link to be inserted at submission time]
>
> AI assistance: prepared with an AI coding assistant; proofs built and axioms-checked locally.

---

**PR-D: Erdős #936 — abc-conditional variants**

> **Title:** `feat(ErdosProblems/936): add abc-conditional variants for all four parts`
>
> **Body:**
>
> Adds `erdos_936.variants.*_of_abc` theorems recording that the abc conjecture (`ABC.abc`) implies each of the four open parts of Erdős problem #936 (powerful values of `2^n±1` and `n!±1`).
>
> This follows the established pattern in `373.lean` (`of_abc`), `935.lean` (`parts_i_of_abc`), `977.lean` (`factorial_of_abc`), and `367.lean` (`higher_full_parts_abc_two`).
>
> The original open conjectures are untouched. Each new variant is `research solved` with a `formal_proof` link.
>
> Proof (immutable commit): [link to be inserted at submission time — proof still in development]
>
> AI assistance: prepared with an AI coding assistant.

---

### Staging checklist (per SOP-23)

- [ ] Google CLA signed by PI
- [ ] v4.34.1 compatibility check on each candidate proof
- [ ] Palomar registry entries created for each `research solved` variant
- [ ] External proof repos pushed to ahrazzle-owned GitHub repos (immutable commits)
- [ ] PI sign-off on each PR body above
- [ ] **THEN ONLY:** `gh pr create` against `google-deepmind/formal-conjectures`

---

## LPI-146B — `1337isnot1337/cops` Cross-Pollination & Contribution Drafts

### Repo facts

| Field | Value |
|-------|-------|
| License | **null — NO LICENSE FILE** (quarantined per SOP-23) |
| Language | Python 3.11+ |
| Stars | 38 |
| Latest release | v0.15.0 |
| Author | Cinna Davis (`1337isnot1337`) |
| Open issues | #16 (token regression benchmark), #10 (Claude Code notes) |
| Open PRs | #15 (C/C++ indexed definitions) |

### Source inspection summary

- **`cops_symbol.py`** (19.5KB): Commands 27/28/29 — Python AST-based symbol reads. `definitions()` scans AST for `FunctionDef`/`AsyncFunctionDef`/`ClassDef`, returns source spans. `section_spans()` bounds live AST on large modules. Text budget 4800 chars, preview 6000 chars.
- **`cops_codes.py`** (15.2KB): Command ID registry. Groups occupy IDs 1-179. JSON offset +500. Free ranges: 100-109, 127-129, 134-139, 147-149, 155-169, 180+.
- **`cops_pytest_agent.py`** (18.6KB): Opt-in compact pytest terminal reporter. Groups failures, shows one example + count.
- **Issue #16:** Independent benchmark showing cops *raised* total tokens on 4 agents (+17.8% to +45.3%) for a code-writing task. Read-heavy savings may not apply to write-heavy tasks.

### Deliverable (a): License-clarification issue draft

See `cops_contrib/DESIGN.md` §1. Key points:
- Friendly, collaborative tone (apros informal register)
- Notes concrete contribution interest (Lean 4 / `lake build` support)
- Asks which license she intends
- No internal IDs, no host paths

### Deliverable (b): Lean 4 support design + clean-room prototype

See `cops_contrib/DESIGN.md` §2 and `cops_contrib/lean_outline_prototype.py`.

**Proposed command IDs:**

| ID | Command | Mirrors | Function |
|----|---------|---------|----------|
| 100 | `lean-outline` | 28 | List `theorem`/`lemma`/`def`/`structure`/`inductive` declarations + line ranges |
| 101 | `lean-read` | 27 | Read declaration bodies by name |
| 102 | `lean-slice` | 114 | Bounded line-range reading |
| 103 | `lake-build` | 53/pytest | Compact `lake build` error reporter |

JSON forms: 600-603 (add 500).

**Prototype status:** Clean-room, regex-based (zero tree-sitter dependency), written from public SHORTCUTS.md conventions. No cops source code copied. Stored ONLY in `cops_contrib/`.

### Quarantine compliance

- [x] Zero cops code copied into Aletheia or any other repo
- [x] Prototype is clean-room (written from public docs, not from cops source)
- [x] License-clarification issue drafted but NOT submitted
- [ ] PI sign-off required before opening the issue
- [ ] License resolution required before any code contribution

---

## LPI-146A — `Cranot/roam-code` Aletheia Weaving Blueprint

### Repo facts (verified via `gh api`)

| Field | Value |
|-------|-------|
| License | Apache-2.0 (clean) |
| Language | Python ≥3.11 |
| Stars | 518 |
| Latest release | v14.4.0 (2026-12-18) |
| CLI commands | 288 |
| MCP tools | 259 total, 17 in default `core` preset |
| Languages | 28 (tree-sitter / tree-sitter-language-pack) |
| Install | `pip install roam-code`, local SQLite at `~/.roam/` |
| API keys | Zero |

### Lean support: **NOT supported**

- `.lean` is **absent** from `EXTENSION_MAP` in `src/roam/index/parser.py`
- No `lean_lang.py` extractor in `src/roam/languages/`
- No Lean grammar in the dedicated extractor list (`docs/language-support.md`)
- Tier 2 generic tree-sitter walker does not include Lean

**Consequence:** roam-code cannot index `.lean` files today. For Aletheia's Lean-heavy repos (math0, abc-lean), roam-code provides **zero** symbol navigation value. It is useful **only** for the Python/C++/Rust repos.

### MCP `core` preset (17 tools)

```
roam_alerts, roam_ask, roam_batch_search, roam_coupling, roam_dead_code,
roam_deps, roam_diagnose_issue, roam_fetch_handle, roam_file_info,
roam_grep, roam_metrics, roam_prepare_change, roam_search_symbol,
roam_taint, roam_understand, roam_uses  (+ roam_expand_toolset meta-tool)
```

8 selectable presets: `core`, `review`, `refactor`, `debug`, `architecture`, `compliance`, `compile-curated`, `full`.

### Integration plan: roam-code → aletheia-research (SOP-20)

**Target repos (non-Lean):**

| Repo | Primary languages | roam-code value |
|------|-------------------|-----------------|
| `expedition` | Python | High — symbol navigation, impact analysis |
| `siliquant` | Python/C++/CUDA | High — cross-language call tracking |
| `transverse-interp` | Python/C++ | Medium-High |
| `optifab` | Python/Rust | High — Rust extractor is dedicated |

**Integration architecture:**

```
Aletheia Coordinator
  ├── SOP-20 context budget manager
  │     └── roam-code MCP server (core preset, 17 tools)
  │           ├── roam_search_symbol  → "where is X defined?"
  │           ├── roam_uses           → "who calls X?"
  │           ├── roam_impact         → "what breaks if I change X?"
  │           ├── roam_prepare_change → "what should I read before editing?"
  │           └── roam_deps           → "what does this module depend on?"
  ├── Lean repos (math0, abc-lean) → existing pure-Init toolchain (roam-code N/A)
  └── Python/C++/Rust repos → roam-code indexed symbol graph
```

**Context-budget benefits (SOP-20):**

| Without roam-code | With roam-code (core preset) |
|-------------------|------------------------------|
| `rg` sweep: 5-50KB raw output | `roam_uses X`: 200B-2KB structured JSON |
| Manual caller tracing | Indexed call graph, one query |
| No impact analysis | `roam_impact X`: ranked caller list |
| Repeated file reads | `roam_fetch_handle`: paginated, on-demand |

**Deployment steps:**

1. `pip install roam-code` in Aletheia coordinator environment
2. `roam index` on each target repo (one-time SQLite build per repo)
3. Configure MCP server with `ROAM_MCP_PRESET=core` (17 tools, not 259)
4. Wire `roam_search_symbol` / `roam_uses` / `roam_impact` into SOP-20 symbol query path
5. Set `.roamignore` to exclude build artifacts, `.git`, vendored code
6. Measure token savings vs `rg` baseline on first 10 symbol queries

**Caveats:**

- SQLite index build cost per repo (one-time, amortized)
- 17-tool MCP footprint is reasonable; avoid `full` preset (259 tools)
- Lean repos get zero value — keep existing pure-Init toolchain for those
- `tree-sitter-language-pack` may download parser bundles on cold cache (network boundary review per `docs/network-boundary.md`)

---

## License compliance summary

| Repo | License | Status | Action |
|------|---------|--------|--------|
| `google-deepmind/formal-conjectures` | Apache-2.0 | Clean | Stage PRs for PI sign-off |
| `Cranot/roam-code` | Apache-2.0 | Clean | Integration plan approved for PI review |
| `1337isnot1337/cops` | **null** | **Quarantined** | License-clarification issue first; zero code copied |
| `facebookresearch/atlas-lean` | NOASSERTION | **Permanently quarantined** | No engagement |

---

*Read-only recon complete. No remote repo modified. No PR or issue opened. All `gh api` calls were GETs. All contributions staged locally for PI sign-off.*
