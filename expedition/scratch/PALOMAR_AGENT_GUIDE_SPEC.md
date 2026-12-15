# Palomar Registry — Exact Agent & Submission Specification (`T^0`)

**Extracted verbatim (`2026-12-15` UTC) from:**
- `https://palomar-registry.org/` (`/llms.txt`, `/how-to-submit`, `/about`, `/statement`, `/privacy`)
- `https://submit.palomar-registry.org/` (`/` and `/llms.txt`)
- `PalomarRegistry/PalomarPolicy` (`CONTRIBUTING.md`, `rubric.json`, `prompts/02..04`)
- `PalomarRegistry/PalomarSubmission@e54accd4d2753bddebc7a485cad6f6ca73ec6df5` (`.github/workflows/submission.yml`, `toolchains.json`, `verso-toolchains.json`, `checker-revisions.json`, `allowed-challenge-repositories.json`, `formalization-profile.json`, `scripts/{verify_submission.py,submission_contract.py,source_requirements.py}`, `docs/comparator-declaration-closure.md`, `taxonomies/{arxiv-categories.json,msc2020-codes.json}`)
- `PalomarRegistry/PalomarTemplate@main`
- Live passing reference layout: `lflowers01/oeis-a355350@main` (structure reference only; zero copied code)

---

## 1. Repository Structure & Source Requirements (Hard Intake Gates)

1. **Public GitHub repository required**, pinned to an exact 40-character lowercase commit SHA (max checkout size `500 MiB`).
2. **Standalone repo vs monorepo (CRITICAL):** Palomar inspects **every** regular `.lean` file in the entire repository (excluding only `.git` and `.lake`; `.lean` symlinks are rejected). Every single `.lean` file must:
   - Begin with the Lean `module` keyword (only plain comments `--` / `/- ... -/` may precede `module`; module docstrings `/-! ... -/` must appear *after* `module`). `lakefile.lean` is exempt from `module` only.
   - Contain `<= 10,000` physical lines.
   - Because `Foundation-0/math0` is a monorepo with legacy non-`module` `.lean` files, **each Palomar submission MUST live in a clean standalone public repository** under `Foundation-0/` (or use a thin wrapper repo with `repository.substantive_formalization`, though a self-contained substantive repository is cleaner and avoids two-repo source validation).
3. **Zero committed build artifacts / submodules / LFS:** No `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.trace`, `.o`, `.obj`, `.a`, `.bc`, `.so`, `.dll`, `.dylib`, Git submodules, or Git LFS pointers.
4. **Required files at project/repository root:**
   - `lean-toolchain` — regular file; minimum `leanprover/lean4:v4.35.0-rc2` (`toolchains.json` v2). Verso guaranteed rendering window (`verso-toolchains.json`): `["v4.35.0", "v4.36.0", "v4.37.0-rc1", "v4.37.0-rc2"]`. **Recommended default: `leanprover/lean4:v4.36.0`** (installed locally, in Verso window, supported by `con-ron` / `con-leche` / `nanoda`).
   - `lakefile.toml` (preferred over `lakefile.lean`) + committed `lake-manifest.json` (`lakefile.lean` strictly requires committed `lake-manifest.json`; always commit `lake-manifest.json` for `lakefile.toml` too).
   - `Challenge.lean` — standalone statement module (`sorry` permitted on target theorems ONLY).
   - `Solution.lean` — complete `sorry`-free proof module proving the exact target theorem statements.
   - `comparator.json` — Comparator verification configuration inside the project directory.
   - `formalization.yaml` — `v0.4` metadata file (`project`, `classification`, `sources`, `automation`, `review`, etc.).
   - `LICENSE` — single conventional licence file at repository root whose full verbatim text matches `project.license` SPDX identifier (checked via `licensee`, e.g., `Apache-2.0`).

---

## 2. `Challenge.lean`, `Solution.lean`, and `comparator.json` Contract

1. **`Challenge.lean` import closure (Hard Gate):**
   - Its transitive import closure may contain **ONLY** Lean core (`Init`) and/or approved challenge roots (`allowed-challenge-repositories.json`):
     - `leanprover-community/mathlib4` (`trust_level: high`)
     - `TauCetiProject/TauCeti` (`trust_level: qualified`, pinned rev `221bb56a017bb794421eac4fa543d7a5e85add75`)
     - `leanprover/cslib` (`trust_level: qualified`)
   - **Zero other project-specific modules may be imported by `Challenge.lean`.** Pure-`Init` `Challenge.lean` achieves `trust_level: high` with zero external dependencies and instant CI builds.
2. **`Challenge.lean` size caps:**
   - Hard cap: `1,000` lines and `100 KiB` (`MAX_CHALLENGE_LINES = 1000`, `MAX_CHALLENGE_BYTES = 100 * 1024`).
   - Auditability soft cap (avoid mechanical warnings): **`<= 300` lines and `<= 32 KiB`**.
3. **Comparator declaration closure (`docs/comparator-declaration-closure.md`):**
   - `lake comparator` compares each configured theorem in `Challenge` and `Solution` and transitively walks all referenced constants, requiring every ordinary declaration reached by the theorem statements to be **structurally identical** in both environments (named `theorem_names` are proof holes; named `definition_names` are definition holes).
   - **Pattern for clean separation without `Solution` importing `Challenge`:** place identical `sorry`-free definitions in an internal `Defs.lean` module imported by `Solution.lean` (copied token-for-token into `Challenge.lean`, keeping `Challenge.lean`'s transitive imports strictly in `Init`/Mathlib) and keep all types/definitions in `Challenge.lean` proof-free (avoid proof-carrying structs like normalized `RatQ`/`QMod` in public theorem signatures — bridge internal proof-carrying representations to pure `Init` `Rat` / `(Nat × Nat × Nat) → Rat` inside an internal `Bridge.lean`!).
4. **`comparator.json` schema:**
   - Required keys:
     - `challenge_module`: e.g. `"Challenge"`
     - `solution_module`: e.g. `"Solution"`
     - `theorem_names`: nonempty list of fully qualified theorem names
     - `permitted_axioms`: subset of `["propext", "Quot.sound", "Classical.choice"]` (use exact minimal subset, e.g. `["propext"]` for Pure-`Init` constructive proofs, or `["propext", "Quot.sound"]` if `Rat` quotient/extensionality invokes `Quot.sound`)
   - Optional keys: `definition_names`, `enable_nanoda` (note: Palomar always runs Lean default kernel + mandatory independent kernel `con-ron` [fallback `con-leche`] + advisory `nanoda_bin`).

---

## 3. `formalization.yaml` (v0.4) Contract & Editorial Rules

Required top-level fields validated by `scripts/submission_contract.py`:
- `version: "v0.4"`
- `project`:
  - `name` (`<= 300` chars)
  - `description` (`<= 10,000` chars, concise public abstract in `apros` prose)
  - `authors` (**HUMAN ONLY** — `["Ahraz Arifuddin"]`; Leiden Declaration strictly forbids AI systems here)
  - `responsible_maintainers` (**HUMAN ONLY** — `["Ahraz Arifuddin"]`)
  - `license` (SPDX ID matching root `LICENSE`, e.g., `"Apache-2.0"`)
- `repository`: **omit** for an ordinary substantive repository (only thin wrappers set `repository.substantive_formalization.{id,revision}`).
- `classification`:
  - `arxiv`: 1–8 official codes from `taxonomies/arxiv-categories.json` (e.g., `["math.NT", "math.CO"]`)
  - `msc2020`: 0–8 official 5-char codes from `taxonomies/msc2020-codes.json` (e.g., `["11F11", "11P81", "05A15", "05A17", "13F25", "68V20"]`)
- `sources` (nonempty list; every entry requires `title` and `relationship` in `{formalizes, adapts, independently-proves, background, other}`):
  - **Original result rule:** If any source has `type: original-proof`, it MUST have `relationship: other`, and **every other source** MUST have `relationship: background` or `other` (NO `formalizes`/`adapts`/`independently-proves` alongside `original-proof`!).
  - **Source-based result rule:** Otherwise omit `type: original-proof`, and at least one source MUST have `formalizes`, `adapts`, or `independently-proves`.
- `related_formalizations`: optional list of `{id, relationship (builds-on|adapts|independent|supersedes|other), note}`.
- `status`: `{scope, sorry_count (int), sorry_in_definitions (int), axioms, main_results (optional)}`.
- `automation`: `methods` MUST be a nonempty list of mappings with required `method` string (`<= 500` chars, e.g. `agent`, `manual`, `copilot`, `autonomous`, `other`); optional `models`, `framework`, `tool_setup`, `cost`, `prompting_notes`, `notes`.
- `fidelity`: `{divergences}` — explicitly disclose every abstraction boundary or scope gap (never hide formalization assumptions).
- `review`: `{status (required nonempty string, e.g. "self-assessed" or "agent-reviewed"), reviewers, notes}` — pre-submission review only; never claim Palomar review.
- `alignment`: `{namespace, statements: [{source, lean, module, status, note}]}`.

---

## 4. Official Reusable Mechanical Preflight GitHub Actions Workflow

Add `.github/workflows/palomar-preflight.yml` pinned to the exact verified `PalomarRegistry/PalomarSubmission` commit SHA (`e54accd4d2753bddebc7a485cad6f6ca73ec6df5` as of `2026-12-15`):

```yaml
name: Palomar preflight

on:
  push:
    branches: [main]
  pull_request:
  workflow_dispatch:

permissions:
  contents: read

jobs:
  palomar-preflight:
    uses: PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@e54accd4d2753bddebc7a485cad6f6ca73ec6df5
    with:
      repository: ${{ github.repository }}
      commit: ${{ github.sha }}
      pipeline_commit: e54accd4d2753bddebc7a485cad6f6ca73ec6df5
      request_id: preflight001
      mode: full
      execution_profile: palomar-standard-v1
      options: '{"comparator_config_path":"comparator.json","authorization_relationship":"I am a responsible author or maintainer"}'
```

- `request_id`: MUST be exactly 12 lowercase alphanumeric characters (`preflight001`).
- `authorization_relationship`: exact canonical strings in `submission_contract.py`:
  - `"I am a responsible author or maintainer"` (canonical code `"maintainer"`)
  - `"I have approval from a responsible author or maintainer"` (canonical code `"approved"`)

---

## 5. Submission Channels & Agent Protocol (`submit.palomar-registry.org/llms.txt`)

### A. Browser Form (`https://submit.palomar-registry.org/`) — Used When Human Submits Directly
- **Agents MUST NEVER drive the browser OAuth sign-in flow.**
- Exact fields on the web form:
  1. **Repository**: `owner/repo`
  2. **Commit**: full 40-character lowercase Git commit SHA
  3. **Comparator configuration**: `comparator.json` (repository-relative `.json` inside project dir)
  4. **Project directory**: blank (repository root) or relative subdirectory
  5. **Formalization metadata**: `formalization.yaml` (default)
  6. **Existing Palomar ID**: blank for a new submission (or existing `PAL-...` for an update/correction)
  7. **Your relationship**: `"I am a responsible author or maintainer of it"` (or approval option)
  8. **How that approval was given**: blank when submitting as author/maintainer
  9. **Notes**: optional private message for Palomar editors (not public)
> **Notes rule:** the submission form `Notes` field MUST be strictly 1 concise paragraph (4-6 sentences, what is proved and its exact scope; no CI dumps or implementation essays).
> Save every ready-to-paste package under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/` and record it in that folder's `INDEX.md`.

### B. Agent API Protocol (ONLY after explicit human confirmation of repo, commit, and relationship)
1. **Confirm explicitly with human** before calling any write endpoint (`repository`, `commit`, `authorization_relationship`, and consent to publish under the public licence).
2. **`POST https://submit.palomar-registry.org/api/submit`** with JSON `{repository, commit, comparator_config_path, project_dir?, formalization_metadata_path?, palomar_id?, authorization_relationship, approval_evidence?, notes?}` -> receives `{submission_id, challenge, tag_name, gist_content, status_url}`.
3. **Prove GitHub repository & account ownership:**
   - Push lightweight Git tag `palomar-verify-<CHALLENGE>` on the submitted repo pointing to `<commit>`.
   - Create a secret GitHub Gist containing the exact returned `gist_content`.
4. **`POST https://submit.palomar-registry.org/api/verify`** with `{submission_id, gist_url}` -> triggers Palomar mechanical & editorial pipeline.
5. **Clean up immediately after verification:** delete the temporary tag `palomar-verify-<CHALLENGE>` and temporary secret Gist.
6. **Final registration (`POST /register`):** After mechanical + editorial checks pass, registration into the public registry requires explicit human consent (never auto-register without user sign-off).

---

## 6. Local Pre-Push Verification Checklist

Before pushing or giving Raz the form values:
1. Run Palomar's `scripts/source_requirements.py` check (`module` first on every `.lean`, `<= 10,000` lines, no symlinks/artifacts, `Challenge.lean <= 300` lines & `<= 32 KiB`).
2. Run Palomar's `scripts/submission_contract.py` (`load_formalization_metadata`) against `formalization.yaml`.
3. `flock /tmp/lean_build.lock lake build` (note: Lean `v4.36.0` `lake build` does NOT accept `-j 1`; on low-RAM hosts, build modules sequentially in topological order via `LAKE_SERIAL=1 ./scripts/check.sh`) -> `RC=0`, `0` warnings in proof modules, `0` errors.
4. `flock /tmp/lean_build.lock lake env leanchecker --fresh Solution` -> `RC=0`.
5. `flock /tmp/lean_build.lock lake comparator --config comparator.json` -> `RC=0` (and test `--paranoid` where sandbox allows).
6. `aletheia audit-check <repo_dir> --safety-scan --include-host-hygiene` and `--lean-audit --allow-project-import <Lib>` on proof modules -> `PASS`, `0` leaks, `0` host paths, `0` internal IDs, `0` bare `assert`s, `0` unseeded `random`.
7. Push to GitHub and wait for BOTH `.github/workflows/palomar-preflight.yml` (`mode: full`, `execution_profile: palomar-standard-v1`) and `.github/workflows/ci.yml` to complete **100% GREEN** with `status: pass`, `0` warnings, `0` errors.

---

## 6b. Pre-Submission Mathematical Sharpness, Prose-Fidelity & Hygiene Audit (`SOP-26` Systemic Gate)

Mechanical Palomar preflight (`comparator` + `con-ron` + `nanoda_bin`) guarantees kernel soundness, **not** mathematical tightness or prose fidelity. Every submission MUST pass this 7-point audit BEFORE opening the Palomar form:

1. **Zero Vacuous Theorem Binders:** Inspect every exported theorem in `Challenge.lean` for unused parameters (e.g., an unused `(r : Rat)` binder). Either remove the vacuous binder or state the invariance/quantification explicitly in a dedicated sharpness theorem.
2. **Every Headline Word Has a Formal Proof Inside `Challenge.lean`:**
   - *"Sharp onset at $k=k_0$"* requires proving **both** the onset at $k_0$ AND the strict bound for all $k < k_0$.
   - *"Unique / canonical decomposition"* requires proving direct-sum uniqueness (not just existence of one decomposition).
   - *"Characterisation"* requires `↔`, not one-way `→`.
   - *"General threshold law applied to seed $\Phi$"* requires formally proving $\Phi$ satisfies the exact gap hypothesis (including the non-vanishing witness $E_g \neq 0$).
   - *"For all $k$"* in prose requires a universal all-$k$ theorem, not only fixed small-$k$ tables.
3. **Unify All Claims Inside `Challenge.lean` (No Unaudited `Supplement.lean`):** Keep 100% of claimed theorems inside `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml` (within the `<= 300` lines / `<= 32 KiB` soft cap) so external checkers audit every single theorem without splitting claims into unverified side modules.
4. **Prose-vs-Type Precision:** Distinguish completions (`ℚ[[E₂, E₄, E₆]]`) from polynomial subrings (`ℚ[E₂, E₄, E₆]`), injective homomorphisms from isomorphisms, and formal algebraic identities from unformalised analytic bridges. Where a classical bridge (e.g., $q$-series / Jacobi cube) is intentionally unformalised, write out the exact derivation steps and boundary cleanly in `README.md` and `formalization.yaml`.
5. **Clean Submission Tree & Build Surface:**
   - Include the main library target in `lakefile.toml` `defaultTargets` and re-export all library submodules from the root library file.
   - Standardise licence/copyright headers across all `.lean` files; strip scratch labels, working notes, and repo-rename leftovers.
   - **Never** leave stray `AUDIT.md` reports or meta-probing `import Lean` / `partial def` scripts inside a Palomar submission repo (they pollute the submission tree and fail `--lean-audit`).
6. **Self-Contained Reproducibility (`scripts/check.sh` + `.github/workflows/ci.yml` + `verification/`):** Ship a single executable `scripts/check.sh` (verifying build, source hygiene, `Defs.lean` identity, `Challenge`/`Solution`/`comparator.json`/`formalization.yaml` parity, kernel-level elaborated statement + dependency equality and full constructive-core axiom audit via inline `lake env lean --stdin` — never regex-stopping at the first `:=`, which truncates `let ... := ...` statements, never hardcoding declaration counts, and never shipping a 4-declaration spot check when `README.md` claims full-module constructivity — plus `leanchecker --fresh` and an independent R4-clean stdlib exact-arithmetic check under `verification/` with explicit `random.Random(seed)` and zero bare `assert`s) plus `.github/workflows/ci.yml`.
7. **Preserve Upstream Licences on Third-Party Data Tables:** Keep the repository root `LICENSE` clean as a single verbatim SPDX file (so `licensee` detects `project.license` unambiguously), and explicitly preserve upstream licence notices (e.g., `# Reproduced from the OEIS entry under the OEIS End-User License Agreement (https://oeis.org/LICENSE).`) on vendored external data tables and in `verification/README.md` / `README.md` so the root code licence never misrepresents third-party data.
