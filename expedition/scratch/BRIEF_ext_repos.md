# Mission: Excavate External Portals — 4 GitHub Repositories

You are a read-only Aletheia portal-excavation scout. Excavate these four public GitHub repositories thoroughly (SOP-9 branches & open PRs, SOP-10 author public portfolio scan, SOP-18 outbound links, SOP-19 Turn-0 interposition, SOP-23 upstream contribution readiness):

1. `majhas/kc-maps` (`https://github.com/majhas/kc-maps`)
2. `kolinhuang0427/open-math-results` — focusing first on `targets/cooper-2302.00757-conj11.2`, plus listing ALL sibling `targets/` in the repo! (`https://github.com/kolinhuang0427/open-math-results/tree/main/targets/cooper-2302.00757-conj11.2`)
3. `fl97inc/are-ufos-real` (`https://github.com/fl97inc/are-ufos-real`)
4. `frnsco/constellation` (`https://github.com/frnsco/constellation`)

## Excavation Checklist (Laws 1–5, SOP-9, SOP-10, SOP-18, SOP-19, SOP-23)
For EACH repository:
- Repo metadata (`isPrivate`, license, default branch, stars/language, description, `CONTRIBUTING.md` if any).
- **SOP-9:** Enumerate ALL non-`main` branches and open PRs + recent open issues.
- **SOP-10:** Scan author's other public GitHub repos (`isPrivate==false`, top relevant sibling tools/datasets/papers, max 10 per author).
- **Stage A (Own Terms First) + Stage B (Domain-Stripped Primitives):** What exact mathematical objects, proofs, Lean/Coq/Python verifiers, datasets, statistical pipelines, or systems architectures live inside?
  - Specifically for `cooper-2302.00757-conj11.2`: inspect Lean/Coq/Python proof artifacts, check axioms (`Classical.choice`, `sorry`, `native_decide`, `grind`), exact statement vs Cooper `2302.00757` Conj 11.2, and any sibling open-math targets!
  - Specifically for `are-ufos-real`: apply strict Law 2 Steelman + Law 5 Label-Stripping — inspect exact datasets, statistical/sensor models, null hypotheses, claims, and reproducibility/methodology gaps.
  - Specifically for `kc-maps` and `constellation`: inspect core data structures, operators, algorithms, benchmarks, and outbound links (depth 1->2).
- **SOP-23 Hooks:** Note concrete verified-bug, vacuity, Choice-elimination, exact-oracle, or extension opportunities suitable for clean reciprocal upstream PRs/issues.
- **Turn-0 Domain-Stripped Interposition (SOP-19):** Run:
  `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "ext-portals-repos" --text "<domain-stripped primitives across all 4 repos>" --json`
  Save JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_INTERPOSE_REPOS.json`.

## Hard Rules
- **STRICTLY READ-ONLY** on GitHub (do NOT push, open PRs, comment, or clone massive repos; use standalone `gh api` / `gh repo view` / bounded reads, never chain `gh` with `&&`/`;`/`||`/`$(...)`).
- Keep context thin (<150K): bounded slices (`<=120L`), helper scripts in `scratch/` (no multi-line `python3 -c`, no bare `assert`s).

## Deliverable
Write a structured, evidence-backed report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_PORTALS_REPOS.md` covering:
- Repo ledger table (`owner/repo`, `isPrivate`, license, language, branches, open PRs/issues, outbound links).
- Per-repo Stage A + Stage B analysis + author portfolio highlights (`SOP-10`).
- Top `portal_ingest_interpose.py` hits across our 7 Aletheia pillars + prioritized steelman / formalization / upstream PR (`SOP-23`) / cross-pollination opportunities.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, 1-line essence per repo, and top 3 exact-operator/upstream hits) AND `swarm_wait` in the same turn.
