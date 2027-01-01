# Law-1 enumeration — GitHub user `contanpe`

Fetched 2027-01-01 via `gh api users/contanpe` and per-repo branches / pulls / issues / releases / tags / recursive trees.

Account: login `contanpe`, name null, bio null, created 2018-11-20, followers 3, `public_repos = 5`.
Every repo returned by the public API has `private: false`, `fork` as noted. No other public repo was returned. The API does not list private repositories; the public count matches `public_repos`.

Non-`main` branches: none. Each of the five repos has exactly one branch, `main`, `protected: false`.
Open pull requests: none on any repo.
Releases: none. Tags: none.
Open issues: one, on `SolfeggioMindReader` only.

| repo | private | fork | default | pushed_at (UTC) | stars | open PRs | open issues | releases | branch |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| papers | false | false | main `dbfb2c35a8` | 2026-12-30T04:56:21Z | 2 | 0 | 0 | 0 | main only |
| poincare-ecog | false | false | main `925b07cb72` | 2026-12-31T23:06:55Z | 0 | 0 | 0 | 0 | main only |
| PSCI | false | false | main `9968121560` | 2027-01-01T00:43:28Z | 3 | 0 | 0 | 0 | main only |
| RAG-Architecture-ITE | false | true | main `ed8161dd80` | 2024-12-05T19:44:12Z | 0 | 0 | 0 | 0 | main only |
| SolfeggioMindReader | false | false | main `6e21f900d0` | 2025-01-22T01:09:40Z | 10 | 0 | 1 (#1 `[docs] How do you build and run this thing?`) | 0 | main only |

## `papers` blobs (all on `main`)

README.md (2744). PDFs only otherwise: `GG_Part_II_Topology_Quaternions.pdf`, `GG_Part_II_Updated_v2.pdf`, `GG_Part_I_Updated-3.pdf`, `GG_Part_I_Updated-4.pdf`, `Geometric Genesis - Exploratory theory of matter, fields and creation.pdf`, `Geometric_Genesis edit 3 4 2026.pdf`, `Geometric_Genesis edit 6 3 2026 mass and elements.pdf`, `geometric_genesis_part_I.pdf`, `part 1 the core.pdf`, plus `config.yml`.

README nested links (verbatim targets):

- DOI printed twice, one digit apart: `https://doi.org/10.5281/zenodo.2576691` and `https://doi.org/10.5281/zenodo.25766912`
- `https://github.com/mariobro-3/poincare-ecog` (“full lean compute proofs to 240 digits”)
- `https://nobulart.com/pyramidal-structures-as-functional-resonant-devices/`
- `https://nobulart.com/the-pyramid-the-solution-for-ecdo/`
- `https://x.com/pshs04`
- `https://substack.com/@pshs04`

Author line in that README: Hernandez S, P., & Studer, C. (2026). Title there adds the prefix “Genesis Operator in …”.

## `PSCI` blobs

499 commits. Top-level: `README.md`, `Theory Paper.md` (56159 bytes), `Ramblings to add.md`, `Self Referential Order equation.md` (259 bytes), `The Fourth Law of Consciousness.odt`, `Notes/` (including `Gender.md`, `Demons`, `Dodecahedron`, `PI`, `Time.md`, `Deprecated/`), `data/` (aether geometry notes; `data/readment.txt` is 0 bytes).

## `poincare-ecog` blobs

11 commits. Directories: `figures/`, `lean4_88theorems/` (10 Lean modules, lakefile, axiom audit, receipt JSON, white-page PDF/HTML), `mpfr_v2_0alarms/` (C99/MPFR solver, 405-case JSONL ~2.7 MB, receipt, Phase V Track B probe), `paper/` (tex+pdf+genesis render), `reports/`, `s2_guardrail_audit/`.

## `RAG-Architecture-ITE`

Fork. LangChain multimodal RAG (`app.py`, `utils/`, `requirements.txt`, `milvus_database.db`). Dataset blobs include mp3/mp4/pdf/csv. No issues.

## `SolfeggioMindReader`

`MusicalNotesinSpeechRealTime.py` (10075), `README.md`, `frequency_log.csv` (51483), PyInstaller `FrequencyAnalyzer.spec`, `dist/FrequencyAnalyzer.exe`. README describes a microphone Hz-bar “solfeggio / chakra” display and labels the interpretation section “loose, not scientific, for entertainment or experimental purposes only”.

## Zenodo 25851596 nested pointers (not the papers-README DOI)

- Record: https://zenodo.org/records/25851596 DOI `10.5281/zenodo.25851596`, published 2026-12-31, resource type publication/standard, version field null, 1 file `Method2_Spectral_Ball_Paper.pdf` md5 `cbb7d8d1b8b14ff473800acdc5f51228` size 522231 (matches repo `paper/Method2_Spectral_Ball_Paper.pdf` size 522965 on git, 522.2 kB on the landing page).
- Creators: Hernandez S, P (contact); Studer, Cole (researcher).
- `custom.code:codeRepository` = `https://github.com/mariobro-3/poincare-ecog-handoff-2026`
- GitHub resolves that URL to `mariobro-3/poincare-ecog` (description identical to `contanpe/poincare-ecog`, pushed 2026-12-29).
- Description HTML also says the public review repo is `https://github.com/contanpe/poincare-ecog`, and contains a literal chat-UI wrapper: `<div class="ds-message …"><div class="ds-markdown ds-assistant-message-main-content">`.
- Parent record: https://zenodo.org/records/25760921 DOI `10.5281/zenodo.25760921`, same title, same single PDF. Distinct from both DOIs printed in `papers/README.md`.
- v5 note in the description: “generalized mathematics, and adding explicit derivation from the original unfactorized expression and its logical origin from private work.”
