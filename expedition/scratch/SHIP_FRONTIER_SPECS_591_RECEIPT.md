# Promotion Receipt — `Foundation-0/aletheia-frontier-specs` (`591` Headline / `769/769` Exhaustive Pure-`Init` Lean `4.36.0` Theorems, `[]` Axioms)

- **Date (UTC):** `2026-12-05T19:14Z`
- **Worker & Directive:** `ship-frontier-591` (`#6818`, `$HOME/Projects/expedition/scratch/BRIEF_ship_frontier_specs_591.md`)
- **Live Public Repository:** `https://github.com/Foundation-0/aletheia-frontier-specs` (`isPrivate: false`, `HTTP 200`, `defaultBranchRef: main`)
- **Promoted Commit SHA (`main`):** `7ad83e86763cd91ffe0bcfd8de1d30244d43ca20` (fast-forwarded from `ba65f0db3ba1d138273609b4e536c9bf2467c90b`)
- **Breakthrough Tracker Update (`SOP-15` / `SOP-24` `apros`):** `https://github.com/Foundation-0/aletheia-frontier-specs/issues/1#issuecomment-7443819428`
- **Code Scanning / CI Status:** `code-scanning/default-setup`: `not-configured`; GitHub Actions runs: none (`0` `.github/` workflows); local `audit-check` & deterministic Lean/Python gates `100% PASS`.
- **Hygiene Summary:** `$0.00` CPU-only, `0` internal IDs/host paths inside repo, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `dirty=0`.

---

## 1. Blinded-Certified Inputs & Baseline Preservation (SHA-256)

| File in `Foundation-0/aletheia-frontier-specs` | Theorems (`Total` / `Headline`) | Axioms | Verified SHA-256 | Provenance / Status |
| :--- | :---: | :---: | :--- | :--- |
| `lean/CausalEndocrineGate.lean` | `78 / 78` (`17`) | `[]` | `75181a88b4bcb2707cbc54a7a7e93a32cd569e1255075920fb479dba26958054` | Existing `ba65f0db` baseline — **untouched** |
| `lean/QuorumQuenchingSafety.lean` | `47 / 47` (`8`) | `[]` | `5431c833a16ef35bdd6e7e78b63656c98ce802596d33732bbd1d79ec043d6887` | Existing `ba65f0db` baseline — **untouched** |
| `lean/MultiChannelQSIContraction.lean` | `91 / 91` (`13`) | `[]` | `5c1f60998d03ace143e24c8e98e74ca47e77c78bea8fe903e1adb0e617af0719` | Existing `ba65f0db` baseline — **untouched** |
| `lean/HBRIIntertwiner.lean` | `353 / 353` | `[]` | `f8be7df119ea8e122b7b42e3057905422b392ce4970a1d6a58ee766a77768f88` | Exact SHA match to `AUDIT_HBRI_LEAN4_R2_DEC05.md` (`PASS 0\|0\|10`) |
| `lean/Packed24Ternary.lean` | `96 / 96` | `[]` | `d8d587eb2aa89adb3c6e14f92a28364edbde333464ba7e0a796583b51c846008` | Exact SHA match to `AUDIT_SOKO_PACKED24_R2_DEC05.md` (`PASS 0\|0\|10`) |
| `lean/FlowCutConservation.lean` | `104 / 104` | `[]` | `4aae819cd3de830a179f2caeba840e443ba775f5abd8a4742b5b2bfa6c4b1aa6` | Exact SHA match to `AUDIT_SOKO_PACKED24_R2_DEC05.md` (`PASS 0\|0\|10`) |
| `lean/VerifyAxioms.lean` | `769 / 769` (`591` headline) | `[]` | `4aa32f904888b227dd5cca643673140695891399ae6c854ffcbc0c8f7b645081` | Unified 1-to-1 `#print axioms` across all `6` Pure-`Init` modules |
| `lean/lakefile.toml` | `7` libs | — | `9d5938e1608194dadde9addaed8ec6aa437c43f8c0bd45e01fe1e1845b906226` | `AletheiaFrontierSpecs` (`0` external deps) |
| `lean/lake-manifest.json` | — | — | `ceefa73f6c665afaee0f2995e19019964c8f98180ecb6fbad926baf735963ee9` | `"packages": []` |
| `lean/lean-toolchain` | — | — | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | `leanprover/lean4:v4.36.0` |
| `scripts/verify_lean_axioms_strict.py` | — | — | `6b32a292d0fd367919ebc5dc82139c0933ff844b7762cc6281b01cd872a822f1` | Unified fail-closed `769/769 []` + `leanchecker --fresh` + `4` neg controls |
| `scripts/verify_specs_exact_q.py` | — | — | `0bf44a5cd9cc1a25005ae2ee1a2ce32c206ad9c29bffc25275e745cf95b3255f` | Exact-`Q` verifier (`3x -I` bit-exact `bf37ce4c`) |
| `README.md` | — | — | `0e0c540fc3d93b317d8a867cbf444255e2980a8b30d35acdefe878e40bbc1486` | `apros`-aligned public index & reproduction guide |

*(Note on theorem counts: the `3` untouched baseline files declare `78 + 47 + 91 = 216` total theorems of which `17 + 8 + 13 = 38` were listed in the prior `VerifyAxioms.lean`. Adding `HBRIIntertwiner` `353` and `Packed24Ternary`+`FlowCutConservation` `200` raises the headline/promoted manifest `38 -> 591` and exhaustive `1`-to-`1` AST-verified theorem coverage to **`769 / 769` literal `[]` theorems** with zero exemptions.)*

---

## 2. Deterministic Verification Matrix (All Gates Executed Post-Edit)

| Gate | Command / Scope | Observed Outcome |
|---|---|---|
| **Full Strict Lean Gate + `leanchecker --fresh` + `4` Neg Controls** | `python3 -I -B scripts/verify_lean_axioms_strict.py --negative-controls` | **`PASS`** (`payload_sha256: c96efe3cf2ac13a89d23a1f45e26d86d9be692781262641d0040db725fb848f5`): `lake build RC=0` (`0` warnings), `769/769` literal `'...' does not depend on any axioms` (`0` nonempty axioms), **`7/7` parallel `leanchecker --fresh` `RC=0`** (`CausalEndocrineGate`, `QuorumQuenchingSafety`, `MultiChannelQSIContraction`, `HBRIIntertwiner`, `Packed24Ternary`, `FlowCutConservation`, `VerifyAxioms`), **`4/4` fail-closed negative controls** (`NC_01_CLASSICAL_EM_AXIOM_INJECTION` -> `ERR_NONEMPTY_AXIOMS`, `NC_02_OMITTED_PRINT_AXIOMS` -> `ERR_THEOREM_COVERAGE_MISMATCH`, `NC_03_EVAL_SPOOF_STATEMENT` -> `ERR_FORBIDDEN_VERIFY_STMT`, `NC_04_FORBIDDEN_AXIOM_KEYWORD` -> `ERR_FORBIDDEN_LEAN_TOKEN`). |
| **`3x` Isolated `lake build` & Mode Parity** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `scripts/verify_lean_axioms_strict.py --no-leanchecker` | **`3/3` bit-exact JSON** (`sha256: 69c3b4134726325a41cd69513f09bdf680d7faa75991f48e186bfe388cdaa58a`), `3/3` clean isolated `lake build` (`0` warnings), deterministic `.olean` SHA-256s (`CausalEndocrineGate`: `26c3d4bd...`, `QuorumQuenchingSafety`: `2e4ddb7a...`, `MultiChannelQSIContraction`: `bbba7a97...`, `HBRIIntertwiner`: `e47da2b4...`, `Packed24Ternary`: `982ccc9a...`, `FlowCutConservation`: `38c1a7df...`, `VerifyAxioms`: `1c1b645c...`). |
| **`3x` Exact-`Q` Verifier** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `scripts/verify_specs_exact_q.py` | **`3/3` bit-exact** (`stdout sha256: bf37ce4ce3b753da384aa4c057ad16ff80df9cda0aeafc9ad2cc573f9a2955a2`, `0` stderr). |
| **`aletheia audit-check` (Full Repo + R4 Scripts + Host Hygiene)** | `python3 -B -m aletheia audit-check $HOME/Projects/expedition/repos/aletheia-frontier-specs --scripts scripts/verify_specs_exact_q.py --lean-audit --allow-project-import ... --safety-scan --include-host-hygiene` | **`PASS`** (`files_scanned: 19`, `py_files_scanned: 2`, `json_files_scanned: 1`, `lean_files_checked: 7`, `lean_findings_count: 0`, `lean_notices_count: 0`, `safety_findings_count: 0`, `r4_scripts_passed: 1/1`, `leak_count: 0`, `bare_assert_count: 0`, `crlf_count: 0`, `pycache_count: 0`, `path_findings_count: 0`). |
| **Live GitHub Verification** | `curl` `HTTP 200`, `gh repo view`, `gh api .../git/ref/heads/main`, `gh issue comment 1` | **`HTTP 200`**, `isPrivate: false`, `main` head `7ad83e86763cd91ffe0bcfd8de1d30244d43ca20`, issue `#1` updated cleanly (`comment-7443819428`), `git status --ignored` clean (`dirty=0`, `DOT_LAKE=0`, `ELF=0`, `WEIGHTS=0`, `PYCACHE=0`). |
