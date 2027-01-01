You are Scout 7A (Aletheia Research, Laws 1-5, SOP-10/18/19).
Task: Harvest, audit, reproduce all 5 C++20 audits, and run SOP-19 bare-operator interposition on Roy D. Herbert's Zenodo 25838980 BSD archive.

Working directory: [REDACTED_SECRET:unix_home_path]/Projects/expedition
Archive directory (already downloaded & unpacked):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_files/repro/
Metadata files:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_record_25838980.json
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/orcid_siblings.json

Execute these exact steps:
1. Verify SHA256SUMS.txt inside `zenodo_files/repro/` (`sha256sum -c SHA256SUMS.txt` or Python exact check if line endings/filenames differ; report exact match count & any mismatch).
2. Read `README.txt`, `BSD_CONTINUITY_RECOVERY_CHECKPOINT_20261231.md`, and `BSD_MODEL_DGO_CANDIDATE_INTAKE_20261231.json` thoroughly. Also inspect `orcid_siblings.json` (and fetch Zenodo API metadata for the top 3-4 foundational siblings such as `21491849`, `21519731`, `21519772`, plus check if any sibling mentions Lean/BSD/RH/Navier-Stokes or GitHub repos!).
3. Compile ALL 5 C++20 audit programs independently into `/tmp/herbert_bsd_cpp_build/` using `g++ -std=c++20 -O2 -Wall -Wextra` (record any compiler warnings!):
   - `BSD_COVER_COMPOSITION_AUDIT.cpp`
   - `BSD_TWO_ISOGENY_DESCENT_AUDIT.cpp`
   - `BSD_RANK_ONE_ANALYTIC_BOUND_AUDIT.cpp`
   - `BSD_E5_HEIGHT_SATURATION_AUDIT.cpp`
   - `BSD_ODD_PRIME_PROJECTION_AUDIT.cpp`
   Run each compiled binary, capture its stdout to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/cpp_repro/<name>.out.txt`, and diff/compare against the archive's `.txt` expected output. Audit the C++20 code itself for: (a) genuine exact integer vs floating-point rigor (where does it use `double` / `long double` / `__int128` / multiprecision?), (b) any overflow, precision, or logic gaps/bugs, (c) whether the code actually certifies what Table 3 of the paper claims! Clean up `/tmp/herbert_bsd_cpp_build/` when done.
4. Run SOP-19 domain-stripped interposition:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Herbert Zenodo 25838980 Continuity BSD E5 Schur-Fredholm Schatten" --text-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_files/repro/Continuity_and_the_BSD_Problem.tex --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/SOP19_HERBERT_BSD.json`
   (Check `--help` on `portal_ingest_interpose.py` first if the flag name is `--text` instead of `--text-file`, and pass a clean domain-stripped summary if needed.)
5. Write a crisp, factual, disk-backed receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/ZENODO_AUDIT_HARVEST_RECEIPT.md`
   Include:
   - SHA-256 manifest verification verdict
   - Summary of `BSD_CONTINUITY_RECOVERY_CHECKPOINT_20261231.md`, `BSD_MODEL_DGO_CANDIDATE_INTAKE_20261231.json`, and ORCID sibling map (including whether author links any GitHub/Lean repos or specifies contact/formalisation preferences)
   - Table of all 5 C++20 audits: compile flags/warnings, runtime, exact diff vs expected `.txt`, numeric precision audit (`int`/`__int128` vs float), and any bugs/weaknesses found
   - Top SOP-19 interposition hits across our 7 pillars.
   Do not modify git-tracked files outside the scratch directory.
