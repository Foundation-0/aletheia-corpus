# NC-SOS Bell ship and HF receipt

Date: 2026-12-30 (UTC). Suite: 24 exact-rational noncommutative SOS certificates for Bell /
contextuality / NPA / DI-randomness. Both parts executed autonomously under the pre-approval
stated in the task.

## Part 1: GitHub PR to Foundation-0/physics0

- PR URL: https://github.com/Foundation-0/physics0/pull/45
- Branch: `feat/nc-sos-bell-npa-exact-certificates` (from `origin/main`)
- HEAD SHA: `2c140ec8a43a640687ce0d27fd1865b3556b00d5`
- Study directory: `studies/nc-sos-bell-npa-exact-certificates/` (matches the convention of the
  repo's open certificate-suite PRs; `main` itself has no `studies/` yet)
- File count: 43 files (24 certificates + 19 release files), total 1,511,115 bytes (~1.6 MB)
- Commit: single-line message, author ahrazzle, no co-author trailers

Audit fixes applied before commit:

- `candidate_hardening.patch` applied cleanly to `verify_nc_sos_bell.py` and
  `independent_recheck.py` (level reconstruction, statement/reference binding, canonical JSON,
  manifest SHA-256 pinning, filesystem type checks, fail-closed I/O).
- Release Blocker 3 fixed: `B04-B07` novelty downgraded `N1_provisional` -> `N0` with notes
  citing Ioannou and Rosset (arXiv:2112.10803, sections VII-VIII, exact optimal algebraic SOS
  proofs at 1+AB embedding into level 2). Canonical JSON formatting preserved (single trailing
  LF, sorted keys, compact separators).
- Novelty checks tightened to `N0`-only in BOTH verifiers; `NOVELTY_TAGS = ("N0",)`.
- `MANIFEST.json` rebuilt via `make_manifest.py` (24 entries, all fully verify). New manifest
  SHA-256: `dae38180539edfaabf85931e28dc902ffdaedc5df4dfdb1c4f90ed13d0aaa30e`; the pinned
  manifest hash updated in both verifiers (old snapshot pin `33277025...` replaced).
- `OPUS50_NC_SOS_BELL_NPA_REPORT.md` renamed to `NC_SOS_BELL_NPA_REPORT.md` and rewritten:
  24/24 N0, honest numerical-interpretation notes (B07 vs B06 slack exactly
  37529/100000000000000, generation_log.txt covers 19 of 24 IDs omitting A01 and B04-B07,
  exactness of the 8 sharp values A02=20/7, A03=52/17, A04=4, A06=1/4, A07=6, C01=12/17,
  C02=3/5, C03=15/29, and the outer-bound-U vs attained-witness-L distinction on the 16 open
  intervals), updated R4 stdout hashes. `PRIOR_ART_NC_SOS_BELL.md` replaced with the post-audit
  ledger (24/24 N0). New concise `README.md` added. `seal_sha256sums.sh` scrubbed of `BRIEF_*`
  references. All em/en dashes, host paths, internal IDs and vendor names scrubbed.

Novelty confirmation: all 24 certificate JSONs carry `"novelty":"N0"` (grep: 24 match, 0
non-match; verification_report.json novelty set = {N0} over 24 entries). 24/24 N0.

Full verification suite on the patched release tree (staged clone):

- `bash run_r4.sh`: `R4_pass: true`. 9/9 runs exit 0, 0 stderr bytes, byte-identical stdout
  per script across `-I -B`, `-I -O -B`, `-I -B -W error`.
  - `verify_nc_sos_bell.py`: 24/24 VERIFIED, manifest OK, stdout SHA-256
    `c083e11e3c8b4ab344dc600eae168e5cf0052b618c9b5ac1cefbb03f5cff8a4b`
  - `independent_recheck.py`: 24/24 rechecked, stdout SHA-256
    `3de43aa32dece41394711ceab61d326de726200d274083a57731b4ff1e0241d3`
  - `mutate_nc_sos_bell.py`: 1140/1140 killed, 202 classes, 0 survivors, 0 crashes,
    0 wrong-reason kills, 12/12 kernel known-answer controls, stdout SHA-256
    `31ef0584927fd6c31919805f333f6d4d260a309c7daf7bed8c5796ab0e4bf3b6`
- Run twice; stdout hashes reproduce byte-identically.
- Adversarial probes: adapted scratch copy of `blinded_adversarial_probes.py` (input path
  repointed at the patched tree, single already-patched run, outside the repo): 78 attack
  cases, primary driver 0 accepted, secondary driver 0 accepted, 0 uncaught exceptions,
  0 resource warnings, `patched_pass: true`; the unmodified tree is accepted by both drivers.
  78/78 (100%) rejected cleanly by both patched drivers. Scratch copy deleted afterwards.
- `bash seal_sha256sums.sh`: SHA256SUMS over 42 files; `sha256sum -c SHA256SUMS` exit 0.
- apros gate `--dupes --strict` on `README.md`, `NC_SOS_BELL_NPA_REPORT.md`,
  `PRIOR_ART_NC_SOS_BELL.md`: 0 failures, 0 warnings each.
- Zero-leak regex scan across all 43 files: 0 hits (no em/en dashes, host paths, @-mentions,
  internal IDs, vendor names, BRIEF_*, *.log, __pycache__, .pyc, weight files).

Fresh-clone verification (cloned at the branch into
`$HOME/.cache/pr_stage/physics0_nc_sos_bell_fresh/`):

- HEAD SHA matches `2c140ec8a43a640687ce0d27fd1865b3556b00d5`.
- `sha256sum -c SHA256SUMS`: 42/42 OK, 0 errors.
- `bash run_r4.sh`: `R4_pass: true`, 9/9 exit 0, 0 stderr, byte-identical stdout with the same
  three SHA-256 values as above; 24/24 verified, 24/24 rechecked, 1140/1140 killed.
- Regenerated report JSONs byte-identical to committed bytes (only `R4.json` timing fields
  differ, as designed).
- apros 0/0 on all three markdowns; zero-leak scan 0 hits.
- Live PR body re-fetched via `gh pr view`: apros 0/0, leak scan 0, matches the staged file;
  ends with the required footer line.

Cleanup: `$HOME/.cache/pr_stage/physics0_nc_sos_bell/` and
`$HOME/.cache/pr_stage/physics0_nc_sos_bell_fresh/` both deleted after fresh-clone
verification. Confirmed absent.

## Part 2: Public Hugging Face dataset

- URL: https://huggingface.co/datasets/ahrazzle/nc-sos-bell-npa-certificates
- Commit SHA: `7beadf6923d6dbd6be341d1f64b2a38ab3da8e33`
- `private: False` (confirmed via `hf datasets info`)
- License: `apache-2.0` in YAML frontmatter; `LICENSE` inherited byte-identical (diff-clean)
  from the Foundation-0/physics0 root Apache License 2.0 file.
- Uploaded file count: 46 files (Hub auto-adds `.gitattributes`, 47 live siblings). Layout:
  root `README.md` (dataset card), `LICENSE`, root `SHA256SUMS`, and
  `nc-sos-bell-npa-exact-certificates/` holding the byte-identical verified release tree.
- Staging root `$HOME/hf-releases/nc-sos-bell-npa-certificates/` kept intact per SOP-13:
  46 files, 1,531,929 bytes.
- Root `SHA256SUMS`: 44 entries, verifies on the staged copy and on a live re-download.
  Inner `SHA256SUMS`: 42 entries, verifies on the staged copy and on the live re-download.
- 3x R4 run on the staged copy: `R4_pass: true` (24/24 verified, 24/24 rechecked, 1140/1140
  killed); the committed `R4.json` was restored afterwards so the inner seal verifies.
- apros `--dupes --strict`: 0/0 on the root dataset card and all three inner markdowns, staged
  and live. Live raw `README.md` re-fetched byte-identical to staged; the `--text` card variant
  also gates 0/0.
- Zero-leak scan: 0 hits on the staged tree and on the live re-download.
- Published via `publish_hf_artifact.sh --type dataset`: all gates PASS (GATE_LICENSE
  apache-2.0, GATE_NO_PYCACHE, GATE_LEAK_SCAN, GATE_INTERNAL_IDS 46 files, GATE_SHA256SUMS,
  HF_AUTH ahrazzle), LIVE_CHECK private=False sha=7beadf69....

## Part 3: Breakthrough tracker comment

- URL: https://github.com/Foundation-0/physics0/issues/43#issuecomment-8232283698
- Links the live PR URL + commit SHA and the live HF dataset URL + commit SHA; ends with
  `Posted via an automated research workflow on behalf of ahrazzle.`
- apros `--dupes --strict`: 0/0 staged and 0/0 on the live re-fetched comment; leak scan 0
  staged and live; live body matches the staged file.

## Gate and leak summary

| Artifact | apros staged | apros live | leaks staged | leaks live |
|---|---|---|---|---|
| PR body (physics0#45) | 0/0 | 0/0 | 0 | 0 |
| Study README.md | 0/0 | 0/0 (fresh clone) | 0 | 0 |
| NC_SOS_BELL_NPA_REPORT.md | 0/0 | 0/0 (fresh clone) | 0 | 0 |
| PRIOR_ART_NC_SOS_BELL.md | 0/0 | 0/0 (fresh clone) | 0 | 0 |
| HF dataset card README.md | 0/0 | 0/0 | 0 | 0 |
| Issue #43 comment | 0/0 | 0/0 | 0 | 0 |
| Full release tree (43 files) | n/a | n/a | 0 | 0 (fresh clone + live HF download) |

## Cleanup confirmation

- `$HOME/.cache/pr_stage/physics0_nc_sos_bell/`: deleted.
- `$HOME/.cache/pr_stage/physics0_nc_sos_bell_fresh/`: deleted.
- Adversarial-probe scratch copy (`$HOME/.cache/nc_sos_probe_scratch/`): deleted after the
  78/78 run.
- HF live re-download check dir (`$HOME/.cache/hf_live_check/`): deleted.
- `$HOME/hf-releases/nc-sos-bell-npa-certificates/`: kept intact per SOP-13.
