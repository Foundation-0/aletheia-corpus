# Ship receipt: QEC higher-distance exact-certificate suite to Foundation-0/math0

- Live PR: https://github.com/Foundation-0/math0/pull/509 (OPEN, not merged; main untouched)
- Branch: `feat/qec-higher-distance-exact-sdp` (off origin/main)
- Commit SHA: `55cb41b855d23af0c30338d5c253f6edb6235f03`
- Target directory: `studies/qec-higher-distance-exact-sdp/`
- Files: 62 committed (61 listed in `SHA256SUMS` plus the manifest itself); total payload 688,159 bytes
- Certificates: 23/23 verify (20 LP Farkas + 3 Terwilliger SDP); novelty 23 N0 / 0 N1 / 0 N2
- Portfolio digest: `84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6`

## Audit-fix checklist

- B1 done: the two "first exact" N1 claims on ((8,9,3))_2 and ((10,5,4))_2 withdrawn; all tags now N0 in certificates, generator, report and prior-art ledger; Angles Munne and Huber (arXiv:2603.19901, sections 4.1-4.2, Table 4.1) cited; binary n=11 d=3 upper bound 42 noted alongside historical LP bound 53.
- B2 done: hardened verifier binds the 61-file release inventory, portfolio digest, control-file digest, filenames, corollary text, N0-only tags and all 3 LP-feasible witnesses.
- B3 done: strict loader rejects duplicate JSON keys, bare NaN/Infinity, Boolean indices, malformed matrix rows; enforces exactly one G1 block per index with complete coverage.
- B4 done: REPORT section 1 states ((7,3,3))_2, ((9,13,3))_2, ((11,7,4))_2 are LP-feasible with exact witnesses but their SDP scans were inconclusive; no primal SDP feasibility claimed.
- N1 done: fresh R4 hashes regenerated into `R4_PARITY.json`, REPORT.md and REPRODUCE.md; stale hashes replaced.
- N2 done: MNH Theorem 22 cited as Eq. 141 (Eq. 150 flagged as appendix template); Huber-Grassl qutrit families cited as Table 2; author lists fixed ((9,12,3)) = Yu-Chen-Lai-Oh, ((10,24,3)) = Yu-Chen-Oh across certificates, generator, report and ledger.
- N3 done: clean `independent_audit_qec_hd.py` shipped inside the study as the zero-shared-code cross-check; `R4_PARITY.json` and `SHA256SUMS` regenerated with LC_ALL=C; 3x R4 verified on all three scripts.

## Verification results (staging and fresh clone at the pushed SHA, identical)

- Mutants: shipped battery 302/302 killed (264 semantic + 23 manifest + 15 kernel); the original 301/301 candidate mutants are contained in this set and fully killed.
- Adversarial probes: 35/35 rejected, 0 accepted, 0 stderr.
- 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`; CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE=1): every run exit 0, 0 stderr bytes, byte-identical stdout per script. stdout SHA-256:
  - `verify_qec_higher_distance.py`: `3af1697cfb5388cbe01362f34823f1377bbd5bcae9fc63c649081d189407e0ab`
  - `mutate_qec_higher_distance.py`: `e1552b480c2ab14bab8fcb16a3ba205ab46ba3897c37da31f3d7204ba056e263`
  - `independent_audit_qec_hd.py`: `ae268fee03eacf5759abed676e36e475bffcfae27e11eceac2ec736028eb5cd2`
- `sha256sum -c --quiet SHA256SUMS`: all 61 entries OK, before and after all runs, in both copies.
- apros gate (`--dupes --strict`): 0 failures / 0 warnings on README.md, REPORT.md, PRIOR_ART.md, REPRODUCE.md (staged and fresh clone) and on the PR body (staged and live).
- Live PR body: byte-exact match with the staged body (GitHub normalizes to one trailing newline); ends with the required line "Posted via an automated research workflow on behalf of ahrazzle."
- Leak scan: 0 hits across all 62 shipped files (including decompressed certificates) for internal codenames, host paths, em dashes, spaced en dashes, prose @-mentions and model/vendor/CLI names; staged and fresh clone.
- Exclusions honored: no BRIEF_*, no *.log, no r4/ raw captures, no __pycache__, no binaries; two solver `*.out` raw captures dropped per repo `.gitignore` (inventory 61 files).

## Cleanup

- Staging clone and fresh-clone verification copy both deleted; neither path exists anymore.
- PR left OPEN for review; nothing merged, nothing pushed to main.
