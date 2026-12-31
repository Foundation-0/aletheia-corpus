VERDICT: PASS | P0:0 | P1:0 | P2:0

# Micro-delta verification: `langlands_shtuka_x_hg`

SHA-256 of `SHA256SUMS.txt`: `db185304f6ec3fb433f7b270c3d610d264e89aff3a04f94ff38e87fdb027edd5`

| Item | Status | Evidence |
|---|---|---|
| P1-1 | CLOSED | Hajdu & Tijdeman, Crelle 534 (2001) 119-128, Thm 1 & Rem 1 cited in MANUSCRIPT Sec. 6 and Ref. [1], and in STUDY_REPORT. Unrestricted kernel and sharp width are N0. N1_prov is narrowed to the symmetric `(y-x)` refinement, threshold rank and tensor-calibrated loss bridge. |
| P2-1 | CLOSED | MANUSCRIPT.md:49 reads "matrix units inside the diagonal blocks"; old wording absent from the bundle. |
| P2-2 | CLOSED | Both scripts compute rank 29 over Q, 28 for all 29 single deletions, 19 with the pair fixed, and facet ranks 26 linear / 25 affine on 3 walls. Methods differ (interpolation + fraction-free elimination vs product rule + rational sparse reduction). No cross-import, no identical function bodies. Report states 55 computed / 11 specification. |
| P2-3 | CLOSED | Report limits internal digests to uncoordinated edits and relies on external manifest pinning. Every Four->Five probe below was rejected by `--check` and refused by `--write`, seals untouched. |
| P2-4 | CLOSED | Split 66 json + 26 prose + 16 math_code = 108 killed; 42 fresh-write refusal probes (= 26 + 16, counted once). Zeros come from a `Counter` over observed outcomes. Code, receipt and report agree. |
| P2-5 | CLOSED | Ten named references, including all seven requested. No unnamed local-report citations or tracking IDs found. |
| P2-6 | CLOSED | In-place read-only `--check --jobs 2`: exit 0, no permission errors, PYCACHE=0, 3-mode parity, bundle files unchanged. |

## Replays
- Manifest: 8/8 OK in the read-only directory.
- Read-only directory and clean `/tmp` copy, same result: exit 0, killed=108/108, survivors=0, misattributed=0, exception_only=0.

## Four->Five probes (writable `/tmp` copies)
- Manuscript only, report only, and both documents: rejected by each implementation.
- Both documents plus re-pinned digests: rejected by the primary's rendered text.
- Both documents, digests and primary template: primary accepts, but the independent
  implementation's computed minimum still rejects.
- A full re-seal that also edits the second script's sentence template was not attempted;
  the report discloses that limit.

## Notes (not findings)
- The first read-only replay exited 1 with `[Errno 122] Disk quota exceeded`. The host's per-user
  `/tmp` quota was full; the bundle was not at fault. The passing replays set `TMPDIR` to a
  `/dev/shm` directory, otherwise using the specified command. The report documents the
  need for a writable temporary directory.
- Crossref confirms the Hajdu-Tijdeman title, authors, journal, year and DOI. Its record gives no
  page range and lists the volume as "2001", so 534 and 119-128 were not confirmed there.
  The paper's full text was not opened in this pass.
- Scope: the seven delta items only. The mathematics was not re-audited.
