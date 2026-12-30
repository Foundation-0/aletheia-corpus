# HF QEC v2 Publish Receipt

Dataset: `ahrazzle/quantum-error-detection-certificates` (public, `private: False`)
Live URL: https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates
Live commit SHA: `2e2d5c756d3823595c70b78f3d4b41c8b2d66ab7`
Commit URL: https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates/commit/2e2d5c756d3823595c70b78f3d4b41c8b2d66ab7
Previous (v1) commit SHA: `f7bedee3589601c754d332bce9cc05473ef42913`
Commit message: `v2: add audited 23-certificate higher-distance QEC LP/Terwilliger-SDP exclusion suite (math0 PR #509)`

Source snapshot: `Foundation-0/math0` PR #509, branch `feat/qec-higher-distance-exact-sdp`,
HEAD verified `55cb41b855d23af0c30338d5c253f6edb6235f03`, directory `studies/qec-higher-distance-exact-sdp/`.
Staging: `[REDACTED_SECRET:unix_home_path]/hf-releases/quantum-error-detection-certificates` (kept, not deleted).
Environment throughout: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, scripts run with `python3 -I -B`.

## Inventory

| Item | Count | Size |
|---|---:|---:|
| Staged files total (incl. root `SHA256SUMS`) | 99 | 931,958 bytes (1.2 M) |
| Files covered by root `SHA256SUMS` | 98 | - |
| Live repo files (99 + HF-added `.gitattributes`) | 100 | - |
| v2 suite files in `higher_distance_exact_sdp/` | 62 | 840 K |
| v2 suite internal manifest entries | 61 | - |
| `higher_distance_summary.jsonl` rows | 23 | - |
| v1 `certificates_summary.jsonl` rows (untouched) | 14 | - |

Root `SHA256SUMS` regenerated sorted under `LC_ALL=C`, excluding only the root `SHA256SUMS`
itself and any `.cache` / `.git` / `__pycache__` / `*.pyc`; covers all 62 v2 files including
the suite's own `SHA256SUMS`. `sha256sum -c SHA256SUMS` exits 0 (98/98 OK), re-verified
after the full script battery (no script modified any file).

## v1 verification (staged, final pre-upload battery)

| Check | Result |
|---|---|
| `verify_quantum_codes.py` | exit 0, VERIFIED 14 blocks 212, portfolio_sha256 `64223806cd629bc147486d1e95a753b708e0f2fa158a0b56958ea0bf2a2eda7d` |
| `independent_quantum_codes_recheck.py` | exit 0, 14/14 independently verified |
| `mutate_quantum_codes.py` | exit 0, 3645/3645 killed, 0 survivors |
| `check_boundaries.py` | exit 0, 62 tests, 0 unexpected, 0 uncontrolled |
| `stress_operator_proof.py` | exit 0, 2640 checks, 0 failures |
| `crosscheck_balance.py` | exit 0, 25 rows balanced |
| `audit_comparisons.py` | exit 0 |
| `reproduce.py` | exit 0, PASS (3 identical stdout streams, empty stderr) |
| v1 files vs live v1 repo (pre-update) | `diff -r` identical except HF `.gitattributes` |

## v2 verification (source snapshot, then staged, then live copy)

| Check | Source clone | Staged | Live copy |
|---|---|---|---|
| suite `sha256sum -c SHA256SUMS` | 61/61 OK | 61/61 OK, exit 0 | exit 0 |
| `verify_qec_higher_distance.py` | 23/23, N0=23 N1=0 N2=0 | 23/23, N0=23 N1=0 N2=0 | 23/23, N0=23 N1=0 N2=0 |
| portfolio digest | `84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6` | same | same |
| `independent_audit_qec_hd.py` | PASS | PASS | PASS |
| `independent_audit_qec_hd.py --attacks` | - | 35 rejected, 0 accepted | - |
| `mutate_qec_higher_distance.py` | - | 302/302 killed, 0 survivors | - |
| R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | - | byte-identical stdout, 0/0/0 stderr bytes | - |

Method split confirmed from certificates: 20 `lp_farkas` + 3 `sdp_terwilliger`, all novelty N0.

## apros gate receipts (`verify_apros_gate.py --dupes --strict`)

| Target | Failures | Warnings |
|---|---:|---:|
| Staged `README.md` body (YAML frontmatter stripped) | 0 | 0 |
| Live `README.md` body (re-fetched from HF, frontmatter stripped) | 0 | 0 |
| Staged `README.md` full file (frontmatter included) | 0 | 1 (A8) |

The single full-file A8 warning is the YAML frontmatter block itself measured as a
454-character "paragraph" (limit 420); it is machine metadata, not prose. The task-specified
gate object is the markdown body, which passes 0/0 both staged and live. Frontmatter was
kept in the v1 block style with one additive second config; compacting it further would have
required renaming files or dropping the explicit `split:` form, which was judged a worse
trade than a metadata-length warning.

## Leak scan (all 99 staged files, including decompressed `.json.gz` certificate payloads)

| Pattern | Hits |
|---|---:|
| Em dashes (U+2014) | 0 |
| En dashes (U+2013) | 0 |
| Host paths (`/home/<user>`, `/Users/<user>`) | 0 |
| Internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `KG-*`) | 0 |
| Model/vendor/CLI names | 0 |
| Secrets / tokens / key material | 0 |
| `__pycache__` / `*.pyc` | 0 |
| Social `@`-mentions | 0 (remaining `@` tokens are Python decorators such as `@lru_cache` and the `@` matmul operator inside code) |
| `WEIGHTS=0` | present (README.md line 129) |

Live `README.md` re-scan after upload: 0 em dashes, 0 en dashes, 0 host paths, 0 internal
IDs, 0 `@`-mentions.

## Live verification

- `diff -r` staged vs live download: identical except HF-added `.gitattributes`.
- Hash equality staged vs live: `README.md` `58a9b9310715f1992e24c61c112b648dd488d9b410c8ee0d7f20ff856762a859`,
  root `SHA256SUMS` `d9392747f9fc3daf0bcb04994369224519924d32d8256360c393093864a039df`,
  suite `SHA256SUMS` `00a8054047fbc6dad7d7661f1f38255d77be3e8b5130e6f4c67b54fba110ff88`,
  `verify_qec_higher_distance.py` `34d3949bf21c538bb40205786a6a3d616b1cd871ecab035718330415eb4c876f`.
- Live root manifest `sha256sum -c` exits 0; live suite manifest exits 0; live-copy verifier
  reproduces 23/23 N0 with the same portfolio digest; live-copy independent audit PASS.
- HF dataset viewer: both configs registered and converted to parquet with 0 pending,
  0 failed, not partial: `certificates` (14 rows) and `higher_distance_exact_sdp` (23 rows),
  37 rows total.

## Deviations and notes

1. `higher_distance_summary.jsonl` sits at the repo root, not inside
   `higher_distance_exact_sdp/`. The suite verifier and the zero-shared-code cross-check bind
   the full directory inventory against the suite's 61-entry `SHA256SUMS`; placing the summary
   inside the suite directory made `verify_qec_higher_distance.py` fail with
   `REJECT manifest inventory` and the audit fail with `incomplete manifest`. Root placement
   keeps all 62 audited files byte-identical to PR #509 commit `55cb41b8`. A second YAML
   config (`config_name: higher_distance_exact_sdp`, path `higher_distance_summary.jsonl`)
   exposes the summary to the dataset viewer; v1 `certificates_summary.jsonl` and its config
   are untouched, so the v1 viewer surface is unchanged.
2. Summary schema (v2 rows): `id`, `suite`, `regime`, `q`, `n`, `K`, `d`, `method`, `claim`,
   `novelty_tag`, `certificate_file`, `status`. Distinct from the v1 schema; the two configs
   keep the viewer schema-clean per config.
3. README v2 section documents: 23 certificates (16 binary `d = 3,4,5`; 7 qutrit `d = 2,3,4`),
   20 LP Farkas + 3 Terwilliger SDP, 10 positive controls, 23 N0 / 0 N1 / 0 N2, 302/302
   mutation kills, 35/35 adversarial probes rejected, zero-shared-code audit, 3x R4 parity,
   the inconclusive SDP scans at `((7,3,3))_2`, `((9,13,3))_2`, `((11,7,4))_2` (LP-feasible
   with exact witnesses, no semidefinite feasibility claimed), the deliberate qutrit-SDP
   omission, and prior-art attribution to Angles Munne and Huber (arXiv:2603.19901).

## Cleanup confirmation

- Temp clone `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0-qec-hd-for-hf`: deleted immediately after
  copying; verified absent.
- Live-check download dirs `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/hf-qec-v2-livecheck/` and
  `hf-qec-v1-livecheck/`: deleted after live verification.
- Staging directory `[REDACTED_SECRET:unix_home_path]/hf-releases/quantum-error-detection-certificates`: KEPT
  (99 files, 931,958 bytes), not deleted.
- Verification working outputs retained at `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/v2verify/`.
