# AUDIT-210-S110-EXT2: Track S110 Adversarial External-CLI Audit (Verifier 2)

- **Audit ID:** `AUDIT-210-S110-EXT` (`#3093`, Verifier 2)
- **Date (UTC):** `2026-11-25`
- **Target:** `track-s110-geosphere-net-gpu/` (`16` files, `42/42` RTX 3080 runs + pure-stdlib CI certifier, `REPORT_S110_GPU_EVAL.md` SHA-256 `76040b330e1fc5ff2ffc38e2dc2aa1b4e0ca36a18ed7856016034677c0f3826a`)
- **Provenance:** `vibe 3.1.4` (`--model zai-glm-5-3 --trust --auto-approve --disabled-tools edit --disabled-tools write_file`, session `a8909345-8110-fa1b-8dd6-1ca091301f6d`), strictly read-only on repo (`16/16` pre/post SHA-256 `OK`), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`), `SOP-11` zero-model-pollution prompt; all claims cross-verified against raw session journals (`0000000000000153.jsonl` / `0000000000000287.jsonl`).
- **Final Verdict:** **`VERIFIED_WITH_NITS`** (`0` trust-boundary/reproducibility/CS-08 defects; `D1` material normal-`z` vs `t(df=2)` methodological caveat + `N1–N5` minor nits)

---

## Verdict

**VERIFIED_WITH_NITS** — the certificate chain (`raw JSON -> independent stdlib recomputation -> canonical certificate bytes`) is intact and fully reproducible; no trust-boundary bypass, no integrity mutation, no `CS-08` parity/leak breach. One material statistical caveat (`D1`) and five minor nits (`N1`-`N5`), none of which break reproducibility of the recorded evidence.

## Adversarial Trust-Boundary & `CS-08` Audit Findings

**`D1` (methodological, material):** Paired tests use normal-`z` (`erfc`) with only `n=3` seeds instead of Student-`t(df=2)` or permutation. Independently, `H10a_Shell1_Cayley2x2`: `z=+3.8242`, `p_norm=6.56e-5`, `p_Holm=2.624e-4` (significant, `CONFIRMED`). Under `t(2)`: `p_t=0.0310`, `p_Holm=0.1239 > 0.05` — the headline `CONFIRMED` verdict would flip to non-significant. The choice is applied consistently (audit, certificate, `REPORT_S110_GPU_EVAL.md:79`, tests) and the Amendment-1 prereg mandates Holm but I found no clause locking `z` vs `t`. Anti-conservative, not fraudulent; the `t`-based sensitivity belongs in the report.

**Nits:**
- `N1` — `PREFLIGHT_REPORT.md:8` cites preflight `payload_sha256 = cef0bf8b...`, which matches **no** current artifact: the live 3-mode run and `s110_cpu_preflight_receipt.json` both give `cb603cb4...` (and `REPORT_S110_GPU_EVAL.md:15` agrees). Stale prose in a hashed evidence file.
- `N2` — `s110_geosphere_audit.py:466`: error text `expected Geosphere_Full < {anc}` inverts the enforced inequality (`mean_gain = N0 - Full < 0` means the anchors beat `Geosphere_Full`, i.e. `Full > anc` BPB). Unreachable on valid data; message would mislead on failure.
- `N3` — `s110_geosphere_audit.py:291-295`: `_verify_embedded_payload_sha` accepts either `indent=2` or compact serialization; slight format-pinning looseness. Not exploitable: content is still fully recomputed and byte-compared.
- `N4` — `s110_geosphere_audit.py:392,514-516` (also `c_a["tag"]`, `preflight["payload_sha256"]`): malformed-but-well-shaped keys raise untyped `KeyError/TypeError`, not the documented `S110AuditError`. Still fail-closed (nonzero `rc`), but the typed contract in the module docstring is overbroad.
- `N5` — `s110_train_eval.py:224`: the optional `corpus_path` loader cuts train/eval sequentially from a single file with no SHA-disjoint guard (potential overlap path). Not exercised by the S110 evidence: all 42 runs used the SHA-80/20 disjoint builder (`s110_train_eval.py:122-205`, `overlap_count==0` enforced at `:165`).

**Trust boundary (clean):** `O_NOFOLLOW` + `fstat` regular-file + size-cap reads, component-wise symlink-ancestor rejection, duplicate-key/NaN/CR/non-UTF8 rejection, canonical byte-equality of the certificate against a **full live recomputation** — the R5 suite (test_02) proves a re-signed forgery is caught by `EVIDENCE_RECOMPUTATION_MISMATCH`. `S110ModelConfig.validate()` (`s110_geosphere_models.py:830-833`) rejects all 4 Amendment-1 pruned mechanisms (plus a second `PRUNED` raise inside the Bingham operator at `:206`). `WEIGHTS=0` everywhere, zero weight-extension files. `CS-08`: `_select_dff_for_target_params` solves `d_ff` to exact 15M parity; measured params span `14,959,680-15,040,514` (max dev `0.2701% <= 0.50%`); analytical FLOP/token includes per-operator terms (`s110_geosphere_models.py:1239+`); ACT arms hold exact `16 = 2.000 x B` passes (`:971`); fixed `lr=1.5e-3`/`ngpt_lr=2.5e-3` shared across arms — no compute/lr/leak asymmetry found. BF16 autocast verified (`amp_bf16=true` in both result JSONs); Beltrami `[C,K]=0` verified from raw runs: `commuting_commutator_frob=0.0`, `m0..m4` drift `1.19e-7` (matches report's `1.2e-7`), noncommuting control `frob=2.04`, `o35` strictly-monotone collapse `true`; `pre_norm_faithfulness_rate = 1.0` in all 42 runs, mechanism implemented as worst-case deterministic re-patching (`s110_train_eval.py:477-526`).

## Independent Holm-Bonferroni, Parity & Raw JSON Verification

All recomputed from raw `h10a_gpu_results.json` / `h10b_gpu_results.json` with my own from-scratch implementation (zero audit-module imports):

| Test | my recompute | cert/report | match |
|---|---|---|---|
| Cayley vs Baseline | `+0.09435 +/- 0.02467`, `z=+3.8242`, `p=6.56e-5`, `p_Holm=2.624e-4`, sig YES | same | exact |
| Bingham / Darcy / ACT `p_Holm` | `0.4528 / 1.0 / 1.0`, `z=+1.03 / -5.63 / -6.74` | `2.3033+/-0.0266`; report tables 4.1 | exact |
| LOSO (`Ablated-Full`) | `NoCayley -0.0065 (z=-0.14)`, `NoBingham -0.0479 (z=-2.39)`, `NoDarcyEMA -0.2255 (z=-6.82)`, `NoACTDraft -0.2434 (z=-3.35)`; all `p_Holm=1.0`, 0/4 sig | report 4.3, cert | exact |
| `Geosphere_Full` vs N0 | `-0.3005 (z=-23.46)` etc. four anchors | cert/report | exact |
| Cayley vs N0 (4.2) | `+0.0938 (+3.14)`, `+0.1221 (+2.63)`, `+0.1393 (+2.47)`, `+0.2846 (+5.48)` | report 4.2 | exact |
| Holm arithmetic | sorted ascending, `p x (m-rank)`, monotone running max, step-down stop — exact; factor for Bingham (`x3`) correct | cert | exact |
| Parity/counters | `42/42` runs, 14 arms, seeds `{42,137,2026}` x each arm, `nan_steps=0`, max param dev `0.2701%` | cert `run_counts` | exact |
| Corpus | `train_sha256` equal across H10a/H10b, `eval_sha256` equal, `file_overlap_count=0/0` | cert corpus | exact |
| Zone-B | `3/3 clean_hardware_run=true`, `anomalies=[]` | report, cert | exact |
| Microbench | Darcy cuFFT `0.9265 ms` vs eager Hillis `2.4424 ms` (2.64x), step overhead `+20.97%` vs `+96.33%` (4.59x), full-model peak `2128.47 MiB`; pass `{op2,op4a,op4b}`, prune `{op1_cayley,op3_darcy}` | report/receipts | exact |

Note: the report scorecard lists `Geosphere_Full` train-run VRAM as `2,098 MiB` (run-record peak) vs the certificate's `2128.47 MiB` (microbench step peak) — different measurements, not a contradiction. PREREG SHA locks verified: both prereg files hash to exactly `2e645597...` / `a41399fdb...` as pinned in `s110_geosphere_audit.py:35-36` and asserted inside all four result/microbench JSONs.

## Gates, `-I x3` & `16/16` Integrity Summary

- **`16/16` SHA-256 pre == post, zero mutations** across the entire verification session; `0` symlinks, `0` hardlinks, `0` `__pycache__`/`.pyc`, `0` bare or tautological asserts (AST scan), `0` `/home/` strings inside any repo file.
- **Stock `/usr/bin/python3` 3.14.8 (`torch=None, numpy=None`)**: `s110_geosphere_audit.py --check s110_geosphere_certificate.json` -> `RC=0` x3 (`-I -B`, `-I -O -B`, `-I -B -W error`) with **bit-identical** 163-byte stdout (`OK ... runs=42 microbench=PARTIAL H10a=PARTIAL H10b=FALSIFIED cert_sha256=ff1a88bf...`) and **0 stderr bytes**. Caveat vs prompt spec: stdout is a deterministic 163-byte status line, not 0 bytes. `test_s110_geosphere_audit_r5.py`: **`6/6 OK` x3**, `RC=0`, identical output.
- **`s110_cpu_preflight.py` (venv, CPU-only)**: `PASS gates=10/10` x3, identical `payload_sha256 = cb603cb4...` matching `REPORT_S110_GPU_EVAL.md:15` and the receipt.
- **`aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`**: `passed=true`, `failures=[]`; the two named scripts both ran (`failures=[]` cleanly; note JSON `summary` exposes `r4_scripts_checked`/`r4_scripts_passed`, verified via overall pass + `failures=[]`).
- **Verifier temp-file cleanup note:** Initial two commands created two `/tmp` scratch files (`hash tee` + stderr redirect), immediately removed; `/tmp` verified clean afterwards and `16/16` SHA-256 unchanged.

**Bottom line:** the committed certificate is a faithful, independently recomputable function of the raw evidence; every trust-boundary gate attacked held. The only substantive caveat is `D1` (normal-`z` with `n=3` is anti-conservative; under `t(2)` the Cayley `CONFIRMED` verdict would not survive Holm) and the stale preflight hash in `N1` — both are documentation/methodology fixes, not reproducibility failures.

---

## Staging Delta Sign-Off (`AUDIT-210-STAGE-EXT` — `publish/aletheia-s110-geosphere-net @ e051d9d8f6e7`, `2026-11-25`)

- **Target:** `publish/aletheia-s110-geosphere-net/` (`feat/evidence-track-s110-geosphere-net` @ `e051d9d8f6e7e50f89bbe7c13c605851123be4e5`, `19` additive files `+11,768/-0` under `evidence/track-s110-geosphere-net-gpu/`, `Foundation-0/aletheia` `isPrivate == false` verified)
- **Provenance:** `vibe 3.1.4 --model zai-glm-5-3 --trust --auto-approve --enabled-tools bash --enabled-tools read_file` (`session_id: c1e7806a-6ad2-bf1d-288f-a685b31688c7`, `outcome: finished`), strictly read-only (`19/19` pre/post SHA-256 `OK` verified independently), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt.
- **Staging Verdict:** **`VERIFIED_WITH_NITS`** (`0` delta-attributable defects — **ready to push** `Foundation-0/aletheia#108`; the `2` non-blocking nits belong solely to pre-existing `origin/main` baseline files).

### Gate Summary (`100%` Delta Pass)

| Gate | Measured Result |
|---|---|
| `git status --short` (pre/post), DCO, Delta | Clean pre/post; `DCO=1` (`Signed-off-by:`); strictly `19` `A` files (`+11,768/-0`) under `evidence/track-s110-geosphere-net-gpu/` |
| Binary / pycache / home leaks / `AUDIT-*` / bare `assert`s | `0` binaries / `WEIGHTS=0`, `0` `__pycache__`/`.pyc`, `0` unix-home leaks, `0` `AUDIT-*` tags in track `README.md`, `0` bare `assert`s |
| `git merge-tree --write-tree` (`origin/main`, `#106`, `#107`) | **`RC=0` ×3** (`eb56f23d...` vs `origin/main`; throwaway out-of-repo read-only clone check `RC=0` vs `refs/pull/106/head` `9afccf8b...` & `refs/pull/107/head` `9630bcd3...`) |
| Upstream `cmp -s` & PREREG parity | **`16/16` `cmp -s` bit-identical** vs `track-s110-geosphere-net-gpu/` + **`2/2` exact** PREREG pins (`2e645597...`, `a41399fd...`) + `9/9` report/JSON SHAs verified (`8/8` frozen JSONs unmutated, `3/3` Zone-B `clean_hardware_run=true`) |
| Prior Review Closures (`D1`, `D2`, `EXT2-D1`, `N1–N4`) | All closed (`PREFLIGHT_REPORT.md` `cb603cb4...` + `2.682209e-7` + `600`-step `--multidomain`; `REPORT_S110_GPU_EVAL.md` exact `|mean(H/E)| <= 0.0248` & per-seed `<= 0.070645` + Student-`t(df=2)` `p_t=0.0310, p_Holm=0.1239` note; `s110_geosphere_models.py` cuFFT docs; `s110_geosphere_audit.py` typed `S110AuditError("MALFORMED_EVIDENCE_SCHEMA")` + fixed error text + Holm/Beltrami/microbench guards, `test_s110_geosphere_audit_r5.py` **`6/6 OK`**) |
| Stock `/usr/bin/python3` `-I ×3` (`torch=None, numpy=None`) | `s110_geosphere_audit.py --check` (`dd4d29fe5179...` **bit-identical ×3**, `RC=0`), `--standalone --json` (**byte-identical** to `s110_geosphere_certificate.json` ×3), `test_s110_geosphere_audit_r5.py` **`6/6 OK ×3`**, `tests/run_all.py` **`180/180 OK ×3`**, CI `*_audit.py` **`43/43 PASS`** |
| `aletheia twin-check` & `audit-check` | `twin-check`: **`cites_known_audits OK` (`unknown=0`, `cited=69, known=69`)**; staged `audit-check evidence/track-s110-geosphere-net-gpu --strict-ancestors --safety-scan --strict-unseeded --scripts s110_geosphere_audit.py` -> **`PASS`** (`files=19, bare_assert=0, leak=0, safety=0, r4=1/1`, identical under repo HEAD and `aletheia-fix-lean-gates-v2`) |

### Pre-Existing `origin/main` Nits (Zero Delta Attribution)
- `aletheia twin-check --json` reports `status=DRIFT (RC=1)` on 5 pre-existing cave-expedition checks (`audit_ids_contiguous` `AUDIT-101`, `n2_set_matches`, `seam_count_consistent`, `license_verbatim`, `ci_present`); `cites_known_audits` `unknown == 0` passes cleanly (note CLI syntax is `twin-check --json`, not `twin-check .`).
- Repo-wide `audit-check . --safety-scan` flags `48` `CYA-GAP-02/03/05` matches solely in untouched `origin/main` files (`tests/test_safety_r5.py` `30`, `CHANGELOG.md` `3`, `spec/LAWS_AND_GATES.md` `3`, `adapters/*` `10`, `prompts/*` `2`); staged `evidence/track-s110-geosphere-net-gpu/` has `0` findings (`PASS`), `bare_assert_count=0`, `leak_count=0`.

