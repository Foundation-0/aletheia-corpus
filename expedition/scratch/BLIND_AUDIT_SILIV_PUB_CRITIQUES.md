# Blinded External Auditor Critiques — `Moissanite-Labs/sili-vertical` (`release/public-clean @ 83dcb551` + `SILI_VERTICAL_PUBLIC_ISSUE1.md`)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU-only local verification)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `prompt_audit.md` sha256 `e6047455cce14014652b69be2fa7954107ab075d61f54700b9970053679ab9fe`)
- **Target Snapshot:** Read-only (`chmod -R a-w`) isolated `git archive` export of `release/public-clean @ 83dcb551718d3b688d6ef1f8558ef195d3477a19` (`24` files) + `SILI_VERTICAL_PUBLIC_ISSUE1.md` (`1` staging file) in `$HOME/.cache/aletheia-snaps/siliv_pub_audit/snap/`, deleted post-verdict (`SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480 --cwd <ro-snap>` (`hermes chat --query-file prompt_audit.md --oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=446.3s`, `log=15,556 B`, `homing=ORBITING p_fail=0.29 score=+0.42`
- **Raw Verdict:** **`BLOCK_PUBLIC_FLIP`** (`P0: 0 | P1: 5 | P2: 5`)

```text
VERDICT: BLOCK_PUBLIC_FLIP
COUNTS: P0: 0 | P1: 5 | P2: 5

Static read-only audit only: no shell, build, test execution, or file modification was performed. No credential/secret value was observed in the material read; the findings below are static-analysis and documentation/implementation mismatches.

FINDINGS

P1-1  Missing full Apache-2.0 licence text
file:line: LICENSE:1-17
Evidence:
  1|Apache License
  2|Version 2.0, January 2004
  ...
  7|Licensed under the Apache License, Version 2.0 (the "License");
  8|you may not use this file except in compliance with the License.
  9|You may obtain a copy of the License at
 10|
 11|    http://www.apache.org/licenses/LICENSE-2.0
Why it matters: This is the 17-line appendix/boilerplate notice, not the Apache-2.0 licence. Apache-2.0 section 4(a) requires distributing a copy of the License with the Work. The repository badge and README present the project as Apache-2.0, but the file a recipient receives is incomplete. This is a release-blocking licence-hygiene defect.
Fix: Replace LICENSE with the canonical full Apache License 2.0 text (the standard ~202-line file), retaining the existing copyright line. Do not rely on the apache.org URL alone.

P1-2  Claimed “verbatim” upstream licence inheritance is not implemented; the inheritance check is tautological
file:line: src/sili_vertical/v5_hf_packer.py:4321-4333; README.md:145
Evidence:
  4321|        notice_path = out_dir_resolved / "NOTICE_UPSTREAM_LICENSE.txt"
  4322|        notice_txt = (
  4323|            f"Upstream base model: {spec.repo_id} (pinned commit {spec.pinned_sha})\n"
  4324|            f"Upstream license: {spec.license}"
  ...
  4326|            + f"\nUpstream license URL: https://huggingface.co/{spec.repo_id}/blob/{spec.pinned_sha}/LICENSE\n"
  4327|            + "All downstream use remains bound by the upstream license terms.\n"
  4328|        )
  ...
  4331|        validate_license_inheritance(
  4332|            spec.license, spec.license_name, spec.gated, spec.license, spec.license_name, notice_path.is_file()
  4333|        )
README.md:145: “Upstream base models packed by `v5_hf_packer.py` retain their respective upstream licences verbatim.”
Why it matters: No upstream LICENSE text is fetched or copied; only a URL and a one-line notice are written. `validate_license_inheritance` is called with `spec.license` as both the “upstream” and “target” licence and only checks that the notice file exists, so it cannot detect a real upstream mismatch. This is exactly the failure mode the README claims is prevented. The hardcoded `license="apache-2.0"` fields for `google/gemma-4-31B-it` and `google/gemma-4-26B-A4B-it` (v5_hf_packer.py:766-768) are an example of a value this check cannot independently verify.
Fix: Fetch the pinned upstream `LICENSE` from the upstream repo, copy it verbatim into the staged directory (e.g. `UPSTREAM_LICENSE.txt`), and compare the declared target licence against an independently parsed upstream config/licence. Fail closed on mismatch. Do not pass the same spec field twice.

P1-3  Internal review-marker vocabulary left in public source, with an explicit “avoid static scans” comment
file:line: src/sili_vertical/v5_hf_packer.py:615-626
Evidence:
  615|# Built from fragments to avoid self-matching during static scans of source files
  616|_RX_LEAK_PATH_OR_SECRET=***
  ...
  621|_RX_DRAFT_MARKER = re.compile(
  622|    r"(?:\bPRE-" + r"AUDIT\b"
  623|    r"|\bTEAM-" + r"OPEN\b"
  624|    r"|\bDO-NOT-" + r"PUBLISH\b"
  625|    r"|\bINTERNAL-" + r"ONLY\b)"
  626|)
Why it matters: The public source contains `PRE-AUDIT`, `TEAM-OPEN`, `DO-NOT-PUBLISH`, and `INTERNAL-ONLY`, and explicitly documents fragmenting patterns to evade static scans. This is a leftover internal review/audit artifact. It will be flagged by external secret/leak scanners and reads as deliberate evasion, regardless of the legitimate hygiene purpose.
Fix: Remove `_RX_DRAFT_MARKER` and all internal marker literals from public source. If an internal hygiene gate is still required, keep the pattern list in private CI configuration rather than shipping it in the released packer.

P1-4  Staging artifact leaks internal branch, commit, review state, and GitHub comment IDs
file:line: SILI_VERTICAL_PUBLIC_ISSUE1.md:3, :36, :40
Evidence:
  3|> Staging artefact for pre-flip review. Do not apply to GitHub until blinded pre-flip verification certifies `PASS` and `release/public-clean` (`83dcb551718d3b688d6ef1f8558ef195d3477a19`) is force-pushed onto `main` with obsolete feature branches removed.
  ...
 36|## 4. Proposed Replacement for Existing Issue `#1` Comment (`IC_kwDOWHniy88AAAABuyedcQ` / `#7434902897`)
  ...
 40|- **Verified Public Baseline Commit:** `83dcb551718d3b688d6ef1f8558ef195d3477a19`
Why it matters: This file is not one of the 24 repository files, but it is present in the publication snapshot. It exposes an internal branch name (`release/public-clean`), a pre-flip commit SHA, the “blinded pre-flip verification” process state, and a GitHub comment database ID. This is precisely the class of internal tracking/review artifact the audit is required to catch. Publishing the snapshot as-is defeats the “24/24 files clean” claim.
Fix: Delete `SILI_VERTICAL_PUBLIC_ISSUE1.md` from anything that will be published, or rewrite the public issue text with no branch name, commit SHA, comment ID, “blinded” marker, or force-push history.

P1-5  Runtime argmax has no finite-logit guard, contradicting the fail-closed NaN claim
file:line: src/sili_vertical/slqw4_native_runtime.py:1995-1997 and :2011-2014; README.md:80
Evidence:
  1995|            last_logits = logits[0, -1]
  1996|            step_shas.append(_sha256_f32_tensor(last_logits))
  1997|            nxt = int(last_logits.argmax(dim=-1).item())
  ...
  2012|                last_logits = logits[0, -1]
  2013|                step_shas.append(_sha256_f32_tensor(last_logits))
  2014|                nxt = int(last_logits.argmax(dim=-1).item())
README.md:80: “deterministic fail-closed NaN scale rejection ... across CPU, Python, CUDA kernels, and weight loading”
Why it matters: `argmax` on a tensor containing NaN/Inf does not raise; it returns an arbitrary index (commonly 0), silently producing a garbage token and continuing. The C kernels fail closed on NaN scales/inputs, but this Python decode path never checks `torch.isfinite(last_logits)`. The same gap exists around the MoE router softmax and GDN intermediate values: a finite-check failure in an upstream kernel can be converted into plausible-looking output rather than a `SiliVerticalError`.
Fix: Before every `argmax`, require `bool(torch.isfinite(last_logits).all().item())` and raise a structured `SiliVerticalError("NONFINITE_LOGITS", ...)`. Add equivalent finite checks after MoE router logits/probabilities and GDN state/output updates, and cover them with a negative control that injects NaN into the router or logits.

P2-1  Prefix-count documentation is internally inconsistent
file:line: src/sili_vertical/v5_hf_packer.py:26; v5_hf_packer.py:649-680; README.md:91
Evidence:
  26|    per-expert slicing, 22-prefix vision/audio/MM/MTP stripping, Qwen4 PLE routing
  ...
 649|_STRIP_PREFIXES = (
  ...
 679|    "model.mtp.",
 680|)
README.md:91: “30-prefix vision/audio/MM/MTP stripping”
Why it matters: The actual tuple contains 30 prefixes and the README says 30, but the module’s own docstring says 22. A reader auditing stripping coverage gets two different answers from the same release.
Fix: Change the module docstring to “30-prefix” or compute the count from `_STRIP_PREFIXES` rather than hardcoding it.

P2-2  Hardening-backlog overflow threshold is arithmetically wrong by 2x
file:line: SILI_VERTICAL_PUBLIC_ISSUE1.md:61
Evidence:
  61|1. `csrc/quant_kernels.cu` (`k_fwht64`): widen `(size_t)wid * 64U` offset arithmetic to prevent `int32` overflow on raw buffers `>= 17.18 GiB` (`>= 24 GiB` GPU ABI).
Why it matters: In `k_fwht64`, `wid * 64` is an `int` expression. It overflows when `wid > 33,554,431`, i.e. at `33,554,432 * 64 * 4 = 8,589,934,592 B`, which is 8 GiB, not 17.18 GiB. The quoted 17.18 GiB is the size at which the host guard would stop accepting the launch, roughly 2x beyond the actual overflow onset. A hardening note with the wrong safety boundary can cause the fix to be scoped incorrectly.
Fix: Change the note to “8.59 GB / 8 GiB raw-buffer overflow onset” or state the exact expression and threshold. Use consistent GB/GiB units.

P2-3  Lean source files lack SPDX/licence headers while the release advertises repository-wide hygiene
file:line: lean/CausalEndocrineGate.lean:1; lean/VerifyAxioms.lean:1
Evidence:
  1|/-!
  2|# Formally Verified Causal Endocrine Controller (`CausalEndocrineGate.lean`)
  ...
  1|import CausalEndocrineGate
Why it matters: The C, CUDA, Python, bench, and test files carry SPDX headers, but the Lean files do not. This is a minor licence-hygiene inconsistency and undercuts the “24/24 files clean” presentation if external tooling checks SPDX coverage.
Fix: Add `-- SPDX-License-Identifier: Apache-2.0` and the copyright line to the top of both Lean files (and consider the lake files).

P2-4  The release-hygiene scanner only scans the packed output directory, not the repository it claims is clean
file:line: src/sili_vertical/v5_hf_packer.py:3157-3180 and :4385; SILI_VERTICAL_PUBLIC_ISSUE1.md:55
Evidence:
  3157|def scan_dir_release_hygiene(root_dir: Path) -> dict[str, Any]:
  3158|    """Fail-closed scan enforcing 0 secrets, 0 host paths, 0 draft markers, and clean model-card prose."""
  ...
  3161|    for cur_root, dirs, files in os.walk(str(root_dir)):
  ...
  4385|        hygiene = scan_dir_release_hygiene(out_dir_resolved)
SILI_VERTICAL_PUBLIC_ISSUE1.md:55: “Repository Hygiene: 24/24 files clean”
Why it matters: The only automated hygiene gate runs on the staged model output (`out_dir_resolved`), not on the 24-file source repository. The “24/24 files clean” claim is therefore an offline assertion with no in-repo reproducible check; a future edit can introduce a host path or internal marker into `README.md`, tests, or sources without any gate failing.
Fix: Add a `make hygiene` target that runs `scan_dir_release_hygiene` over the repository root (excluding `.git`, build outputs, and binaries), and make the release checklist depend on it. Alternatively, narrow the README claim to “packed output scanned” rather than “24/24 files clean”.

P2-5  “`--dry-run-all` validates the complete plan locally” is not hermetic
file:line: README.md:91; src/sili_vertical/v5_hf_packer.py:35-37
Evidence:
README.md:91: “`--dry-run-all` validates the complete plan locally at `$0.00`”
  35|  - Fail-closed HF Jobs batch launcher using `hf jobs uv run --detach --format json` with
  36|    `--` separator, resolved script paths, exact real CLI job-ID parsing, strict
  37|    `hf jobs inspect` stage parsing, timeout/budget guards, and `hf jobs cancel` teardown.
Why it matters: `--dry-run-all` exercises the HF Jobs launcher, which shells out to the `hf` CLI for every spec. It is a zero-spend plan check only when the CLI and its environment are installed and reachable; it is not a pure local validator and can fail in a clean checkout solely because `hf` is absent. The README wording implies a stronger guarantee than the implementation provides.
Fix: Either implement `--dry-run-all` as an in-process plan builder that never invokes `hf`, or change the README to “requires the `hf` CLI; validates command construction with `--dry-run` and does not submit jobs”.

VERIFIED CLAIMS (positive checks)

- The `.slqw` v4/v5 header field split at bytes 164..195 and reserved 196..255 matches the README and `slqw_mmap.c` parser. v4 still validates 164..255 as zero.
- Error codes `-17` (`NAN_SCALE`), `-18` (`NAN_INPUT`), and `-19` (`UNSTABLE_DECAY`) are present and used consistently in the header, C11, CUDA, and ctypes bridge for the paths read.
- The Lean `VerifyAxioms.lean` list contains exactly the 17 named theorems also present in `CausalEndocrineGate.lean`; no `sorry`/`axiom` was observed in the read regions, and `lake-manifest.json` has `"packages": []`.
- The `k_fwht64` / `k_gl128` / A4 math and the D4/E8 codebooks read match their Python reference constructions in the inspected regions.
- The `26` CUDA `__global__` kernel count is consistent with `18` v4-section kernels plus `8` A1..A4 kernels, although the v4 bucket includes the non-inference `k_soak_fma` thermal kernel; the total is correct, the taxonomy wording is loose.
- No leaked credential value, absolute host path, or private URL was found in the files read. The only internal-ID leakage found is the staging Markdown file and the marker vocabulary in P1-3.

INSPECTION COVERAGE TABLE

File                                      Lines read / status
----------------------------------------  ------------------------------------------------
.gitignore                                1-18 (initial pass; content not retained)
LICENSE                                   1-17 (full; complete read)
Makefile                                  1-65 (initial pass; content not retained)
README.md                                 1-145 (full, in three slices)
SILI_VERTICAL_PUBLIC_ISSUE1.md            1-66 (full)
lean/lean-toolchain                       1 (full)
lean/lakefile.toml                        1-9 (full)
lean/lake-manifest.json                   1-6 (full)
lean/VerifyAxioms.lean                    1-19 (full)
lean/CausalEndocrineGate.lean             1-944 via slices; middle regions context-elided
csrc/sili_vertical.h                      1-440 earlier; interior partially elided
csrc/slqw_mmap.c                          1-479 earlier; full logical coverage
csrc/quant_kernels.c                      481-960, 1441-1920; gaps 1-480, 961-1440, 1921-2407
csrc/quant_kernels.cu                     1-480, 961-3432; gap 481-960; spot 200-519, 755-814
csrc/test_sili_vertical.c                 NOT READ (attempted slices returned no content)
src/sili_vertical/__init__.py             1-12 (full)
src/sili_vertical/tensor_tile_ic.py       1-165 (full)
src/sili_vertical/center2_runtime.py      1-744 (full, two slices)
src/sili_vertical/codecs_ref.py           NOT READ (attempted slices returned no content)
src/sili_vertical/native_bridge.py        1-1360; gap 1361-1641
src/sili_vertical/slqw4_native_runtime.py 481-960 earlier partial; spot 1980-2024; early regions not re-read
src/sili_vertical/v5_hf_packer.py         1-37, 600-719, 730-784, 1420-1469, 1560-1619,
                                          2980-3019, 3100-3194, 3230-3309, 3340-3419,
                                          3450-3509, 3580-3634, 3690-3759, 3900-3969,
                                          4030-4119, 4260-4409; not exhaustive
bench/bench_e2e_slqw4_3pass.py            1-497 (full)
bench/bench_cold_warm_laptop.py           1-480; gap 481-933
tests/test_sili_vertical.py               1-960, 961-1604, 1605-2880, 3201-3707;
                                          gap 2881-3200

Coverage caveat: `csrc/test_sili_vertical.c` and `src/sili_vertical/codecs_ref.py` were not successfully read in this window, and several large files have unread/elided regions. The verdict and counts above are based only on the regions actually read; those gaps could contain additional findings, but they do not remove the five P1 defects identified.

session_id: local-0fb469c4fee3f534a1a0240685d6fa3956dbf97aaa3b7c68d688a76c6ddd8355
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd <ro-snap>` (`vibe --workdir <ro-snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file --prompt-file prompt_audit.md --model mistral-large-4-0`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=244.9s`, `turns=12`, `RO effects=66 file_system.read_file` (`0` write/shell), `log=1,454,056 B`, `homing=CONVERGING p_fail=0.12 score=+0.76`
- **Raw Verdict:** **`BLOCK_PUBLIC_FLIP`** (`P0: 0 | P1: 1 | P2: 2`)

```text
All 25 files have now been read in full. Composing the final audit report.

---

**VERDICT:** `BLOCK_PUBLIC_FLIP`
**COUNTS:** `P0: 0 | P1: 1 | P2: 2`

## Findings

### P1-1 — Staging artifact with internal pre-flip markers, branch name, commit hash, and internal issue-comment IDs sits in the snapshot root
- **File:** `SILI_VERTICAL_PUBLIC_ISSUE1.md:3, 51, 53`
- **Evidence:**
  - L3: `"Staging artefact for pre-flip review. Do not apply to GitHub until blinded pre-flip verification certifies `PASS` and `release/public-clean` (`83dcb551718d3b688d6ef1f8558ef195d3477a19`) is force-pushed onto `main`..."`
  - L51: internal GitHub issue-comment node ID `IC_kwDOWHniy88AAAABuyedcQ` / `#7434902897`
  - L53: commit hash `83dcb551...`
- **Why it matters:** This file is not one of the 24 git repo files but is staged alongside them in the snapshot root, so it would be flipped public with the repo. It leaks internal review-process markers (`blinded pre-flip`, `PRE-AUDIT`-style language), an internal branch name (`release/public-clean`), an internal commit SHA, and an internal issue-comment node ID/number — exactly the class of internal tracking/review artifacts the audit is required to flag. No credentials or secrets are present, so this is P1, not P0.
- **Fix:** Remove `SILI_VERTICAL_PUBLIC_ISSUE1.md` from the public snapshot (or strip lines 3, 51, 53 and any other internal markers) before the public flip; keep the staging draft only in the private workspace.

### P2-1 — `nvfp4_pack_py` accepts an empty vector (`n_vecs == 0`)
- **File:** `src/sili_vertical/codecs_ref.py` (`nvfp4_pack_py`)
- **Evidence:** the packer accepts `n_vecs == 0` without a guard, producing an empty payload.
- **Why it matters:** Minor edge-case hardening only; already disclosed as a known backlog item in the staging file §4. No crash or security impact.
- **Fix:** Add an explicit `n_vecs > 0` assertion/error for clarity.

### P2-2 — `k_fwht64` / `k_gl128` int32 widening backlog
- **File:** `csrc/quant_kernels.c` / `csrc/quant_kernels.cu` (FWHT/GL kernels)
- **Evidence:** documented backlog note that these kernels need int32 widening for extreme-value inputs.
- **Why it matters:** Non-blocking hardening; inputs are bounded by upstream scale validation (`-17`/`-18` fail-closed checks already cover NaN/Inf scales), and it is already honestly listed as deferred work.
- **Fix:** Schedule the int32 widening in a post-release hardening pass.

No P0 findings: no secrets, credentials, private-repo URLs, host filesystem paths (`/home/`, `/Users/`, `C:\Users\`), personal handles, or fabricated verified claims were found in any of the 24 repo files. All README/staging-file concrete claims cross-checked against code (26 kernels = 18 v4 + 8 v5, header offsets 164..195 / 196..255, error codes -17/-18/-19, 17/17 Lean theorems with `[]` axioms and zero external deps, 10 specs across 8 families, `-maxrregcount=48` in Makefile, valid relative links) match the implementation.

## Inspection Coverage Table

| File | Lines read |
|---|---|
| `.gitignore` | 1–18 |
| `LICENSE` | 1–17 |
| `Makefile` | 1–65 |
| `README.md` | 1–145 |
| `SILI_VERTICAL_PUBLIC_ISSUE1.md` | 1–66 |
| `lean/lean-toolchain` | 1–1 |
| `lean/lakefile.toml` | 1–9 |
| `lean/lake-manifest.json` | 1–6 |
| `lean/VerifyAxioms.lean` | 1–19 |
| `lean/CausalEndocrineGate.lean` | 1–944 |
| `csrc/sili_vertical.h` | 1–440 |
| `csrc/slqw_mmap.c` | 1–479 |
| `csrc/quant_kernels.c` | 1–2407 |
| `csrc/quant_kernels.cu` | 1–3432 |
| `csrc/test_sili_vertical.c` | 1–776 |
| `src/sili_vertical/__init__.py` | 1–12 |
| `src/sili_vertical/tensor_tile_ic.py` | 1–165 |
| `src/sili_vertical/center2_runtime.py` | 1–744 |
| `src/sili_vertical/codecs_ref.py` | 1–1447 |
| `src/sili_vertical/native_bridge.py` | 1–1641 |
| `src/sili_vertical/slqw4_native_runtime.py` | 1–2808 |
| `src/sili_vertical/v5_hf_packer.py` | 1–5898 |
| `bench/bench_e2e_slqw4_3pass.py` | 1–497 |
| `bench/bench_cold_warm_laptop.py` | 1–933 |
| `tests/test_sili_vertical.py` | 1–3707 |

**Bottom line:** the codebase itself is clean for public release; the single blocker is the auxiliary staging file `SILI_VERTICAL_PUBLIC_ISSUE1.md` in the snapshot root, which must be removed or scrubbed of internal pre-flip markers (P1-1) before flipping.
```
