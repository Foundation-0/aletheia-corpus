# Blinded European Independent Read-Only Audit — `VIBE-E38` (`Foundation-0/ground0#48`)

- **Audit ID:** `VIBE-E38-GROUND0-PR48-DEC14`
- **Date (UTC):** `2026-12-14 10:46Z`
- **Target PR:** `Foundation-0/ground0#48` (*Vector #3 Wave 1 Frontier Math Exact Certificates: Kissing `d=3..16, 24`, Bilinear `<4,4,4> <= 47`, Farkas Pruner, Erdős–Straus Mod-840, `+130` Pure-`Init` Lean `4.36.0` theorems*)
- **Branch / Base / Head Commit:** `feat/frontier-math-certificates-w1` -> `main@9e9023ab4578ee2a382de1a20604c117aed6de78` | Head `29b4959c807e8b47274f41cf74eda6e00a7998e3` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`)
- **Blinded Reviewer Harness:** `vibe` (`3.2.1`) / `mistral-large-4-0` invoked via canonical `ext_worker_run.py --cli vibe --model mistral-large-4-0 --thinking low --timeout 360 --read-only` (`--enabled-tools read_file`, `--max-turns 35`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`)
- **Blinding Guarantee (`SOP-11`):** Zero model, vendor, tier, or CLI names and zero internal IDs (`EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`, `Track S*`) in blinded prompt (`8,616 B`, SHA-256 `f22dd6e2b6ec5c2181b560986230ba1071d5e9e845ebe7aa3ed63de667a0ad24`, mechanically verified `0` leaks).
- **Resource Envelope (`K-06`):** `$0` cloud spend, `0` local `lake build`, `0` local PyTorch, `<= 19.23 MiB` peak local RSS across all offline Python checks.
- **Isolated Snapshot Lifecycle:** Staged exact 29 PR files + `PR_48_BODY.md` + `PR_48_MODIFIED_DIFF.patch` into `$HOME/.cache/aletheia-snaps/ground0_pr48_audit/` (`chmod -R a-w`), verified `0` git-blob-SHA and `0` `SHA256SUMS` mismatches, then unlocked and completely deleted post-verdict (`SNAPSHOT_REMOVED_OK`, `PARENT_DIR_REMOVED_OK`).
- **Live GitHub Actions CI Status (checked `2026-12-14 10:45Z`):** `45/45` checks **`QUEUED`** (`0` failing, `0` cancelled, `0` skipped, `0` completed; queued since `2026-12-14T10:19:22Z`, including `verify-lean / Lean 4.36.0 Kernel Replay (frontier-math-certificates-lean)` job `151563779480`, `verify-lean / Static Pure-Init & 3-Mode Parity` job `151563778520`, `verify / verify` job `151563778855`, `CodeQL` × 4, `pages / build`).

---

## 1. Verdict & Severity Summary

| Channel | Verdict | `BLOCKER` | `MAJOR` | `MINOR` | `NIT` | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| **Blinded Reviewer (`vibe` / `mistral-large-4-0`, RO)** | **`PASS_WITH_NITS`** | `0` | `0` | `0` | `3` | `39` parallel `file_system.read_file` calls (`0` bash/write), `28` unique staged files (`26/29` PR files directly + `PR_48_BODY.md` + `PR_48_MODIFIED_DIFF.patch` covering remaining `3/29` diffs), `rc=0`, `73.2s` |
| **Independent Offline Mechanical + Source Cross-Check** | **`PASS_WITH_MINOR`** | `0` | `0` | `1` | `1` | Caught per-module Lean theorem count drift in docs (`65/24/20/21` vs actual `56/29/20/25`; total `130` exact) + defensive C11 parser overflow/sign guard nit (`<=19.23 MiB` RSS, `0` `lake build`) |
| **Combined `VIBE-E38` Adjudication** | **`PASS_WITH_MINOR`** | **`0`** | **`0`** | **`1`** | **`4`** | **Zero mathematical, Lean soundness, or public-repo hygiene blockers.** Safe to merge once live GitHub Actions CI (`45` queued checks, incl. `Lean 4.36.0 Kernel Replay`) goes green; recommend quick 3-number doc fix (`M1`) either pre-merge or in immediate follow-up. |

---

## 2. Staged PR #48 File Manifest & Cryptographic Integrity (`29` Files, `15,551` Lines, `483,069 B`)

Every staged file was verified byte-for-byte against GitHub PR #48 git blob SHA-1s (`blob_mismatches=0`) and commit `29b4959c`'s `SHA256SUMS` (`sha256_mismatches=0`, `missing_from_sums=0`).

| File Path | Status | Lines | Bytes | Git Blob SHA-1 (12) | SHA-256 (16) | In `SHA256SUMS` | Blinded Read |
| --- | --- | ---: | ---: | --- | --- | :---: | --- |
| `.github/workflows/verify-lean.yml` | `modified` | `139` | `5,088` | `a907db031e61` | `426d41dbe16a42ad` | `True` | Direct (`1x`) + Patch |
| `SHA256SUMS` | `modified` | `590` | `72,244` | `63d988744754` | `84bcae296488a4a8` | `True` | Via `PR_48_MODIFIED_DIFF.patch` |
| `packages/README.md` | `modified` | `61` | `18,314` | `43493d067fec` | `a6ea616f67f34e23` | `True` | Via `PR_48_MODIFIED_DIFF.patch` |
| `packages/frontier-math-certificates-lean/BilinearMatMulCert.lean` | `added` | `608` | `23,501` | `ab921727bb1e` | `4d5e4fae30c636dc` | `True` | Direct (`2x`, full) |
| `packages/frontier-math-certificates-lean/ErdosStrausReductionCert.lean` | `added` | `218` | `10,584` | `415732e2bfc4` | `870a1ec0bf01a8a9` | `True` | Direct (`1x`, full) |
| `packages/frontier-math-certificates-lean/FarkasPrunerCert.lean` | `added` | `266` | `10,719` | `3c99762386c5` | `28609ca9875748a6` | `True` | Direct (`1x`, full) |
| `packages/frontier-math-certificates-lean/KissingDelsarteCert.lean` | `added` | `1,028` | `54,851` | `d4a82f03dcf5` | `094b43c59e847f64` | `True` | Direct (`4x`, full) |
| `packages/frontier-math-certificates-lean/LICENSE` | `added` | `202` | `11,358` | `d64569567334` | `cfc7749b96f63bd3` | `True` | Direct (`1x`, header) |
| `packages/frontier-math-certificates-lean/README.md` | `added` | `22` | `4,069` | `bdc722fca108` | `d4d24406d041aae6` | `True` | Direct (`1x`, full) |
| `packages/frontier-math-certificates-lean/VerifyAxioms.lean` | `added` | `137` | `8,114` | `4292dc055cf1` | `1d22ff9bf088d8e1` | `True` | Direct (`1x`, full) |
| `packages/frontier-math-certificates-lean/axioms_manifest.txt` | `added` | `130` | `11,025` | `67b6fbabf282` | `af9a4b607bc1cd88` | `True` | Direct (`1x`, full) |
| `packages/frontier-math-certificates-lean/lake-manifest.json` | `added` | `5` | `135` | `799bfbfb973b` | `ed32fe8b8f963822` | `True` | Direct (`1x`, full) |
| `packages/frontier-math-certificates-lean/lakefile.toml` | `added` | `26` | `424` | `8dcfd1d1c3b9` | `59e453ef42e0eae5` | `True` | Direct (`1x`, full) |
| `packages/frontier-math-certificates-lean/lean-toolchain` | `added` | `1` | `25` | `00f848359b1c` | `582a63f8f9c51280` | `True` | Direct (`1x`, full) |
| `theorems/README.md` | `modified` | `24` | `8,540` | `a4748f6efa3b` | `4fa4138c5b13571c` | `True` | Via `PR_48_MODIFIED_DIFF.patch` |
| `theorems/frontier-math-certificates/README.md` | `added` | `109` | `14,295` | `d3018d93803a` | `ea6531a1eaaa2ed1` | `True` | Direct (`1x`, full) |
| `theorems/frontier-math-certificates/certificates/bilinear_atlas.json` | `added` | `1,677` | `21,614` | `ae10336ba1a9` | `fa9fcb94160c339e` | `True` | Direct (`2x`, head/tail) |
| `theorems/frontier-math-certificates/certificates/erdos_straus_scan_receipt.json` | `added` | `17` | `939` | `c02bb3f89cb3` | `7309121a1a86dacc` | `True` | Direct (`1x`, full) |
| `theorems/frontier-math-certificates/certificates/farkas_bnb_receipt.json` | `added` | `5,422` | `69,888` | `0365bec8125f` | `785500be95468a9f` | `True` | Direct (`2x`, head/tail) |
| `theorems/frontier-math-certificates/certificates/kissing_atlas_d3_16_24.json` | `added` | `1,904` | `31,955` | `6ed98c0594ab` | `d7def8752d802e21` | `True` | Direct (`3x`, head/mid/tail) |
| `theorems/frontier-math-certificates/check.sh` | `added` | `62` | `3,528` | `7c1b29e49c17` | `72682aebfb4e55b5` | `True` | Direct (`1x`, full) |
| `theorems/frontier-math-certificates/python/mutation_suite.py` | `added` | `169` | `6,232` | `e7132c14531e` | `69cf77dab6f0c4fd` | `True` | Direct (`1x`, full) |
| `theorems/frontier-math-certificates/python/verify_frontier_certificates.py` | `added` | `675` | `24,553` | `b13beaa651ca` | `f23c63d1b3d26b66` | `True` | Direct (`2x`, full) |
| `theorems/frontier-math-certificates/src/erdos_straus_scan.c` | `added` | `243` | `9,425` | `41d1853c1927` | `328420d54f90905d` | `True` | Direct (`1x`, full) |
| `theorems/frontier-math-certificates/src/farkas_cert_check.c` | `added` | `240` | `7,738` | `88ae10bdab90` | `f90437574eb37fa5` | `True` | Direct (`1x`, full) |
| `theorems/frontier-math-certificates/src/flip_graph_f2.c` | `added` | `676` | `23,763` | `f45563e71964` | `c68de2115888cf3b` | `True` | Direct (`2x`, full) |
| `theorems/frontier-math-certificates/src/kissing_exact_check.c` | `added` | `701` | `21,485` | `d935bbd7b50b` | `7a97ee90de729294` | `True` | Direct (`2x`, full) |
| `theorems/frontier-math-certificates/wave2_scale_spec/dry_run_shard_runner.py` | `added` | `124` | `4,897` | `435d2edfdf54` | `90ff8621499e0591` | `True` | Direct (`1x`, full) |
| `theorems/frontier-math-certificates/wave2_scale_spec/wave2_manifest.json` | `added` | `75` | `3,766` | `bc4a3d22045a` | `c39a747d6784fb62` | `True` | Direct (`1x`, full) |

---

## 3. Independent Offline Mechanical Verification (`<= 19.23 MiB` RSS, `0` `lake build`, `0` PyTorch)

1. **Python 3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `verify_frontier_certificates.py`: `RC=0` (`0.74s`, `<= 18.82 MiB` peak RSS, `1,887 B` stdout, `0 B` stderr, byte-identical across all 3 modes, stdout SHA-256 prefix `5933e2900d93228b`). Independently verified all 15 Delsarte–Gegenbauer Sturm + factored-SOS certificates, all 6 bilinear tensor witnesses (`9,513` 6-index entries), all 28 Farkas certificates + 1,000-LP matched null, and the Erdős–Straus receipt + top-5 hardest primes.
   - `mutation_suite.py`: `RC=0` (`0.036s`, `<= 19.16 MiB` peak RSS, `1,850 B` stdout, `0 B` stderr, **`14/14` adversarial mutations killed / `0` escaped**, 3-mode byte-identical, stdout SHA-256 prefix `dff37c5d71fc4b38`).
   - `dry_run_shard_runner.py --dry-run`: `RC=0` (`0.038s`, `<= 19.23 MiB` peak RSS, `276 B` stdout, `0 B` stderr, `41` shards / `4` campaigns / `$0` spend / `plan_sha256=2032cd5ff53c22ec72475b551468ec340e0d2bfb5c5206f64e3fc9e355f02d95`, 3-mode byte-identical, stdout SHA-256 prefix `7da8e914edaa55bd`).
2. **Python AST Exactness Hygiene (`3/3` `.py` files):** `0` bare `assert` statements, `0` float literals, `0` `float()` calls; all `/` operators are strictly `Path / str` or exact `fractions.Fraction / Fraction`.
3. **Pure-`Init` Lean `4.36.0` Static Audit (`5/5` `.lean` files + `axioms_manifest.txt`):**
   - `0` occurrences of `sorry`, `admit`, `axiom`, `Classical`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `unsafe`, `implemented_by`, `@[extern]`, `partial`, `opaque`, `noncomputable`, `set_option`, `Mathlib`, `Std`, `Batteries`.
   - `lake-manifest.json` has `"packages": []`; `lean-toolchain` pins `leanprover/lean4:v4.36.0`.
   - Exact theorem inventory: `KissingDelsarteCert.lean` = **`56`**, `BilinearMatMulCert.lean` = **`29`**, `FarkasPrunerCert.lean` = **`20`**, `ErdosStrausReductionCert.lean` = **`25`** → **`130` public theorems (`0` private)**.
   - `VerifyAxioms.lean` lists all `130` unique `#print axioms` lines; `axioms_manifest.txt` (SHA-256 `af9a4b607bc1cd881bb55e54877a2846e9e35f4da9494970f885c772bd357a1c`, exact match with PR body) records **`10 []`**, **`45 [propext]`**, **`75 [propext, Quot.sound]`** (`0` `Classical.choice`, `0` `sorryAx`).
   - JSON ↔ Lean cross-check: `15/15` Kissing dimensions (`d=3..16, 24`) match exact upper bounds (`cert_d{d}`), `14/14` non-`d=3` dimensions have `R ≡ 0`, and `5/5` Erdős–Straus hardest primes below `10^8` match verbatim between `erdos_straus_scan_receipt.json` and `ErdosStrausReductionCert.lean`.
4. **Public-Repo & Prior-Art Hygiene (`29/29` PR files + `PR_48_BODY.md`):** `0` secrets, `0` `/home/<user>` or `/Users/<user>` paths, `0` internal IDs, `0` AI vendor/model names, `0` duplicate JSON keys, Apache-2.0 LICENSE + SPDX headers present, clean prior-art attribution (`N0`/`N1` scoping vs Delsarte–Goethals–Seidel 1977, Odlyzko–Sloane 1979, Levenshtein 1979, Musin 2008, Strassen 1969, Laderman 1976, Kauers–Moosbauer 2023, Mordell 1967, Salez 2014).

---

## 4. Merged Findings & Nits (`0 BLOCKER / 0 MAJOR / 1 MINOR / 4 NIT`)

| ID | Source | Severity | File & Lines | Finding & Recommended Action |
| --- | --- | --- | --- | --- |
| **`M1`** | Independent Mechanical Cross-Check | **`MINOR`** | `packages/frontier-math-certificates-lean/README.md:8-11`; `PR_48_BODY.md:7,11,15` | **Per-module Lean theorem sub-counts drifted vs actual declarations.** Docs state `KissingDelsarteCert.lean` (`65`), `BilinearMatMulCert.lean` (`24`), `FarkasPrunerCert.lean` (`20`), `ErdosStrausReductionCert.lean` (`21`). Actual public `theorem` counts (and `#print axioms` sections in `VerifyAxioms.lean`) are **`56`**, **`29`**, **`20`**, and **`25`** (`56 + 29 + 20 + 25 = 130` exact; `0` private theorems). Aggregate count (`130`), `packages/README.md` (`8,193` across `38` packages), and `axioms_manifest.txt` (`10 []`, `45 [propext]`, `75 [propext, Quot.sound]`) are all exact. **Fix:** Update the three per-module counts in `packages/frontier-math-certificates-lean/README.md:8-11` and `PR_48_BODY.md`. |
| **`F1`** | Blinded Reviewer (`vibe`) | **`NIT`** | `theorems/frontier-math-certificates/src/flip_graph_f2.c:641-657` | **`run_search_444` exit code does not gate on reaching rank 47.** Returns `0` whenever `verify_f2_exact == 0`, even if `best.R > 47`, so `check.sh` step `[2/6]` acts as an invariant-preserving live search demo rather than a rank-47 attainment gate (the certified rank-47 witness is independently verified in step `[1/6]` via `--verify certificates/bilinear_atlas.json`). |
| **`F2`** | Blinded Reviewer (`vibe`) + Mechanical | **`NIT`** | `theorems/frontier-math-certificates/README.md:99`; `src/flip_graph_f2.c:647-655`; `src/farkas_cert_check.c:188-192,222,231,236` | **`double` used strictly for wall-clock timing/throughput formatting vs terse README wording.** `README.md:99` writes `"zero floats across all four sources"`, whereas `flip_graph_f2.c` and `farkas_cert_check.c` use `double` solely for `CLOCK_MONOTONIC` elapsed time (`dt`) and ops/sec display; zero floats appear in any mathematical or verification path (accurately qualified in the C file headers as `"Zero floating-point arithmetic in verification"`). |
| **`F3`** | Blinded Reviewer (`vibe`) | **`NIT`** | `PR_48_BODY.md:1-28` | **Machine-dependent performance timings.** Timing/throughput claims (`36.379s`, `~2.26M flips/sec`, `~0.31s`, `~10.8–11.3M certs/sec`) are local hardware benchmarks not reproducible from a static snapshot; all deterministic checkable quantities (`9,513` entries, `22014/92 = 239.28x`, `5,761,455` primes, `179,468` hard primes, XOR digest `886c66e1936ee1b9`, `axioms_manifest.txt` SHA-256, `plan_sha256`) match identically. |
| **`N4`** | Independent Mechanical Cross-Check | **`NIT`** | `src/farkas_cert_check.c:41-54`; `src/flip_graph_f2.c:400-413,667`; `src/kissing_exact_check.c:541-543` | **Defensive C11 parser bounds hardening for untrusted/Wave-2 inputs.** `parse_int64`/`parse_i64` accumulate decimal digits in `uint64_t` without overflow rejection; `kissing_exact_check.c:541-543` reads `bi_d.d[0]`/`bi_deg.d[0]`/`bi_ub.d[0]` without explicitly checking `len == 1 && sign > 0`; `erdos_straus_scan.c:33` enforces `n <= 2^31` (overflow-proof for Wave-1 `10^8`, will need wider `u128` guard/CLI before Wave-2's `10^10` campaign). Non-blocking for all Wave-1 certificates, which are well within bounds and independently checked in Python exact `int`/`Fraction`. |

---

## 5. Pillar-by-Pillar Mathematical & Formal Claim Matrix

| Pillar | Core Mathematical Object | Independent Oracles Verified | Soundness & Scope Verdict |
| --- | --- | --- | --- |
| **A. Kissing Atlas (`d=3..16, 24`)** | Exact rational Gegenbauer expansion $f_d(t) = 1 + \sum_{k=1}^m c_k G_k^{(d)}(t)$, $-f_d(t) = C F(t) + R(t)$ ($R \equiv 0$ for `14/15` dims, diag-dom $R$ for $d=3$), sharp $d=8 \implies \tau_8 \le 240$ & $d=24 \implies \tau_{24} \le 196{,}560$ | Python exact rational Sturm + factored-SOS (`0.74s`, `<=18.82 MiB`), C11 `256`-limb `BigInt`/`BigRat`, Lean `KissingDelsarteCert.lean` (`56` public thms; `15/15` bounds matched; Schoenberg PSD sum passed as explicit hypothesis) | **SOUND (`N0` bounds / `N1` dual-basis kernel-checked packaging)** |
| **B1. Bilinear Atlas (`9,513` entries)** | $\langle 4,4,4\rangle \le 47$, $\langle 2,4,4\rangle \le 26$, $\langle 3,3,4\rangle \le 29$, $\langle 3,4,4\rangle \le 39$ over $\mathbb{F}_2$; Strassen $\langle 2,2,2\rangle = 7$ & Laderman $\langle 3,3,3\rangle \le 23$ over $\mathbb{Z}$ | Python exact $\mathbb{F}_2/\mathbb{Z}$ check, C11 bitwise `uint64_t` verifier (`flip_graph_f2.c`), Lean `BilinearMatMulCert.lean` (`29` public thms; carry-free radix-64 `polyEval_digit` proved for `terms.length < 64`) | **SOUND (`N0` known best ranks / `N1` Pure-`Init` carry-free radix-64 proof)** |
| **B2. Farkas Subtree Pruner** | Integer-cleared Farkas certificates ($y \ge 0, A^\top y \ge 0, y^\top b < 0 \implies$ infeasible): `28` certs across `12` instances (`22,014 -> 92` nodes, `239.3x`), `1,000`-LP matched null (`0/1,000` false prunes & forged duals) | Python exact `int` check, C11 `__int128` checker (`farkas_cert_check.c`), Lean `FarkasPrunerCert.lean` (`20` public thms: `farkas_nonneg_sound`, `farkas_general_sound`, `farkas_scale_pos_invariant`, `checkFarkasNonnegBool_sound`) | **SOUND (`N0`/`N1`, exact fail-closed null)** |
| **C. Erdős–Straus Mod-840 & $10^8$ Scan** | Multiplicative closure + `12` parametric identities covering `834/840` (`99.286%`) residues for all $n \ge 2$, leaving Mordell classes `{1,121,169,289,361,529} (mod 840)` + top-5 hardest primes `< 10^8`; `5,761,455` primes (`179,468` open-residue), XOR `886c66e1936ee1b9` | Python receipt + top-5 check, C11 `__uint128_t` scanner (`erdos_straus_scan.c`, `n,x <= 2^31 => prod < 2^126`), Lean `ErdosStrausReductionCert.lean` (`25` public thms; `5/5` hard primes matched) | **SOUND (`N0` classical Mordell/Salez `< 10^17` scope / `N1` Pure-`Init` universal mod-840 proof)** |
| **D. Wave-2 Dry-Run Spec** | `41`-shard, `4`-campaign scaling manifest (`$0` Wave-1 spend, `plan_sha256: 2032cd5ff53c22ec...`) | `dry_run_shard_runner.py --dry-run` (`3`-mode parity, `<= 19.23 MiB` RSS) | **SOUND (`$0` dry-run enforced)** |

---

## 6. Blinded Reviewer Telemetry & Coverage Confirmation

- **Session ID:** `52055b76-16a9-90d9-e61c-ab99c746559e` | **Exit Code:** `0` (`outcome=committed`) | **Wall Time:** `73.2s` (`69.9s` model span across `9` reasoning/assistant turns)
- **Tool Calls:** `39` total (`39/39` `file_system.read_file`, **`0` bash, `0` write, `0` network** — strict read-only isolation confirmed)
- **Files Covered:** `28` unique staged files read directly (`26/29` PR files including all `25/25` newly added files and `.github/workflows/verify-lean.yml`, plus `PR_48_BODY.md` and `PR_48_MODIFIED_DIFF.patch` containing complete diffs of `SHA256SUMS`, `packages/README.md`, and `theorems/README.md` = `100%` PR diff coverage)
- **Cleanup Receipt:** `chmod -R u+w "$HOME/.cache/aletheia-snaps/ground0_pr48_audit" && rm -rf "$HOME/.cache/aletheia-snaps/ground0_pr48_audit" && rmdir "$HOME/.cache/aletheia-snaps"` → verified both snapshot and empty parent directory completely removed (`SNAPSHOT_REMOVED_OK`, `PARENT_DIR_REMOVED_OK`).
