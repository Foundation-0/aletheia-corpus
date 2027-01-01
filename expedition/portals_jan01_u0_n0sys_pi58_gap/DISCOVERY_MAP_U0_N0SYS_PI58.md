# Discovery Map: Savant #8 `U-0` (`Foundation-0/n0sys` P0:7 Reconciliation) & PI #58 (`LPI-492`) Gap Audit + `NSZ2` Streaming Codec

**Date:** 2027-01-01 | **Constraint Compliance:** `NO git push/gh`, `0` Grok, `0` Astra, `SOP-23` hold, `WEIGHTS=0`, `0` floats / `0` bare `assert`s / `0` `ast.Div` across all verification scripts.

---

## Mission 1 — Savant #8 `U-0` (`Foundation-0/n0sys` Security Reconciliation)

### 1.1 Exact Discrepancy Reconstruction (`#1` vs PRs `#2`, `#3`, `#4`)
- **`Foundation-0/n0sys#1` is an Issue** (`Research Tooling Experiments`), **not** a Pull Request. The three open PRs are:
  - **`PR #2` (`8e75f2343f86`, `OPEN`, `base=main`):** `Phase 0 deterministic controls` (`20` files, `CHANGES_REQUESTED` by `zero-aska`).
  - **`PR #3` (`e64a9aa6feb0`, `OPEN`, `base=feat/phase0-deterministic-controls` = `PR #2`):** `Phase 1 deterministic controls and adjudication state hash` (`35` files, 2 commits: vulnerable Commit 1 `9309ba9472a2` + hardened unification Commit 2 `e64a9aa6feb0`).
  - **`PR #4` (`04293a601608`, `OPEN`, `base=main`):** `Ship Phase 0 + Phase 1 hardened R4 package` (`34` files, `CHANGES_REQUESTED` by `zero-aska` because it dropped `n0sys/state.py` / `F8`).
- **Why Savant #8 saw `29/29` green vs `FAIL | P0:7 | P1:7 | P2:5`:**
  1. `AUDIT_N0SYS_PHASE1_VERDICT.md` (**R1**, Dec 31 06:21) audited the **original unpatched** Phase 1 snapshot (`PR #2@8e75f23` + `PR #3@9309ba9`), which genuinely failed 7 P0s and 7 P1s while self-passing `29/29` checks.
  2. Subsequent hardening & blinded audit rounds closed every P0 and P1:
     - **R2** (`AUDIT_ASTRA97_N0SYS_PHASE1_R2_VERDICT.md`, Dec 31 07:10) -> `SOL01` fixes.
     - **R3** (`AUDIT_OPUS82_N0SYS_PHASE1_R3_VERDICT.md`, Dec 31 07:50): `FAIL | P0:1 | P1:4 | P2:10` (transfer conditional refuter `P0-1`, duplicate worklist `P1-1`, etc.) -> `SOL05` fixes.
     - **R4** (`AUDIT_OPUS86_N0SYS_PHASE1_R4_VERDICT.md`, Dec 31 08:14): `PASS_WITH_FIXES | P0:0 | P1:6 | P2:14` -> `SOL06` fixes -> shipped as **`PR #4` (`04293a601608`)** on Dec 31 08:51.
     - **Security Unification (`e64a9aa6feb0`, Jan 1 11:54):** pushed as Commit 2 on **`PR #3`**, porting the complete hardened R4 core (`PR #4`) onto `PR #3` AND hardening `n0sys/state.py` (`F8` live adjudication state hash + transfer state hash).
     - `git diff pr4 pr3` confirms **0** differences in `adjudicate.py`, `runner.py`, `verge_adapter.py`, `schema.py`, `independent_checks.py`, `mutate_phase0.py`, `mutate_phase1.py`, `verify_phase0.py` — `PR #3@e64a9aa` is a strict superset of `PR #4@04293a6` adding hardened `n0sys/state.py` (`108L`) + `graph.py` wrappers (`11L`) + `F8` verifier/mutants (`251L`).

### 1.2 Live Executed 25-Exploit Security Matrix (`run_n0sys_exploit_matrix.py` + R1 Fixture/Prose Probes)

| Probe Category / ID | `PR #2` (`8e75f23`) | `PR #3-c1` (`9309ba9`) | `PR #3-head` (`e64a9aa`) | `PR #4` (`04293a6`) |
| --- | --- | --- | --- | --- |
| `R1 P0-1a` F5 52 weak scores `1/4 -> 3/4` | N/A (Phase 0) | VULN (R1) | **BLOCKED** (`rc=1/1`) | **BLOCKED** (`rc=1/1`) |
| `R1 P0-1b` F7 `N_quarter` `1/4 -> 3/4` | N/A (Phase 0) | VULN (R1) | **BLOCKED** (`rc=1/1`) | **BLOCKED** (`rc=1/1`) |
| `R1 P0-2` F5 empty queries | N/A (Phase 0) | VULN (R1) | **BLOCKED** (`rc=1/1`) | **BLOCKED** (`rc=1/1`) |
| `R1 P0-3` F6 3rd duplicate support edge | N/A (Phase 0) | VULN (R1) | **BLOCKED** (`rc=1/1`) | **BLOCKED** (`rc=1/1`) |
| `R1 P0-4` Prose gate `**20**/72 -> **19**/72` | N/A (Phase 0) | VULN (R1) | **BLOCKED** (`REVIEWED_REPORT_SHA256`) | **BLOCKED** (`REVIEWED_REPORT_SHA256`) |
| `R1 P0-5` Counteredge (`B retracts A, C refutes B`) | OK (`abstain`) | OK (`abstain`) | **BLOCKED** (`abstain`) | **BLOCKED** (`abstain`) |
| `R1 P0-6a` Rejected `forged_bad_ray` as sole support | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (`rejected`) | **BLOCKED** (`rejected`) |
| `R1 P0-6b` `numerical_observation` as sole support | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (write reject) | **BLOCKED** (write reject) |
| `R1 P0-6c` Unproven `claimed` node as sole support | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (`rejected`) | **BLOCKED** (`rejected`) |
| `R1 P0-6d` Proven node `depends_on` unproven claim | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (`rejected`) | **BLOCKED** (`rejected`) |
| `R1 P0-7` Valid `9/2` cert on false `4/1` statement | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (`rejected`) | **BLOCKED** (`rejected`) |
| `R1 P1-3` Countered refuter masks uncontested refuter | **VULN** (`abstain`) | **VULN** (`abstain`) | **BLOCKED** (`refuted`) | **BLOCKED** (`refuted`) |
| `R1 P1-4a` Unmet `assumptions_required` on `supports` | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (write reject) | **BLOCKED** (write reject) |
| `R1 P1-4b` Cross-domain `supports` promotion | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (write reject) | **BLOCKED** (write reject) |
| `R1 P1-5` Circular proof ancestry via promotion | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (`proof_cycle`) | **BLOCKED** (`proof_cycle`) |
| `R1 P1-6a` Verifier `TypeError` retry bypass | **VULN** (`calls=2`) | **VULN** (`calls=2`) | **BLOCKED** (`calls=1`) | **BLOCKED** (`calls=1`) |
| `R1 P1-6b` Callback mutates cert during query | **VULN** (`integ=False`) | **VULN** (`integ=False`) | **BLOCKED** (`integ=True`) | **BLOCKED** (`integ=True`) |
| `R3 P0-1` Transfer conditional refuter in dst context | OK (`refuted`) | OK (`refuted`) | **BLOCKED** (`refuted`) | **BLOCKED** (`refuted`) |
| `R3 P1-1` Duplicate worklist false `refuted` | OK (`abstain`) | OK (`abstain`) | **BLOCKED** (`abstain`) | **BLOCKED** (`abstain`) |
| `R4 P1-1a` Attacker's own withdrawn proof ignored | **VULN** (`refuted`) | **VULN** (`refuted`) | **BLOCKED** (`abstain`) | **BLOCKED** (`abstain`) |
| `R4 P1-1b` Withdrawn counter-attacker masks refuter | **VULN** (`abstain`) | **VULN** (`abstain`) | **BLOCKED** (`refuted`) | **BLOCKED** (`refuted`) |
| `R4 P1-2` Twin claim re-record hides refutation | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (`refuted`) | **BLOCKED** (`refuted`) |
| `R4 P1-3` Runner `verify_certificate` on unbound `1=0` | **VULN** (`verified`) | **VULN** (`verified`) | **BLOCKED** (`abstain_unbound`) | **BLOCKED** (`abstain_unbound`) |
| `R4 P1-4` `OrderedDict` payload bricks graph | OK (`accepted`) | OK (`accepted`) | **BLOCKED** (write reject) | **BLOCKED** (write reject) |
| `F8` Live state hash (unrelated hit + twin + atk withdraw) | **VULN** (absent) | **VULN** (`twin/atk=F`) | **BLOCKED** (`3/3 True`) | **VULN** (absent) |
| **Runtime + F8 Total (`20` probes)** | **`4/20` (16 VULN!)** | **`4/20` (16 VULN!)** | **`20/20` (0 VULN)** | **`19/20` (no F8)** |

- **Live `run_r4.py --check --jobs 4` on `PR #3-head` (`e64a9aa6feb0`):** **PASS** (`CHECK sums_entries=34 problems=0 ok=true`, `fresh_gates_ok=true`, `receipt_hash=4fd21b3cf3b08dac42e4d1f714de51d6f5098db33eef5abe1570684dd708a512`).
- **Staged Patch-Branch Gate:** **`0` unpatched P0s remain on `PR #3-head` (`e64a9aa6feb0`)** -> **NO new security patch branch staged.**

### 1.3 Verified Hold / Merge Matrix & Residual Non-P0 Landing Hazards
| PR | Head SHA | Base | Security Verdict | Action |
| --- | --- | --- | --- | --- |
| **`#2`** | `8e75f2343f86` | `main` | **CRITICAL FAIL (`16/20` VULN, live P0s)** | **HARD HOLD / CLOSE** — NEVER merge standalone! |
| **`#4`** | `04293a601608` | `main` | `P0:0` (`19/20`), **missing `n0sys/state.py` (`F8`)** | **HOLD / CLOSE** — superseded by `PR #3@e64a9aa`. |
| **`#3`** | `e64a9aa6feb0` | `#2` (`feat/phase0-...`) | **`25/25` BLOCKED (`P0:0`, `P1:0`), R4 PASS** | **PRIMARY MERGE CANDIDATE — WITH 2 HYGIENE STEPS BELOW:** |

1. **Git Base / Bisect Hazard:** `PR #3` still targets `feat/phase0-deterministic-controls` (`PR #2`) with vulnerable ancestors `8e75f23` and `9309ba9`. Retarget `PR #3`'s base to `main` and **squash-merge** (never merge `#2` first, and never preserve the two broken intermediate commits on `main`).
2. **Residual P2 Doc-Precision Item (`zero-aska` inline comment carried from `PR #4` into `PR #3@e64a9aa`):** `PHASE1_REPORT.md:9` says only F5–F7 depend on harness-allowlisted synthetic witnesses. Our live test confirmed `F1::q_T_proven`, `F1::q_T_cond2_proven`, `F3::q_X_proven`, and `F3::q_Y_proven` **also** return `rejected_unsupported_promotion` on stock `EvidenceGraph` (only `F4` verifies without allowlisted witnesses). One optional P2 prose+seal refresh in `PHASE1_REPORT.md` / `run_r4.py` / `SHA256SUMS.txt` clears `zero-aska`'s last remaining comment before re-review.

---

## Mission 2 — PI #58 (`LPI-492`) Unfinished Priorities Gap Audit

### 2.1 Part (a): Quaternion RNS-Tensor-Core `H(Z)/(p) ~= M_2(F_p)` (`53/53` odd primes `p <= 251`, `2.0x` vs Gaussian `1.72x`)
- **Step-0 Anti-Dupe Inventory (`epistemic_rag.sqlite` + `Moissanite-Labs/kernels#123..#135` + `Foundation-0/math0#647,#652`):**
  - **`kernels#126` (`MERGED`):** `certified_rns_schur/quat_m2_rns.py` — exact `H(Z)/(p) ~= M_2(F_p)` over all `53/53` odd primes `p <= 251`, `8 N^3` vs `16 N^3` (`2/1` MAC collapse), Ozaki schedules & aligned CRT-180.
  - **`kernels#127` (`MERGED`):** `studies/silicon-nt-rns-sm86/` — exact channel comparison across Gaussian (`20` split + `6` inert = `58` ch vs `100` naive = **`50/29` = `1.7241x`**), Eisenstein (`57` ch = `100/57`), Hurwitz `O_{D4}` / `Cl(2,0)` (`53/53` odd primes, **`2/1`**), `Cl(1,3)` (`4/1`), `Cl(0,6)` (`8/1`), Coxeter `O_{E8}` mod `256` (`2/1`) + SM_86 INT8 receipt.
  - **`math0#647` (`MERGED`):** `studies/algebraic-order-rns-silicon/AlgebraicOrderRns.lean` (`144` Lean 4 theorems on split maps & cost arithmetic).
  - **`math0#652` (`MERGED`):** `studies/mixed-radix-zorn-crt/MixedRadixZornCrt.lean` (mixed-radix Zorn octonion CRT + RNS verifiers).
  - **`kernels#131` (`OPEN`, `CHANGES_REQUESTED` by `zero-aska` at `88706d8`):** `studies/quat-rns-e8-fused-kernels/` — register-fused Triton SM_86 Quaternion RNS kernels (`5.17x` matched unfused speedup at `N=1024`) + `QuatRnsE8FusedCore.lean`.
  - **Local `SOP-23` scratch (`grok_buckmaster_upstream_lab/rns_stage13_pr/`):** Stage-13 `21`-GEMM symmetric Ozaki regression guards (`READY_TO_SHIP` upstream draft, held under `SOP-23`).
- **Independent Exact Verification (`probe_u0_n0sys_pi58.py`):**
  - Verified all `53/53` odd primes `p <= 251` (`24` split `p == 1 mod 4`, `29` inert `p == 3 mod 4`), explicit Lagrange witnesses `x^2 + y^2 == -1 (mod p)`, `159/159` exact isomorphism + inverse round-trip checks, `334`-bit product capacity, `2/1` quaternion collapse vs `50/29` Gaussian 180-bit ratio, and `K_BLOCK_MAX = 131056` (`K_quat_max = 65528`) signed int32 guard.
- **Exact Remaining Gap for PI #58(a):** Not an unbuilt study — **fix the 6 `zero-aska` blockers on open `Moissanite-Labs/kernels#131`** so `#131` can merge:
  1. Fix stated 9-channel modulus product: exact product `157*169*173*181*193*197*229*233*241 = 406,202,896,723,814,128,133` (`69` bits, `~2^68.46`), **not** `541,341,252,713,864,458,509` (confirmed independently in `probe_u0_n0sys_pi58.py`).
  2. Enforce input range guard on the public `int32 -> int64` kernel (unbounded `int32` silently overflows `int64`: `4*(2^31-1)^2 = 18,446,744,056,529,682,436 > 2^63-1` at `N=1`).
  3. Ship benchmark harness, baselines, input distributions, and matched comparator framing (`9-ch unfused` `41.841 -> 8.088 ms` = `5.17x`, distinct from `School16 FP64`).
  4. Tighten `QuatRnsE8FusedCore.lean` `null240_exchange_monotonicity` docstring/statement and `verify_quat_rns_e8_fused.py` trial count (`5` exhaustive vs `40` reported).
  5. Fix warp-shuffle active mask divergence in `e8_warp_fused.cu:285` for non-multiple `B`.

### 2.2 Part (b): `U-1` Buckmaster Navier-Stokes Certificate Streaming Compression Codec
- **Step-0 Anti-Dupe Inventory:**
  - **`Foundation-0/math0#651` (`MERGED`):** ALREADY shipped `studies/ns-cert-streaming-codec/` (`ns_cert_codec_cli.py` `NSZ1`, `ns_cert_stream.py` HTTP 206 PAX walker, `tree_stack_planner.py`, `mech_a_oracle.py`, `cert_leaves.json`, and `header_index.ndjson.gz` covering `7,643` real tar headers / `141.45 GB` in `151.5 KB`).
  - **Local `SOP-23` scratch (`grok_buckmaster_upstream_lab/ns_cert_stream_pkg/mech_a_j_relaxation.patch`):** `git apply --check` clean patch on `tristanbuckmaster/navier-stokes@04d6f97` (held under `SOP-23`).
- **Epistemic Calibration (`UNLOCK_U1_CERTIFICATE_COMPRESSION.md` & `stream_ns_cert_codec.py`):**
  - The naive `1.363 TB -> 10–30 GB` exterior-pruning claim is **falsified** on the published certificate: `1,182/2,548` (`46.39%`) of cells are strict exterior (`|y| > 165`, `H0 = 40960`), **but** `1,155/1,182` carry `0` ports; only `567/75,799` (**`0.75%`**) of port files are strict exterior vs `75,022/75,799` (**`98.97%`**) interior (`1.54x` lossless `lzma-6` on interior ports vs `5.28x–8.86x` on models/holds and `474.72x` on bool masks).
  - The **proved accessibility unlocks** are: (i) HTTP 206 single-member streaming (`41.3 MB` total header budget vs `1.363 TB`), (ii) heavy-child post-order port stack (`125` live slots vs `75,799`, `606.4x` open-file reduction), and (iii) post-order elimination-tree peak memory `P(T) = max_v (W(v) + sum_{a < v} W(a))` (`fork=17` vs `23` all-live; `path3=12 != 9`; `B_sum = 287,233,324,560 B`, `80 TB / B_sum = 1000000000000/3590416557`).
- **Two Real Architectural Gaps Found in `math0#651` (`NSZ1`) & Solved in `stream_ns_cert_codec.py` (`NSZ2`):**
  1. **True O(1)-RAM Streaming Encode (`NSZ1` RAM Buffering Bug):** `math0#651`'s `NSZ1` places the variable-length JSON manifest at byte 0, forcing `encode_file()` to append every compressed frame into an in-RAM list `comp_frames` (OOM risk on `8.71 GB` `hold_splines.npz` or `195 GB` parts on a `< 4 GB` laptop). Our **`NSZ2`** format writes a fixed 8-byte header (`NSZ2`), streams compressed frames directly to disk (`peak_live_frames_in_ram = 1`), and writes the canonical manifest + per-frame byte offsets + 8-byte reverse-magic footer (`2ZSN`) at EOF.
  2. **Random-Access Single-Range Decode with Cryptographic Inclusion Proofs:** `NSZ2`'s `decode_range(offset, length)` seeks to EOF, reads only the trailer manifest and the exact overlapping frames (`<= 5/13` frames per synthetic member), and verifies RFC-6962 domain-separated binary **Merkle inclusion proofs** (`O(log F)` hashes) for every touched frame without reading or decompressing untouched frames.
  3. **Remaining Non-Code Gap:** Completing the remaining `73,027` tar headers (`80,670 - 7,643`: bands `006+`, `210` straddle ports, `567` ext ports, `968` `orbit/fields/`) via incremental `ns_cert_stream.py` range walks (~`37 MB` headers, `WEIGHTS=0`).

---

## Artifacts & R4 3/3 Verification Seals

All scripts use pure Python stdlib with **0** bare `assert`s, **0** floats/complex literals, **0** `ast.Div` (`/`), **0** `__pycache__`, and **byte-identical stdout** across `-I -B`, `-I -O -B`, and `-I -B -W error`:

| File | SHA-256 (12-hex) | AST (`assert/float/Div`) | R4 3/3 Stdout SHA-256 (12-hex) | Result |
| --- | --- | --- | --- | --- |
| `stream_ns_cert_codec.py` | `1855a4c42a00` | `0 / 0 / 0` | `32c60a9bbac4` (`3/3` identical, RC=0) | `PASS` (`3` codecs, `4/4` range Merkle, `6/6` traps) |
| `run_n0sys_exploit_matrix.py` | `059eb574e9a3` | `0 / 0 / 0` | invoked by `probe_u0_n0sys_pi58.py` | `PASS` (`20`-exploit isolated matrix) |
| `probe_u0_n0sys_pi58.py` | `77a2ad2d58ab` | `0 / 0 / 0` | `e4a7e9ebdb1e` (`3/3` identical, RC=0) | `PASS` (`U-0` + `PI #58(a)` + `PI #58(b)`) |
