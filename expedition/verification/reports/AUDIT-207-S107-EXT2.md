# AUDIT-207-S107-EXT2 — Independent Cross-Family Audit of Completed `Track S107` (`H7a`, `H7c`, `H7b`, `111/111` GPU Runs)

- **Report ID:** `AUDIT-207-S107-EXT2`
- **Date:** 2026-11-25
- **Target:** `track-s107-hypersphere-transformer/` (`12` deliverables) audited against immutable protocols `notes/sphere_pi_forces_2026_11_25/PREREG_S107_NATIVE_HYPERSPHERE_TRANSFORMER.md` and `PREREG_S107_S108_AMENDMENT1_COUNCIL_HARDENING.md`
- **External Collaborator Provenance:** xAI Grok 4.7 Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a2139b-2b0f-7d23-9eb8-e598a3861bc6`, resumed cleanly after `--max-turns 14`, strict read-only CPU-only `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, zero GPU touch, zero model/CLI identity in prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`0` blocking defects; `6` precision/provenance/observation nits) — All `12/12` frozen SHA-256 digests unchanged pre & post (`0` weights, `0` `__pycache__`, `0` bare `assert`s, `0` `/home/` leaks), CPU preflight **`9/9 PASS ×3 -I`** (`fc493a4f4beaf24707052d099c5bef46109194e580428fd851622490662ed0c1` bit-identical), `3/3` Zone-B `mlos` receipts **`clean_hardware_run=true, anomalies=[]`**, and independent paired-seed recomputation from raw per-run JSON records confirms **`H7a FALSIFIED`**, **`H7c PARTIAL`**, and **`H7b PARTIAL`**.

---

## 1. Frozen `12/12` File SHA-256 Inventory, Hygiene & CPU Pre-Flight (`Pre == Post`) — `PASS`

- **Directory Hygiene (`Pre == Post`):** `12` regular files, `0` weight files (`.pt/.pth/.safetensors/.ckpt/.bin`), `0` `__pycache__` directories, `0` bare `assert`s, `0` `/home/` leaks across `*.py`, `*.md`, `*.json`.
- **`aletheia audit-check --strict-ancestors --safety-scan`:** System `python3` exits `0` (`files_scanned=12, bare_assert_count=0, leak_count=0, pycache_count=0, safety_findings_count=0`); venv Python with `--scripts s107_cpu_preflight.py` exits `0` (`r4_scripts_checked=1, r4_scripts_passed=1`). *(Note: `--scripts` via system `python3` without `torch` fails R4 cleanly `rc=1`.)*
- **3-Mode CPU Pre-Flight (`aletheia-gpu` venv `CUDA_VISIBLE_DEVICES=""` on `s107_cpu_preflight.py --json`):**
  - `-I -B`, `-I -O -B`, `-I -B -W error`: **`rc=0 ×3`, `9/9` gates `PASS`**, canonical `payload_sha256` bit-identical across all 3 modes: **`fc493a4f4beaf24707052d099c5bef46109194e580428fd851622490662ed0c1`** (matching `s107_cpu_preflight_receipt.json`).

| File | SHA-256 (`Pre == Post`) |
|---|---|
| `h7a_gpu_results.json` | `561572d9ace9df3cf76c1ba6e2a52b62809c6c9df2698fdd18e7904c5f4bede6` |
| `h7b_gpu_results.json` | `0775dd1c4bf14311f84714f1681a0944fb9775fefe1d2e3c80c5d78f54e606d5` |
| `h7c_gpu_results.json` | `81f00fd481a5c146b02568d1da3124cb0c60f77fe2b2f545940200c505a38bd9` |
| `mlos_zone_b_h7a.json` | `f246750c415f2a30672f745928a2f3f84a56f4599d9b71f46f57ddf6d677948e` |
| `mlos_zone_b_h7b.json` | `a9aeecbf9b4e71dea5f188a236ec8974021d56099c259bb9519df94dfbeaa556` |
| `mlos_zone_b_h7c.json` | `7ec656018d8458a530fa211aa32e83f9ec5b6928caa384192775d03f2bf7968b` |
| `s107_models.py` | `0ab571df1b581c3a92adc9de2b51a0d9758d7a39a62599d9196c6bd4f5ba07f8` |
| `s107_train_eval.py` | `75037d497bfc9b67d6de67a96ef8002ce47cdff497be1bae76bf4baba4be83ea` |
| `s107_cpu_preflight.py` | `c6524a0238b9dd427e55b5bae7547c75b00aba51a8d971bfe03d9732b4a32571` |
| `s107_cpu_preflight_receipt.json` | `127f347919e7a6595b26af076413012a7f0ac300f8c465c0c3e3a1ff1939c949` |
| `REPORT_S107_GPU_EVAL.md` | `9c3327eb626d5589ed51026c73d6ed37fda1d6d9efbb436c0498fe482e7ff8b4` |
| `PREFLIGHT_REPORT.md` | `2f19645fa90ab940a2b1ff0c9b26bf337afaca5132b58dea0bb8beb3dd135d34` |

---

## 2. Implementation, Zone-B Telemetry & Iso-Parity Audit — `PASS`

- **Zone-B Hardware Receipts (`3/3` Clean):** `mlos_zone_b_h7{a,b,c}.json` all report `clean_hardware_run=true`, `anomalies=[]`. Run counts match `111/111`: `H7a` `30` LM, `H7c` `18` LM + `18` bracket probes, `H7b` `15` LM + `30` $S_3$/$A_5$ probes.
- **Causality, Dataset Split & Metrics (`s107_models.py` / `s107_train_eval.py`):**
  - Causal attention uses `scaled_dot_product_attention(..., is_causal=True)`. The $SU(2)$ Hillis–Steele scan computes an inclusive prefix, so $U(t)$ depends strictly on tokens $\le t$ and $U(s)^{-1} U(t)$ forms the open interval product (`su2_exp` uses $\theta = \sqrt{\|\omega\|^2 + \varepsilon^2}$).
  - Train and eval byte streams are disjoint (WikiText-2 `val` vs `test`; Python/JSON partitioned deterministically by filename SHA-256 byte threshold `204`, excluding `track-s107`); `0` overlap.
  - BPB uses `fp32` `log_softmax`, excludes `BOS (256)` and `PAD`, averages over UTF-8 byte targets `0..255` (`utf8_bytes=scored_tokens=32768` per `H7a` LM record); PTQ `KL(p_fp || p_q)` leaves embedding table unquantized.
  - Hopf clock acts on `core_out` prior to SLERP residual (`alpha` sigmoid-clamped $< 0.45\pi$; `safe_slerp_step` returns zero vector on exact antipode with finite grads); `measure_m1_h1_loop_drift` computes $\rho$ from FP hidden-step ratios, $G_3(\rho) = 1+\rho+\rho^2$, and $\Delta_r / \Delta_1$ from core-only PTQ states at `r_eval=3`.
- **Iso-Parameter / Iso-FLOP Parity (`<= 0.21%` Params / `<= 1.33%` FLOPs):**
  - `H7a`: max non-embedding gap **`0.1631%`** (`14,900,737` vs `14,876,480`), FLOP gap **`0.0000%`**.
  - `H7b`: max gap vs `RoPE-2D-nGPT` **`0.1628%`** params, **`0.8739%`** FLOPs (`SU2`).
  - `H7c`: looped params within **`0.2023%`** of `Unlooped-8L` (`6,328,576`); `FlatLoop` matches `Unlooped-16L` FLOPs exactly; `Hopf` **`+0.0156%`** FLOPs (`29,628,928` vs `29,624,320`); `RandRotClock` **`+1.3273%`** (`30,017,536`). All satisfy the locked $\le 0.5\%$ param and amended $\pm 5\%$ FLOP tolerances.

---

## 3. Independent Raw-JSON Paired-Seed Recomputation (`[42, 137, 2026]`) — `PASS`

- **`H7a` (`h7a_gpu_results.json`) — `FALSIFIED`:** Exact means (`Cyl-Std 2.533602 ± 0.046497`, KL `0.01655546 ± 0.00062976`), `%` deltas, and z-scores match `REPORT_S107_GPU_EVAL.md`: `0/4` `BPB` ($\le -1.5\%, z \le -2$) and `0/4` `3-bit KL` ($\le -15\%, z \le -2$) gates pass against both `Cyl` and matching `Permuted` nulls (`S3-Eq-Std` vs `Cyl-Std`: `+3.400% z=+2.611`, vs `Perm-Eq-Std`: `+1.673% z=+3.204`; `S3-Eq-nGPT` vs `Cyl-nGPT`: `-1.024% z=-1.531`, vs `Perm-Eq-nGPT`: `-0.571% z=-1.077`).
- **`H7c` (`h7c_gpu_results.json`) — `PARTIAL`:** `HopfLoop` (`R=3` BPB `2.662148 ± 0.010198`) beats `FlatLoop-Std` (`2.810920`, **`-5.293% z=-4.651`**), `SphereLoop-NoClock` (`2.939655`, **`-9.440% z=-42.458`**), and `Unlooped-16L` (`3.043516`, **`-12.531% z=-14.442`**), while `RandRotClock` (`2.637838`, `-10.267% z=-39.448` vs `NoClock`) beats `HopfLoop` (`Hopf` vs `RandRot`: `+0.922% z=+1.863`). `R=6` `HopfLoop` fails sharply (`8.069941` vs `FlatLoop` `3.350561`, `+140.85% z=+42.55`; bracket acc `85.65% / 60.57% / 21.07% / 52.26%` across `R=3/4/6/8` vs `FlatLoop` `76.06% -> 75.79%`). `Δ3/Δ1` means exceed `2.0` on all looped arms (`Hopf 3.066 / 3.095, ρ=1.673`; `RandRot 2.202 / 2.245, ρ=1.008`; `NoClock 2.916 / 2.882, ρ=0.963`; `Flat 3.580 / 3.568, ρ=1.257`), offering no `M1-H1` gain over `NoClock` (`+7.38%` 3-bit).
- **`H7b` (`h7b_gpu_results.json`) — `PARTIAL`:** `SU2-Holonomy-Scan-nGPT` at **`T=2048`** (`2.746249`) beats `RoPE-2D-nGPT` (**`-7.372% z=-13.318`**), `Block4-RandOrtho` (**`-8.132% z=-18.168`**), `RoPE-2D-Std` (**`-15.378% z=-12.300`**), and `LieRE-4D` (`N0`, **`-4.927% z=-3.908`**), while trailing slightly at `T=512` (`+1.215% z=+1.276` vs `RoPE-2D-nGPT`) and tying at `T=1024` (`-0.029% z=-0.042`). `3-bit PTQ KL` increases vs all 4 comparators (`+35.40%` to `+53.02%`). Recomputed `S3` ID means (`21.90 / 22.22 / 21.96 / 22.22 / 22.01%`, chance `16.67%`) and `A5` means (`RoPE-Std` `4.441% / 2.497%`, all four `nGPT` arms `4.23% / 2.47%`, chance `1.667%`) confirm zero group-tracking lift.

---

## 4. Non-Blocking Nits (`0` Defects)

1. **Corpus Header Scope (`REPORT_S107_GPU_EVAL.md`):** Header cites `H7a`'s corpus digest only (`43a81400291ee8fe...` `2,568,794` B / `ee88d7b3f67b5676...` `1,690,185` B), whereas `H7b` & `H7c` share train `ea2f47fad9c28635...` (`2,590,339` B) & eval `10024fe40bd4d1b2...` (`Python` `302,743` B vs `273,445` B; WikiText & JSON identical; all arms within each track share one deterministic stream). Also notes `32,768` bytes scored per LM run.
2. **Coincident `A5` Columns on All 4 `nGPT` Arms:** Across seeds `[42, 137, 2026]`, all four `nGPT` arms (`RoPE-2D-nGPT`, `LieRE-4D`, `Block4-RandOrtho`, `SU2-Holonomy-Scan`) record identical 6-decimal `A5` accuracy arrays (ID `[0.043746, 0.044075, 0.039122]`, OOD `[0.024799, 0.024187, 0.024990]`), whereas `S3` varies cleanly across arms — meaning the 4 `A5` `nGPT` rows are not independent measurements (though all sit near `1.667%` chance as reported).
3. **`H7c` Label Conservative vs Locked OR-Gate:** `R=3` BPB fires alone against both `FlatLoop` & `NoClock`, which under the raw locked OR-clause would read `CONFIRMED`; `REPORT_S107_GPU_EVAL.md` adopts a stricter **`PARTIAL`** verdict reflecting the `RandRotClock` non-specificity dissection plus failed `R=6` & `M1-H1` gates.
4. **Module Docstring & Clock / `M1-H1` / Timing Precision Notes:** `s107_train_eval.py` docstring mentions a literal scorecard function while grading is summarized directly in `REPORT_S107_GPU_EVAL.md`; `phi_5 = 10*pi/11 = 163.636 deg` (`cos = -0.959493`) is a near-antipode (`16.4 deg` short of exact `pi`); `M1-H1` `rho` reflects FP activation-step ratio (`G_3` 3-term hard-coded, so `3`-bit and `4`-bit share identical `rho`); recomputed `SU2` eager wall-clock ratio vs `RoPE-2D-nGPT` is `276.551 / 70.684 = 3.912x` (vs printed `3.89x`).

---

## 5. Staging Delta Sign-Off (`AUDIT-207-STAGE-EXT` on `publish/aletheia-s107-hypersphere-transformer @ 0da35e4c13cd`) — **`VERIFIED`** (`0` Defects)

- **Provenance (`AUDIT-207-STAGE-EXT`):** Zhipu GLM 5.3 Flash (`zai-glm-5-3-flash`, Mistral Vibe CLI `vibe 3.1.4`, session `74679b56-fc7b-36cd-2615-40e9713b8dac`, raw journal stdout cross-checked), strict read-only CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), zero GPU touch, zero-model-pollution clean-room prompt per `SOP-11`.
- **Git, Hygiene & `12/12` Source Bit-Parity (`PASS`):** `git status --short` empty pre & post (`0` `__pycache__`), `HEAD == 0da35e4c13cd6b76d14314aa22b2077ffc6d678d` (`parent == origin/main @ 61b9d4b2d2a2`), `DCO=1` (`Signed-off-by`), strictly `18` additive files (`+8,982/-0`) under `evidence/track-s107-hypersphere-transformer/`. **`0` weight files, `0` `/home/` leaks, `0` `AUDIT-*` tags, `0` bare `assert`s.** All `12/12` source-track files match bit-identically (`9` flat-mapped + `3` in `gpu_harnesses/{s107_cpu_preflight,s107_models,s107_train_eval}.py` `cmp`-identical to source flat files).
- **Doc Nits & Precision Updates Confirmed (`PASS`):** `REPORT_S107_GPU_EVAL.md` cleanly closes `D1` (`H7a` `43a81400…`/`ee88d7b3…` Python `273,445` B vs `H7b/c` `ea2f47fa…`/`10024fe4…` Python `302,743` B + `100%` intra-track parity), `PREFLIGHT_REPORT.md` closes `D2` (`fc493a4f…`, `OOD 65..192`), exact `3.913x` H7b ratio, Haar $O(d)$ `sphere_randrot`, and conservative `H7c PARTIAL` rationale present.
- **System Pure-Stdlib CI (`/usr/bin/python3`) & Mergeability (`PASS`):** `41/41` `evidence/*/*_certificate.json` discovery contract intact (`[ "${#audits[@]}" -eq 1 ]`); `s107_hypersphere_audit.py --check s107_hypersphere_certificate.json` **`RC=0`** (`OK … runs=111 H7a=FALSIFIED H7c=PARTIAL H7b=PARTIAL cert_sha256=979bcd3b…`); `test_s107_hypersphere_audit_r5.py` **`8/8 OK ×3, RC=0 ×3`** across `-I -B`, `-I -O -B`, `-I -B -W error`; **`tests/run_all.py -I -B` `RC=0` (`173/173`, `bare_asserts=0`)**; `twin-check` `unknown=0` (with 2 repo-level `cave` DRIFT flags outside delta scope); `audit-check --strict-ancestors --safety-scan --scripts …` **`RC=0`** (`unknown=0, path=0, symlink=0`); `git merge-tree --write-tree HEAD origin/main` = **`RC=0`** (`93cecd25…`).

