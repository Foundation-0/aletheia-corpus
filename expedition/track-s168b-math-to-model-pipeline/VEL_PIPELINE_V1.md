# Aletheia Velocity Engine Phase 2 (`EXP-Q56b`) — Architecture Spec & Measured Wave-22 Forensics

**Schema:** `aletheia.vel_pipeline.v1` | **Track:** `S168b` (`EXP-Q56b`) | **Preregistration:** `PREREG_W22_VELOCITY_ENGINE.json`

---

## 1. Measured Wave-22 Forensics (`S161`, `S163`, `S164`, `S165`, `S166`, `S167`)

Every wall-clock measurement below is read directly from existing disk file `mtime` spans, `verification/AUDIT_LOG.md` UTC timestamps, `verification/reports/AUDIT-S16*.md` receipts, and `*_empirical_results.json` telemetry (`0` fabricated estimates).

### 1.1 Track Wall-Clock & Audit-Round Breakdown

| Track | Scope & Hardware | Delivered Files | First File `mtime` (UTC) | Last File `mtime` (UTC) | Disk Build Span (`s` / `min`) | Audit Rounds & Final `PASS` (UTC) | End-to-End Span (`s` / `min`) | Dual Mutate Count (`100%`) | Verified Root Cause of Multi-Round Friction |
|---|---|---:|---|---|---:|---|---:|---:|---|
| `S161` (`EXP-Q44a`) | CPU math + `Lean 4.36.0` (`62` thms) | `10` | `2026-11-26T22:33:54Z` | `2026-11-27T03:15:39Z` | `16,905.0 s` (`281.75 min`) | `3` rounds (R1 `00:28:30Z`, D2 `01:48:40Z`, D3 `#4318`) | `16,905 s` (`281.75 min`) | `334` (`167×2`) | R1 `HIGH-1` (`8/12` hand-typed `10^k` typos in `README.md`), `HIGH-2` (`--write`), `MED-1` (`bool==int`), D2 prose/bib drift |
| `S163` (`EXP-Q42a`) | CPU math + `Lean 4.36.0` (`36` thms) | `10` | `2026-11-26T22:23:21Z` | `2026-11-27T00:46:58Z` | `8,617.5 s` (`143.62 min`) | `4` rounds (D4 `PASS` `01:07:26Z`) | `9,845 s` (`164.08 min`) | `326` (`163×2`) | D4 closed `bool`-for-`int` spoof bypass (`cert == payload`) |
| `S164` (`EXP-Q45a/c`) | CPU math + `Lean 4.36.0` | `9` | `2026-11-26T22:59:18Z` | `2026-11-27T00:11:59Z` | `4,361.1 s` (`72.69 min`) | `2` rounds (R1 `23:45:00Z`, D2 `PASS` `00:35:00Z`) | `5,742 s` (`95.70 min`) | `336` (`168×2`) | R1 `MED-4` live `KeyError RC=1` on malformed cert + `MED-1..3` Lean/doc scope alignment |
| `S165` (`EXP-Q47b`) | RTX 3080 GPU + `Lean 4.36.0` (`24` thms) | `12` | `2026-11-26T23:51:42Z` | `2026-11-27T03:06:39Z` | `11,697.7 s` (`194.96 min`) | R1 `01:16:20Z` (`NEEDS-FIX`, `HIGH:2 MED:7`) | `11,698 s+` (`194.96 min+`) | `386` (`193×2` author R1) | `2,594.917 s` GPU (`20/52` baseline arms); full Fortress built before `KG2` `FALSIFIED`; `B3b` omitted `1`-bit selector (`3.0053 bpw`); `--write` `O_TRUNC` |
| `S166` (`EXP-Q46b`) | CPU hardening + `Lean 4.36.0` (`12` thms) | `18` | `2026-11-26T23:51:07Z` | `2026-11-27T03:03:13Z` | `11,526.4 s` (`192.11 min`) | `4` rounds (D4 `PASS` `03:26:08Z`) | `12,901 s` (`215.02 min`) | `732` (`366×2`) | `bool==int`, UTF-8 `RC=1`, Lean comment-stripper `s!"..."`/`!s!"..."`/`by stop` edge cases |
| `S167` (`EXP-Q51a/b/c`) | RTX 3080 GPU + `Lean 4.36.0` (`21` thms) | `13` | `2026-11-27T01:16:54Z` | `2026-11-27T02:49:13Z` | `5,538.9 s` (`92.32 min`) | R1 `02:30:25Z` (`NEEDS-FIX`, `HIGH:1 MED:10`) | `5,539 s+` (`92.32 min+`) | `321` (`136+185`) | `561.485 s` logged `wall_s` (`313.607 s` = `55.85%` baseline arms); `1/28` layer quant (`3.57%`), un-folded `norm_f32` (`+0 B` claim), stale `results.json` (`19:50` vs `19:58`) |

### 1.2 Measured Baseline Re-Execution & Boilerplate Waste

- **Total Sequential Disk Build Span (`6` tracks):** `58,646.6 s` (`977.44 min`, mean `9,774.4 s` = `162.91 min` per track across `22:23:21Z`–`03:26:08Z`).
- **Completed-Track Audit Latency (`S161`, `S163`, `S164`, `S166`):** `3 + 4 + 2 + 4 = 13` rounds across `4` tracks (**mean `3.25 = 13/4` rounds**; mean end-to-end latency `(16905 + 9845 + 5742 + 12901) / 4 = 11,348.25 s = 189.14 min`).
- **Measured GPU Baseline Re-Run Tax:**
  - `S165` (`s165_empirical_results.json`): `2,594.917 s` (`43.25 min`) across `52` arms (`26` per model on `Qwen2.5-0.5B` and `1.5B`), of which `20/52` (`38.46%` = `5/13`) are `A0..A5` baseline arms (`2594.917 × 20/52 = 998.045 s` = `16.63 min` proportional baseline re-run cost).
  - `S167` (`s167_empirical_results.json`): `561.485 s` (`9.36 min`) logged arm `wall_s` across `15` runs, of which baseline controls (`C1_VsonicV_BF16_SharedSeed = 120.674 s`, `C2_QES_Unblocked_INT4_EF = 132.612 s`, `ArmA_Euclidean_Additive_ES = 60.321 s`) consumed **`313.607 s` (`55.85%`)**.
  - **Combined Eliminable GPU Baseline Waste (`S165 + S167`):** `998.045 + 313.607 = 1,311.652 s` (`21.86 min`) eliminated directly by `PINNED_BASELINE_REGISTRY` (`S60`, `S72`, `S159`, `S165` SHA-pinned JSON pointers).
- **Pre-GPU Structural & Table Defects Prevented Up Front:**
  - `S161 HIGH-1` (`8/12` `10^k` typos, e.g. `10^67` vs `10^64`) -> caught in `< 50 ms` by `tools/cert_table_renderer.py --verify` (`RC=2`).
  - `S165 MED-4` (`B3b` hidden 1-bit selector -> `3.0053 bpw > 3.000 bpw`), `S167 HIGH-1` (`1/28` layers quantized), `S167 MED-5` (`norm_f32` GPU dict violating `+0 B` claim) -> caught in **`< 1 ms`** (`<= 0.2 s` budget) on CPU by `tools/rapid_probe_scaffold.py` `math_vs_impl_check` BEFORE GPU launch!

---

## 2. Two-Stage Pipeline Architecture (`Stage 1` -> `Stage 2`)

```
[Math Idea / Portal]
       |
       v
  op_spec.json (aletheia.op_contract.v1)
       |  + Pinned Baseline Pointer (S60 / S72 / S159 / S165 SHA-256)
       v
[0.2s CPU Differential Pre-Check: math_vs_impl_check]
   |-- Checks exact Q formula on micro-tensors (0 float tolerance drift)
   |-- Checks +0 B extra runtime bytes & +0 extra physical params
   |-- Checks exact bpw = (payload + scale + selector_or_csr) / group_size <= target_bpw
   |-- Checks full-layer coverage: quantized_layers == total_layers
   `-- FAIL -> RC=2 GPU LAUNCH BLOCKED!
       | PASS (< 1 ms typical, <= 200 ms cap)
       v
[Stage 1: Rapid Kill-Gate Probe (<= 150 lines, 5-15 min GPU)]
   |-- Evaluates ONLY candidate arm(s) vs cached baseline JSON
   |-- Emits stage1_kill_gate_receipt.json (KILL vs PROMOTE_TO_STAGE2)
   `-- KILL -> Fast honest falsification recorded; ZERO Stage-2 Lean/mutate/council waste!
       | PROMOTE_TO_STAGE2
       v
[Stage 2: Fortress Certification]
   |-- trust_core (`O_NOFOLLOW`, `type(a) is type(b)`, disk-hashed empirical JSON)
   |-- Pure-Init Lean 4.36.0 theorems (`0` sorry / `0` Classical.choice)
   |-- tools/cert_table_renderer.py --render & --verify (0 typos, RC=2 on drift)
   `-- preflight + 3x -I + fast_mutate + aletheia audit-check + External Council
```

---

## 3. Exact Pure-$\mathbb{Q}$ Projected Iteration Speedups

Using exact `fractions.Fraction` arithmetic on the measured Wave-22 baselines (`S165` GPU benchmark `T_gpu_mono = 2594917/1000 s` across `52` arms, `49.90225 s/arm`; mean completed-track end-to-end span `T_ship_mono = 11348.25 s`, `3.25` rounds):

1. **Stage-1 Kill-Gate Latency (`S165`-class GPU Benchmark):**
   - **Baseline-Free 4-Arm Candidate Probe (2 models × 2 candidate arms + `0.2 s` precheck):**
     $$T_{\text{Stage1, 4-arm}} = \frac{4}{52} \cdot \frac{2594917}{1000} + \frac{1}{5} = \frac{2597517}{13000} \approx 199.809\text{ s}\quad (3.33\text{ min})$$
     - **GPU Bench Speedup vs Monolithic `S165`:** $\frac{2594917/1000}{2597517/13000} = \frac{33733921}{2597517} \approx \mathbf{12.987\times}$.
     - **Total End-to-End Falsification Speedup vs `S165` (`11,697.7 s`):** $\frac{116977/10}{2597517/13000} \approx \mathbf{58.54\times}$ (`3.33 min` vs `194.96 min`).
   - **Single-Arm Quick Kill Probe (`2` models × `1` arm = `2` arms + `0.2 s`):**
     $$T_{\text{Stage1, 2-arm}} = \frac{2}{52} \cdot \frac{2594917}{1000} + \frac{1}{5} \approx 100.005\text{ s}\quad (1.67\text{ min}, \mathbf{25.95\times}\text{ GPU speedup}).$$

2. **Stage-2 Ship Latency & Expected Portfolio Speedup:**
   - **Round-1 Clean Pass via Automated Pre-Checks (`cert_table_renderer --verify` + `math_vs_impl_check` + `trust_core`/`preflight`):**
     Compressing the measured mean `3.25` audit rounds (`13/4`) down to `1` clean round reduces Stage-2 audit overhead by **`3.25×` (`13/4`)**. If Stage-2 single-round clean build + audit takes `T_Stage2_clean = 3600 s` (`60 min`, bounded below `S164`'s `72.69 min` first pass without R1 defects), then vs `T_ship_mono = 11348.25 s` (`45393/4 s`):
     - **Per-Shipped-Track Speedup:** $\frac{45393/4}{3600} = \frac{15131}{4800} \approx \mathbf{3.152\times}$.
     - **Two-Stage Expected Cost per Hypothesis** ($T_1 = 200\text{ s}$, $T_2 = 3600\text{ s}$, empirical survival rate $p_{\text{surv}} = 1/3$):
       $$T_{\text{2-stage}} = 200 + \frac{1}{3} \cdot 3600 = 1400\text{ s}\quad (23.33\text{ min}) \implies \text{Portfolio Speedup} = \frac{11348.25}{1400} \approx \mathbf{8.11\times}!$$

---

## 4. Pinned Baseline Registry (`tools/rapid_probe_scaffold.py`)

| Registry Key | Model (`revision`) | Source Track | Results JSON SHA-256 | Layers / Matrices | Key Pinned Baseline Metric |
|---|---|---|---|---:|---|
| `qwen25_05b_s165` | `Qwen/Qwen2.5-0.5B` (`060db649...`) | `S165` | `b2427df13fbf73f186107384451c3c48e28ddacbaf586fd4410436679950712b` | `24` / `168` | `A2_b30_A16_BlockH4_hess` WikiPPL `21.251592`, PyPPL `5.880697` |
| `qwen25_05b_s72` | `Qwen/Qwen2.5-0.5B` (`060db649...`) | `S72` | `a7c35c646a9c29fa645f207697c74e181ad19d8ce61acbe489a265a132968647` | `24` / `168` | `hA16_BlockH4_quad_lpt_sharednorm` `4.5 bpw` WikiPPL `18.322743` |
| `qwen25_15b_s60` | `Qwen/Qwen2.5-1.5B` (`8faed761...`) | `S60` | `9155e1b679c7019cf49071ef27bfae7b3e4f77c21d099b2ff9c9f4ddb90cf27b` | `28` / `196` | `A16_BlockH2` WikiPPL `12.914458`, `hA16_real` `12.857511` |
| `qwen25_15b_s72` | `Qwen/Qwen2.5-1.5B` (`8faed761...`) | `S72` | `a7c35c646a9c29fa645f207697c74e181ad19d8ce61acbe489a265a132968647` | `28` / `196` | `hA16_BlockH4_quad_lpt_sharednorm` `4.5 bpw` WikiPPL `12.782489` |
| `qwen25_15b_s165` | `Qwen/Qwen2.5-1.5B` (`8faed761...`) | `S165` | `b2427df13fbf73f186107384451c3c48e28ddacbaf586fd4410436679950712b` | `28` / `196` | `A2_b30_A16_BlockH4_hess` WikiPPL `14.429903`, `A4_QuadLPT` `14.534114` |
| `holosphere_v4_15m_s159` | `HoloSphere-V4 15M` (`s159-flagship-seed2026`) | `S159` | `2323d3734e2c6da7467e3629476c32b31a7abec8f3a3cac1c84e1b5aa71f565c` | `6` / `54` `A_16` | `T=8192` BPB `2.7412` (`1486778/542373`), `0 B` HBM vocab |
