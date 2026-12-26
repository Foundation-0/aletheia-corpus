# LPI-369 · MarsMV4 local PR candidates

Six independent patches are based on [420e29b58196f2a6270bd178c97a2411ea9bc08f](https://github.com/evaccorp/MarsMV4/tree/420e29b58196f2a6270bd178c97a2411ea9bc08f). The ranking puts the invalid training domain first and parity evidence second. Every patch passes git apply --check against the pinned sparse checkout. The patches below are suitable for local PI review.

## Contribution and provenance check

The root CONTRIBUTING.md API request returned HTTP 404. The tree also has no contributor guide or CLA document. GitHub says license NOASSERTION. The repository LICENSE identifies MITNC-1.0, allows modification under its scope and requires copyright, permission and its exclusion to flow down for copies or substantial portions. This review used the non-Claude workflow. Keep the license notice with any redistributed source and confirm submission disposition with PI. The public owner has no alternate sibling repository for these patches. [License](https://github.com/evaccorp/MarsMV4/blob/420e29b58196f2a6270bd178c97a2411ea9bc08f/LICENSE), [contribution check](evidence/contributing.stderr)

### Rank 1 · Reject training sets that cannot yield one full batch

- **Original locations.** src/marsv4_train.cu:8909–8910, :8925–8930, :8946, :8984 and :9057.
- **Defect.** The holdout floor of 500 makes N_tr negative for an otherwise valid dataset with fewer than 500 rows. If 0 ≤ N_tr < B, max(1, N_tr/B) produces a batch over a shorter permutation. The code needs N_tr ≥ B before constructing the validation slice or configuring the device.
- **Change.** Reject an undersized input on the host with total rows, the reserved count and requested batch in the diagnostic. Keep the same holdout sizes and indices for supported inputs. Keep verify mode's initialization and move normal training's device initialization after preflight.
- **CPU evidence.** Extracted the exact host split/guard source before and after the change. At B=32, tested totals 0, 499, 500 and 531 against the rejection boundary 532. At B=1024, 1,523 rejects and 1,524 passes. The bundled shape 680,608 → 676,608 train and 4,000 val passes with identical split output. The wrapper checks source ordering before dataset slicing and GPU setup. The CUDA training run itself remains device-unverified. [05-trainer-batch-domain.patch](evidence/patches/05-trainer-batch-domain.patch)

### Rank 2 · Keep the INT8 parity arm at INT8 weight precision

- **Original locations.** src/marsv4_cpu_ref.h:1225–1258, :2951–2976 and src/marsv4_train.cu:6286–6319, :8485–8510.
- **Defect.** The per-span dequantized INT8 weights flow into ForwardLossFp64V4 with q15_mode=true, which rounds the weights again using the Q1.15 scale. This measures Q15(Q8(W)) even though the label specifies INT8 weights and Q1.15 states.
- **Change.** Preserve state rounding and make the weight rounding explicit. Only the INT8 arm passes false for the added final option. The FP64 comparison and plain Q1.15 arm use the current defaults. The CPU header and trainer's copied reference get the same change.
- **CPU evidence.** A single nonzero value bias whose INT8 singleton span is represented exactly gives tanh(float(0.121234)) = 0.1206435180183777. Before, both ARM-independent references gave 0.1206556765815538, the Q1.15 oracle. After, both INT8 paths matched 0.1206435180183777 and the Q1.15 arm stayed at 0.1206556765815538. Trainer host FP64 and parity functions were extracted from the original and patched source. Actual Probe-400 metrics need a new run with licensed payload access. [01-int8-parity.patch](evidence/patches/01-int8-parity.patch)

### Rank 3 · Apply decoupled decay when a matrix has no usable update

- **Original locations.** src/mp2s_optimizer.h:382–393, :484–513, and trainer call site src/marsv4_train.cu:9107–9112.
- **Defect.** Both early norm exits skip the final weight multiplication. A zero-momentum eligible matrix therefore skips the same decoupled decay applied to an eligible scalar at zero gradient.
- **Change.** Apply the existing decay factor on either update-skipped branch. The nonzero-gradient update equation and decay masks retain their original expressions.
- **CPU evidence.** With lr=0.1, wd=0.2, initial 1 and all-zero gradients, the eligible matrix stayed 1.000000000 upstream and becomes 0.980000019 after the patch, matching scalar AdamW. The excluded matrix stays 1.000000000. An active matrix matches the existing decoupled formula for wd=0.2 versus wd=0 with zero observed update residual on the fixture. [02-decoupled-decay.patch](evidence/patches/02-decoupled-decay.patch)

### Rank 4 · Honor the requested side on the implicit initial board

- **Original locations.** src/othello8.h:125–132 and :199–225, src/marsv4_cpu.cpp:169–172, src/marsv4.cu:7112–7115 and :7260–7263, mac/marsv4_metal.mm:1692–1695 and :1936–1939.
- **Defect.** eval --turn W without --board calls Initial(), which hardcodes black to move.
- **Change.** Use a shared parser/default helper. For implicit white, swap side-relative masks and mark white-to-move. Preserve the explicit board parser's contract.
- **CPU evidence.** Before, the underlying CLI printed Turn: Black(X) with --turn W. After, it prints Turn: White(O), and matches explicit-initial-board white output, including the best-move line. Black and explicit-board evaluation passed both paths. The shared helper is called by the CUDA/Metal host routes. Those platform entry points were source-reviewed. [03-cpu-turn.patch](evidence/patches/03-cpu-turn.patch)

### Rank 5 · Fail an empty CPU probe benchmark with a finite diagnostic

- **Original locations.** src/marsv4_cpu.cpp:198–202 and :229–234.
- **Defect.** With an empty probe, the CPU bench per-row ratios and MAE divide by zero. The command prints NaNs and exits successfully.
- **Change.** Return 1 when the loaded dataset contains zero positions and identify the probe on stderr.
- **CPU evidence.** A locally generated zero-row fixture changes exit 0 with NaN metrics to exit 1 with a diagnostic and no metric row. A one-row fixture retains exit 0 and finite metrics. The separate CUDA/Metal batch-size issues below warrant their own device-side validation. [04-empty-probe.patch](evidence/patches/04-empty-probe.patch)

### Rank 6 · Make the documented release check executable

- **Original locations.** Makefile:38–39 and tools/check_clean_release.sh:1, tracked with mode 100644.
- **Defect and change.** make check-clean executes the script directly and fails with permission denied. The patch changes only the tracked mode to 100755.
- **CPU evidence.** With a synthetic valid SHA-256 manifest, the normal Makefile command goes from exit 2 to exit 0 after the mode change. Mutating the checked fixture still gives exit 2. All three R4 Python modes passed. [06-release-check-mode.patch](evidence/patches/06-release-check-mode.patch), [warning-strict receipt](evidence/r4-release-strict.log)

## Independent verification and replay

The reproducer compiled GCC 16.2.1 C++20/AVX2/OpenMP source builds and kept the checkout unchanged. The CLI fixture parameters and probes were generated in process with anonymous RAM-backed file descriptors. The standalone CPU suite passed gates 1–4 on its zero-parameter sentinel checkpoint with the bundled probe excluded. The separate native oracle uses initialized synthetic parameters for operator and D4 checks. Host-only functions from the CUDA trainer were compiled as standard C++ using the shared geometry. Accelerator kernels and performance were outside the execution scope.

Run from this directory.

```bash
python3 -I -B evidence/build_oracles.py
python3 -I -B evidence/verify_candidates.py
python3 -I -O -B evidence/verify_candidates.py
python3 -I -B -W error evidence/verify_candidates.py
python3 -I -B -W error evidence/verify_release_gate.py
```

[R4 ordinary](evidence/r4-normal.log), [R4 Python optimized](evidence/r4-optimized.log), [R4 warnings as errors](evidence/r4-strict.log), [native CPU source checks](evidence/upstream-oracle.log)

## Follow-up findings awaiting a broader validation gate

| Location | Verified premise or inspection finding | Concrete next patch gate |
| --- | --- | --- |
| src/mp2s_optimizer.h:140–215 and :441–464 | CPU witness shows the symmetrized product can lose SPD. Two-step Q inverse residual reaches 0.223243764 in the diagonal fixture. The algebraic orthogonal-factor cancellation remains exact. | Add an explicit finite inverse residual and SPD witness at the published refresh budget. On SPD failure, compute from an identity cold start or retain the previous accepted factors. Compare accepted SPD and wall time on representative momentum traces before changing the training algorithm. |
| mac/exact_solver.h:24–32, :276–321 and src/marsv4.cu:4260–4269, :4515–4565 | Source shows a seq-guarded plain payload and unconditional replacement-hint reads. Concurrent ordinary access needs a C++ synchronization argument. The single-thread exact solver oracle passed. | Test a packed atomic snapshot or mutex-backed baseline with concurrent same-bucket readers/writers, including replacement hints and result bounds. Measure throughput before selecting the publication strategy. |
| src/marsv4.cu:7406–7468, mac/marsv4_metal.mm:1763–1822, src/marsv4_train.cu:8201–8208 | Benchmark math assumes N>0. Forward timing preparation in engine benchmarks reads batch_size inputs even when N is smaller. Trainer helper couples probe size to a 1,024-board capacity. | Reject empty inputs and separately use a bounded source batch or deterministically repeat rows into an explicitly sized host timing fixture. Gate three valid counts around capacity and check that the printed throughput numerator matches the launch. |
| src/marsv4_cpu_ref.h:2007–2021, src/marsv4_train.cu:7068–7083, README.md:124 and ARCHITECTURE.md:154 | Observed 2-ULP exponent error on the CPU grid, one arithmetic Elo discrepancy, and “Exact parity” alongside measured finite deviations. | Keep a numeric documentation correction distinct from a new exp2 coefficient fit. Require dense grid and boundary tests against the advertised error bound before tuning the polynomial. |
| src/marsv4_cpu.cpp:126–132, src/marsv4.cu:6924–6935, mac/marsv4_metal.mm:1607–1619 and src/marsv4_train.cu:8791–8799 | Legality of the Q1.15 arm is missing from the pass predicate. Trainer emits its probe diagnostics without a pass/fail criterion. | Set separate, justified policy-agreement, absolute-error and legality budgets, then exercise boundary and non-finite cases on licensed validation input. |
| src/marsv4_cpu_ref.h:974–987, :2926–2933, src/marsv4_train.cu:7991–8007 and tools/check_clean_release.sh:47–95 | Source review shows unchecked full record reads in several paths. Release scan targets limited paths and binary slices. | Unify read-completion and declared-format checks, with fixtures specifying the legitimate formats and clear error paths. Add manifest-level evidence for an upstream clean release. |

## Exact unified diffs

Each diff is independently applicable. The file/line context below uses the unmodified upstream checkout.

### Rank 1 — Trainer input domain

```diff
--- a/src/marsv4_train.cu
+++ b/src/marsv4_train.cu
@@ -8906,8 +8906,10 @@
         else if (a == "--seed" && i + 1 < argc)        seed = uint32_t(std::atoi(argv[++i]));
     }
 
-    InitV4GeoTables();
-    if (mode == "verify") return VerifyV4Gates(val_path) ? 0 : 1;
+    if (mode == "verify") {
+        InitV4GeoTables();
+        return VerifyV4Gates(val_path) ? 0 : 1;
+    }
 
     const bool use_mp2s = (opt_name == "mp2s");
     if (sched_name.empty()) sched_name = use_mp2s ? "wsd" : "cos";
@@ -8926,6 +8928,11 @@
     const int N_all = int(all_data.size());
     const int N_val = std::min(4000, std::max(500, N_all / 20));
     const int N_tr  = N_all - N_val;
+    if (N_tr < batch_size) {
+        std::fprintf(stderr, "Training needs a full batch of %d after reserving %d validation records; dataset has %d records.\n",
+                     batch_size, N_val, N_all);
+        return 1;
+    }
     std::vector<DistillSampleV4> val_data(all_data.begin() + N_tr, all_data.end());
     all_data.resize(size_t(N_tr));
 
@@ -8943,6 +8950,7 @@
     if (k1_ov > 0) sp.K1 = k1_ov;
     if (k2_ov > 0) sp.K2 = k2_ov;
 
+    InitV4GeoTables();
     CudaV4Engine eng(sp, std::max(batch_size, 1024), 16, true);
     eng.UploadParams(P);
 
```

### Rank 2 — INT8 parity

```diff
--- a/src/marsv4_cpu_ref.h
+++ b/src/marsv4_cpu_ref.h
@@ -1227,7 +1227,8 @@
                                 const double* tpi, const double* lm, double tv, double tm,
                                 double lam_leg, double lam_val, double lam_mar,
                                 double* out_lg, double* out_v, double* out_m,
-                                bool q15_mode = false, double* max_norm_err = nullptr) {
+                                bool q15_mode = false, double* max_norm_err = nullptr,
+                                bool quantize_weights_to_q15 = true) {
     const int H = sp.H, D = sp.D, Ktot = K1 + K2;
     auto q15 = [&](double x) -> double {
         if (!q15_mode) return x;
@@ -1242,7 +1243,7 @@
     };
 
     std::vector<double> Pw = P;
-    if (q15_mode) {
+    if (q15_mode && quantize_weights_to_q15) {
         for (const auto& span : sp.spans) {
             double amax = 1e-6;
             for (int i = 0; i < span.sz; ++i) amax = std::max(amax, std::fabs(Pw[span.off + i]));
@@ -2973,7 +2974,7 @@
         double lgf[65], vf=0, mf=0, lgq[65], vq=0, mq=0, lg8[65], v8=0, m8=0, ne=0;
         ForwardLossFp64V4(sp, P,  bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lgf, &vf, &mf, false, nullptr);
         ForwardLossFp64V4(sp, P,  bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lgq, &vq, &mq, true, &ne);
-        ForwardLossFp64V4(sp, P8, bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lg8, &v8, &m8, true, nullptr);
+        ForwardLossFp64V4(sp, P8, bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lg8, &v8, &m8, true, nullptr, false);
         mne_q = std::max(mne_q, ne);
         auto score = [&](const double lg[65], double v, int& lo, int& t1, int& nr, int& vs, double& ma) {
             int rtop = int(std::max_element(lg, lg + 65) - lg);
--- a/src/marsv4_train.cu
+++ b/src/marsv4_train.cu
@@ -6288,7 +6288,8 @@
                                 const double* tpi, const double* lm, double tv, double tm,
                                 double lam_leg, double lam_val, double lam_mar,
                                 double* out_lg, double* out_v, double* out_m,
-                                bool q15_mode = false, double* max_norm_err = nullptr) {
+                                bool q15_mode = false, double* max_norm_err = nullptr,
+                                bool quantize_weights_to_q15 = true) {
     const int H = sp.H, D = sp.D, Ktot = K1 + K2;
     auto q15 = [&](double x) -> double {
         if (!q15_mode) return x;
@@ -6303,7 +6304,7 @@
     };
 
     std::vector<double> Pw = P;
-    if (q15_mode) {
+    if (q15_mode && quantize_weights_to_q15) {
         for (const auto& span : sp.spans) {
             double amax = 1e-6;
             for (int i = 0; i < span.sz; ++i) amax = std::max(amax, std::fabs(Pw[span.off + i]));
@@ -8507,7 +8508,7 @@
         double lgf[65], vf=0, mf=0, lgq[65], vq=0, mq=0, lg8[65], v8=0, m8=0, ne=0;
         ForwardLossFp64V4(sp, P,  bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lgf, &vf, &mf, false, nullptr);
         ForwardLossFp64V4(sp, P,  bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lgq, &vq, &mq, true, &ne);
-        ForwardLossFp64V4(sp, P8, bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lg8, &v8, &m8, true, nullptr);
+        ForwardLossFp64V4(sp, P8, bd, sp.K1, sp.K2, nullptr, nullptr, 0, 0, 0, 0, 0, lg8, &v8, &m8, true, nullptr, false);
         mne_q = std::max(mne_q, ne);
         auto score = [&](const double lg[65], double v, int& lo, int& t1, int& nr, int& vs, double& ma) {
             int rtop = int(std::max_element(lg, lg + 65) - lg);
```

### Rank 3 — Matrix decay

```diff
--- a/src/mp2s_optimizer.h
+++ b/src/mp2s_optimizer.h
@@ -484,7 +484,15 @@
       double pol_f2 = 0.0;
       for (double v : U_pol) pol_f2 += v * v;
       const double pol_fnorm = std::sqrt(pol_f2);
-      if (pol_fnorm < 1e-12) continue;
+      const float wd_fac = sl.decay ? (1.0f - lr * wd) : 1.0f;
+      const auto decay_only = [&] {
+        if (wd_fac == 1.0f) return;
+        for (int i = 0; i < mn; ++i) P[sl.offset + i] *= wd_fac;
+      };
+      if (pol_fnorm < 1e-12) {
+        decay_only();
+        continue;
+      }
 
       // Unwhiten: U_MP = P4_L @ U_pol @ P4_R^T
       std::vector<double> U_mp(mn_sz);
@@ -502,13 +510,15 @@
       double ump_f2 = 0.0;
       for (double v : U_mp) ump_f2 += v * v;
       const double ump_fnorm = std::sqrt(ump_f2);
-      if (ump_fnorm < 1e-12) continue;
+      if (ump_fnorm < 1e-12) {
+        decay_only();
+        continue;
+      }
 
       // Exact Eq. (34) Frobenius RMS Grafting (cancels AM-HM overheating identically!)
       // ||dW||_F = eta_mat * rms_mult * sqrt(max(m, n)) * ||NS_5(M_tilde)||_F
       //         ~= eta_mat * rms_mult * sqrt(m * n)  =>  per-element RMS ~= rms_mult * eta_mat!
       const double step_scale = eta_mat * rms_mult * std::sqrt(double(std::max(m, n))) * (pol_fnorm / ump_fnorm);
-      const float wd_fac = sl.decay ? (1.0f - lr * wd) : 1.0f;
       for (int i = 0; i < mn; ++i) {
         P[sl.offset + i] = P[sl.offset + i] * wd_fac - float(step_scale * U_mp[size_t(i)]);
       }
```

### Rank 4 — Implicit board turn

```diff
--- a/src/marsv4_cpu.cpp
+++ b/src/marsv4_cpu.cpp
@@ -168,7 +168,7 @@
 
     if (cmd == "eval") {
         const bool blk = !(turn_str == "W" || turn_str == "w" || turn_str == "white" || turn_str == "O");
-        Othello8State s = board_str.empty() ? Othello8State::Initial() : ParseBoard64(board_str, blk);
+        Othello8State s = ParseBoard64OrInitial(board_str, blk);
         float mar = 0.0f, logits[65]{};
         CpuV4Model::DumpTap tap{nullptr, nullptr, nullptr, nullptr, nullptr, &mar, logits};
         const auto t0 = std::chrono::steady_clock::now();
--- a/src/marsv4.cu
+++ b/src/marsv4.cu
@@ -7112,7 +7112,7 @@
         marsv4::cpu::CpuV4Model cm;
         cm.Load(ckpt);
         const bool blk = !(turn_str == "W" || turn_str == "w" || turn_str == "white" || turn_str == "O");
-        Othello8State s = board_str.empty() ? Othello8State::Initial() : ParseBoard64(board_str, blk);
+        Othello8State s = ParseBoard64OrInitial(board_str, blk);
         float mar = 0.0f, logits[65]{};
         marsv4::cpu::CpuV4Model::DumpTap tap{nullptr, nullptr, nullptr, nullptr, nullptr, &mar, logits};
         const auto t0 = std::chrono::steady_clock::now();
@@ -7260,7 +7260,7 @@
 
     if (mode == "eval") {
         const bool blk = !(turn_str == "W" || turn_str == "w" || turn_str == "white" || turn_str == "O");
-        Othello8State s = board_str.empty() ? Othello8State::Initial() : ParseBoard64(board_str, blk);
+        Othello8State s = ParseBoard64OrInitial(board_str, blk);
         // Warmup CUDA Graph once so reported timing reflects live search speed
         (void)eng.Search(s, 32, 0.0, false);
         eng.ClearCache();
--- a/mac/marsv4_metal.mm
+++ b/mac/marsv4_metal.mm
@@ -1692,7 +1692,7 @@
         marsv4::cpu::CpuV4Model cm;
         cm.Load(ckpt);
         const bool blk = !(turn_str == "W" || turn_str == "w" || turn_str == "white" || turn_str == "O");
-        Othello8State s = board_str.empty() ? Othello8State::Initial() : ParseBoard64(board_str, blk);
+        Othello8State s = ParseBoard64OrInitial(board_str, blk);
         float mar = 0.0f, logits[65]{};
         marsv4::cpu::CpuV4Model::DumpTap tap{nullptr, nullptr, nullptr, nullptr, nullptr, &mar, logits};
         const auto t0 = std::chrono::steady_clock::now();
@@ -1936,7 +1936,7 @@
 
     if (mode == "eval") {
         const bool blk = !(turn_str == "W" || turn_str == "w" || turn_str == "white" || turn_str == "O");
-        Othello8State s = board_str.empty() ? Othello8State::Initial() : ParseBoard64(board_str, blk);
+        Othello8State s = ParseBoard64OrInitial(board_str, blk);
         (void)eng.Search(s, 32, 0.0, false);
         eng.ClearCache();
         auto r = eng.Search(s, max_sims, max_sims > 0 ? 0.0 : time_ms, false, use_lcb);
--- a/src/othello8.h
+++ b/src/othello8.h
@@ -222,6 +222,16 @@
     st.my  = black_to_move ? blk : wht;
     st.opp = black_to_move ? wht : blk;
     return st;
+}
+
+static inline Othello8State ParseBoard64OrInitial(const std::string& raw, bool black_to_move) {
+    if (!raw.empty()) return ParseBoard64(raw, black_to_move);
+    Othello8State state = Othello8State::Initial();
+    if (!black_to_move) {
+        std::swap(state.my, state.opp);
+        state.black_to_move = false;
+    }
+    return state;
 }
 
 static inline std::string FormatBoard64(const Othello8State& s) {
```

### Rank 5 — Empty CPU probe

```diff
--- a/src/marsv4_cpu.cpp
+++ b/src/marsv4_cpu.cpp
@@ -198,6 +198,10 @@
     if (cmd == "bench") {
         auto val = LoadTier1(probe);
         const int N = int(val.size());
+        if (N == 0) {
+            std::fprintf(stderr, "No probe positions in %s\n", probe.c_str());
+            return 1;
+        }
         const auto t0 = std::chrono::steady_clock::now();
         int leg_ok = 0, t1 = 0, nr = 0, vs_ok = 0, vn = 0;
         double mae = 0.0;
```

### Rank 6 — Release checker mode

```diff
diff --git a/tools/check_clean_release.sh b/tools/check_clean_release.sh
old mode 100644
new mode 100755
```
