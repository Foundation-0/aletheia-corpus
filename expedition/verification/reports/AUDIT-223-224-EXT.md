# External 2-Family Adversarial Audit (`AUDIT-223-224-EXT`: `Track S123` & `Track S124`)

- **Date (UTC):** `2026-11-26T07:50Z`
- **Board Dispatch:** `#3487` (`Wave-14` `EXP-Q28a` / `EXP-Q30c` `Track S123` + `EXP-Q30a` `Track S124`)
- **Targets Audited (Isolated Read-Only Snapshots):**
  - `Track S123`: `track-s123-speculative-state-transport/` (`verify_state_transport_geometry.py`, `test_state_transport_geometry_r5.py`, `s123_state_transport_certificate.json`, `bench_sfast_cross_seed_transport.py`, `test_bench_sfast_transport_r5.py`, `s123_cross_seed_bench_results.json`, `REPORT_S123_STATE_TRANSPORT.md`)
  - `Track S124`: `track-s124-wave14-aa-roofline-l3/` (`verify_s124_aa_roofline_l3.py`, `test_s124_aa_roofline_l3_r5.py`, `s124_aa_roofline_l3_certificate.json`, `REPORT_S124_AA_ROOFLINE_L3.md`, `README.md`)
  - Protocol Anchor: `notes/portals_wave14_2026_11_26/PREREG_WAVE14_INF_OPT_BAREMETAL.md` (`SHA-256: 871900e5d6c860ac159f43ca6b4767e7c128d0b4f7748edf788d56e9cb535d3e`)
- **External CLIs & Provenance (`SOP-11` Zero-Model-Pollution Prompts, CPU-Only):**
  - Reviewer 1 (Anthropic): `claude 2.1.332` (`--effort high --max-turns 28` + resumed `f8240699-d63c-4f13-9330-a40b8cd7a56a`, `RC=0`, `14,087 B`) -> **`NEEDS_FIX`** (`S123`: `NEEDS_FIX`; `S124`: `NEEDS_FIX`)
  - Reviewer 2 (DeepSeek via Vibe): `vibe 3.1.4 --model deepseek-v4-1-flash-1017` (`--max-turns 22` + zero-tool resume `fe58cd7c-1fa0-2179-4fe3-1165e504ab9a`, `RC=0`, `13,295 B`; failed over from initial `zai-glm-5-3-flash` run whose raw journal passed, `RC=0`, after its zero-tool resume exhibited text-only hallucination) -> **`NEEDS_FIX`** (`S123`: `PASS` w/ advisories; `S124`: `NEEDS_FIX`)
- **Overall Verdict:** **`NEEDS_FIX`** — Both pure-$\mathbb{Q}$ algebraic cores are mathematically sound, float-free (`100%` oracle mutation kills), and the `S123` CPU benchmark metrics replay identically; however, `4` concrete documentation/gate defects (`B-S123-1`, `B-S123-2`, `B-S124-1`, `B-S124-2`) must be resolved before certifying the reports.

---

## 1. Confirmed Sound Cores & Direct Re-Verification Gates

1. **Float-Free Pure-$\mathbb{Q}$ Oracles & Mutation Hardening (`PASS`):**
   - `track-s123-speculative-state-transport/verify_state_transport_geometry.py`: `0` AST float literals, `0` `float()`/`round()` calls, `0` bare `assert`s; **`51 / 51 = 100.0%`** `aletheia mutate --max-mutants 0 --add-cwd` (`0` survivors); (`test_state_transport_geometry_r5.py` uses `3` float literals at `:56,121,229` solely as negative fail-closed fixtures).
   - `track-s124-wave14-aa-roofline-l3/verify_s124_aa_roofline_l3.py`: `0` AST float literals/`float()`/`round()` calls across both oracle and test suite; **`42 / 42 = 100.0%`** `aletheia mutate --max-mutants 0 --add-cwd` (`0` survivors).
   - All pure-$\mathbb{Q}$ theorems in `S123` (`T1` `201,326,592 / 933,888 = 4096/19`, `T2a` right-Woodbury equivariance & handoff `0/1` vs left distinct-gauge obstruction, `T2b` `SO(3)` $\det=+1$ homomorphism vs $\det=-1$ order reversal & `SO(2)`/`SU(2)` `W14-OBS-1`, `T3` Pythagorean denoising & `2/1` nullspace penalty, `T4` Cauchy–Schwarz `4/1 < 57/13`) and `S124` (`G1` $S_3$ `2/6 = 1/3`, `m=3` for `1/27 <= 1/20`, `G2` `PR #22`/`#12`/`#13` ratios, `G3` `8,963,044 B` + `262,144 B` state = `9,225,188 B = 36.66%` of `24 MiB` L3) hold identically.
   - Local published binary header verification (`holosphere-v3-unified-sm86-15m/model.safetensors`): verified byte-for-byte match against `S124` constants (`8,963,044 B` file, `14,176 B` header, `8,948,868 B` payload = `4,718,592` CellOp/Ring/Holonomy + `4,147,200` FFN + `74,880` `lm_head` + `8,192` `byte_conv` + `4` `logit_scale`; `945,280` `A_16` blocks; `15,234,817` active params).
2. **Deterministic Replay & Hygiene (`PASS`, `PRE == POST` SHA-256):**
   - `3`-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): `S123` `--check` (`00022833acb4cdee03074af058860ff02bdd133b8a7bb493eff1ac46707abdbf`), `test_state_transport_geometry_r5.py` (`4/4 OK ×3`), `test_bench_sfast_transport_r5.py` (`2/2 OK ×3`), `bench_sfast_cross_seed_transport.py --selftest-stdlib` (`d84092abfdf8cdc5...` `|A_5|=60 ×3`), `S124` `--check` (`edf75b44099341d9c54612f2a3dd71425a479127a4a603c2db0f736c3d602ba7`), and `test_s124_aa_roofline_l3_r5.py` (`4/4 OK ×3`) all bit-identical (`0` skips).
   - `aletheia audit-check <dir> --strict-ancestors --safety-scan --strict-unseeded --scripts ...`: **`PASS`** on both `track-s123-speculative-state-transport` (`7` files, `4/4` R4 scripts, `0` leaks/findings) and `track-s124-wave14-aa-roofline-l3` (`5` files, `2/2` R4 scripts, `0` leaks/findings).
   - CPU-only `bench_sfast_cross_seed_transport.py --run-cpu` (`CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1`): **`CONFIRMED` (`4/4` gates)**; all `exp1` & `exp2` summaries and per-pair tables match `s123_cross_seed_bench_results.json` bit-for-bit (`wall_seconds`: `13.45s` vs `16.05s`; see Advisory `A-S123-2`).

---

## 2. Blockers Requiring Surgical Fix (`4` Items)

1. **`B-S123-1` — False Group-Theory Mechanism in `REPORT_S123_STATE_TRANSPORT.md:65,76`:**
   - **Finding:** Both external reviewers independently proved that `Improper_O3_DetMinus1_Obstruction` scores exact **`64 / 200 = 32.00%`** identically across all `6/6` seed pairs NOT because words stay "`inside the 2D mirror plane spanned by the Abelian cyclic subgroup <g_0>`" (`REPORT_S123:76`; `<g_0>` is a 1D rotation axis, not a 2D plane). Instead, the four generators `(±w_{g0}, ±w_{g1})` span a rank-2 plane (`bench_sfast_cross_seed_transport.py:213-226`) where `r_improp` ($\det=-1$) agrees with `r_prop` ($\det=+1$), so `r_improp` conjugates the **reversed prefix** $\mathrm{rev}(P)$ (`T2b` anti-homomorphism), and `64/200` `seed=5005` test words satisfy $\mathrm{rev}(P) = P$ in $A_5$ (`35/200` involutions/identity).
   - **Required Fix:** Update `REPORT_S123_STATE_TRANSPORT.md:65,76` to state the exact $\mathrm{rev}(P) = P$ prefix word-reversal equivalence in $A_5$ (`64/200 = 32.00%`), which directly strengthens Theorem `T2b`.
2. **`B-S123-2` — Overstated Tautological Gates (`G4` / `G2`) & Dead Scarce-Cal Comments (`bench_sfast_cross_seed_transport.py:8,413-417,491-493,688` + `REPORT_S123_STATE_TRANSPORT.md:57`):**
   - **Finding:** `S123-G4` (`s_ols <= s_frob`) holds unconditionally by Cauchy–Schwarz and cannot fail. In `S123-G2`, effective trained key/query rank is `12 < 16 < 32` across all `6/6` pairs (`P_r q == q` for `r >= 12`), making noisy accuracy identical at `r=16` and `r=32` on every pair (`0.6406/0.6406`..`0.5156/0.5156`; `0 pp` accuracy improvement), while MSE drop `49.76%` (`0.122659 -> 0.061624`) is `1.9904×` rather than "`exact 2.0× variance drop`" (`REPORT_S123:57`). Additionally, doc/inline comments (`bench:8,413-417`: "`Also fit scarce-cal Procrustes on only 10 docs`") describe an unimplemented calibration path (`q_k, q_v` fit all `64` calibration docs at `:363-368` and noise is isotropic at `:415`).
   - **Required Fix:** Remove dead scarce-cal comments at `:8,413-417` (or actually implement `N_cal=10` nullspace rotation), reclassify `G4` cleanly as an algebraic consistency check rather than an empirical kill gate, clarify `0 pp` accuracy change / `~1.99×` measured MSE ratio at `r=16`, and disclose `0.00048` residual state MSE and id-level key coverage honestly in §4.
3. **`B-S124-1` — Report vs. Certificate Numeric Mismatch on `PR #22` (`REPORT_S124_AA_ROOFLINE_L3.md:23`):**
   - **Finding:** Table row `PR #22` states `Decode overstatement 2/1 (752 vs 376 tok/s @ 1880 GB/s)`, contradicting `verify_s124_aa_roofline_l3.py:260-261,502-508` and `s124_aa_roofline_l3_certificate.json:46,49`, which certify `1880 / (24 * 1/10) = 2350/3 ≈ 783.3 tok/s` vs `1880 / (48 * 1/10) = 1175/3 ≈ 391.7 tok/s` (`752/376` assumes `2.5 / 5.0 GB`).
   - **Required Fix:** Update `REPORT_S124_AA_ROOFLINE_L3.md:23` to cite **`783.3 vs 391.7 tok/s`** (`2350/3` vs `1175/3`).
4. **`B-S124-2` — `evaluate_decode_benchmark_gate_q` Fails Open on Zero-False-Win A/A Ledgers & Omits `m >= 3` Check (`verify_s124_aa_roofline_l3.py:212-213`):**
   - **Finding:** When `aa_control_rates` has zero interior false wins (e.g., monotone sequence), `max_false_win_rel_margin_q == "0/1"`, making `required_margin = 0` so any `rel_gain > 0` (`1/1_000_000`) returns `accepted = True` — collapsing back to the `1/3` single-triple illusion `G1` warns against — and the function never enforces `m >= 3` independent triples (`alpha <= 1/20`).
   - **Required Fix:** Enforce a strictly positive minimum margin / refuse zero-variance `max_false_win_rel_margin == 0` ledgers (and enforce `n_triples >= 3` or parameterize minimum independent triples) with an R5 must-fail fixture.

---

## 3. Non-Blocking Advisories

- **Track S123:**
  1. `bench_sfast_cross_seed_transport.py:730-732` hashes `wall_seconds` inside `payload_sha256` (`5871a59c...`), so replays yield different `payload_sha256` despite bit-identical metrics (`wall_seconds`-stripped hash `231280084df66d43...`); move timing out of canonical payload hashing.
  2. `Abelian_Commutative_Sum_W14_OBS_1` (`bench:630-635`) sums generator Cayley vectors directly rather than modeling `inv_RoPE -> ridge -> target_RoPE`; soften "`proves Abelian strip fails on SU(2)`" (`REPORT_S123:66`) to "`non-commutative Cayley order sensitivity control`", and note Exp2 accesses `ma.gen_w` / `mb.gen_w` directly.
  3. `bench_sfast_cross_seed_transport.py` `aletheia mutate` kill rate is **`5/9 = 55.56%`** (internal postconditions at `:147,178,181,186` not forced to fail in `test_bench_sfast_transport_r5.py`; `REPORT_S123` only claims `51/51` on `verify_state_transport_geometry.py`).
  4. `verify_state_transport_geometry.py:302,476,577,620,631` assign `"passed": True` literals (mitigated by R5 assertions and replay check), and `T3` Pythagorean identity (`:551-552`) relies on isotropic/diagonal `e_noise = sigma*I` (`tr(P E^T S* P_perp) = 0`).
  5. Cross-track state constant difference: `S123` `T1` uses `933,888 B` (`B=2`, `466,944 B/seq`) whereas `S124` uses `262,144 B` (`B=1` per `PREREG-W14`).
- **Track S124:**
  1. **Client Willow Cove FMA Count (`verify_s124_aa_roofline_l3.py:412-415`):** `i9-11900H` (Tiger Lake-H `family 6 model 141`) has **1 fused `512`-bit FMA pipeline (`32 FP32 FLOPs/cycle`)**, not server Xeon's `64` — so 50% 1C practical FP32 FMA ceiling is `~2,205.5 tok/s` rather than `4,410.9 tok/s` (`i9_1c_l3_is_compute_bound == True` still holds `2,205.5 < 6,755.9`, and actual `Track S125` C11 code uses `AVX-512 VNNI` `VPDPBUSD`). Note also asymmetric 50% FMA discount vs 100% L3 copy BW.
  2. **Memory/Wording Polish:** RTX 3080 uses GDDR6X, not `"HBM"` (`verify_s124:30,392`, `REPORT_S124:36`), and `525.46 GB/s` is an empirical `ScopedAmpereL2Pin` rate; docstring `:31` `>123%` overstates actual tied `46,468 / 37,943.1 = 122.47%` (`1.225×` in `REPORT_S124:36`); `verify_s124:464-465` falls back to pinned hash constant when PREREG file is absent; `MIN_DECODE_WINDOW = 1/20 s` requires `>= 2,325` tokens at `46,468 tok/s`; `PREREG-W14:12` `~1.06 GiB` should read `1,063 MiB = 1.038 GiB` (`1.115 GB`).
