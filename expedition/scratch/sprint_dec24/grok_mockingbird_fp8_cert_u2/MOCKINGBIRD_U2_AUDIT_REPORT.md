# Mockingbird U-2 audit (mb-auditor-r4)

**Verdict: HOLD**

`lean_mb/MockingbirdCert.lean` is absent. Theorem count is 0. `lean -DwarningAsError=true` and `leanchecker --fresh` were not run. `leanchecker --help` / `-h` were not invoked.

## R4 receipt (3/3)

`lean_mb/verify_mockingbird_r4.py` SHA256 `2b7b34996232ac8f4a3ec1b39fa19fe666def493d1879d239f29840e24e0c714`

Stdout is byte-identical under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

- stdout SHA256 (all three): `7d030eb55a057dbd5c36ca3695c082b1791bf8a35e6c20a95fa0f8013bca6c47`
- canonical body `R4-RECEIPT-SHA256=2adc5bc5f5d4364bb24c462aafc278c5f93f7f16ecac4cbf0fc6ede0ba0ab943`
- receipt verdict line: `verdict=HOLD`, `hold=lean-missing`
- bare `assert` count in the verifier: 0 (`need` raises `AssertionError`)
- arithmetic: `Fraction` / `int`, fixed point `2^256`

## Deliverable hashes

| File | SHA256 |
| --- | --- |
| `cert/exact_ns_interval_cert.py` | `87169d624ef4f5c06c0239aaaea26d9f06fca7593db8250fe7a96177b5cb2f21` |
| rational canonical payload (their print) | `5a6eef457e8d4537d14bae8b04c83d9c49f560712635b3e378e231f8904495bc` |
| `kernels/mockingbird_int64_fp8_engine.py` | `033b2612a2b273012aacfc110ff156ef3d31c8cc74ce5d2d85cf0bbd0404df3e` |
| `kernels/mockingbird_int64_fp8_receipt.json` | `57996f71fa8f5f46241f02ac6de984448f7907293d66296f331f597df3f2b4cb` |
| kernel payload `receipt_sha256` (re-hashed from the JSON with that field removed) | `2299ade97bead4e145793ce7b1322834728f1751411d28d4955529aff1f50f00` |
| `neon_raw/mb_schedules.py` | `53884b8b23985efde7ef03d837d570603e3705e2b4b00cfe24b08a0d91f480cd` |
| `neon_raw/mb_ns16_schedule.py` | `a1e868223e9fd97f180264d7270ec71dda650992a12d533d7a84bcab0f7c66db` |

Rational copied decimals, rounded by binary64, match `mb_schedules.py`. Kernel coefficient tuples match the same table. Both files have 0 bare `assert`s. Kernel `quantize_e4m3` definitions: 1.

## Numbers checked against the schedules

Unperturbed image of `[1/250, 80/81]` (and the dyadic reading `[float("0.004"), 1/float("1.0125")]`) matches the printed band error and overshoot. Lift-edge enclosures match the printed edges at the printed precision.

| Schedule | Band dev | Overshoot | Lift edge | Docstring |
| --- | --- | --- | --- | --- |
| CERT6 | 9.6899995456e-4 | 1.0009689985 | 1.1760628e-3 | 9.69e-4, 1.00097, 1.18e-3 |
| CERT7 | 8.16473405e-6 | 1.0000081647 | 5.0193965e-4 | 8.2e-6, 1.000008, 5.02e-4 |
| CERT8 | 5.83585e-12 | 1.0000000000058 | 2.434623e-4 | 5.8e-12, 1.0000, 2.43e-4 |

A2 identities hold: `f(1)=1`, `f'(1)=f''(1)=0`, `1-f(s)=(1/8)(1-s)^3(8+9s+3s^2)`, `|1-f(s)| ≤ (5/2)|1-s|^3` on `[0,1]`. CERT8 last step minus `(15/8,-10/8,3/8)` is `211058657/2^52`, `-234900081/2^52`, `95365713/2^54`.

int64 ceiling term is `2^40 - 2^17 + 1 = 1099511496705` on every normal binade. Flat `N_max = 2^23 = 8388608`. Shifted chunk-4096 / shift-10 length is `8589935615`. Same integers come out of `run_certificate()`. Integer sums are identical across 100 LCG permutations. Kernel-reported ULP spans on its own trees: int64 `0`, fp32 `2`, bf16 `131072`.

Sharp E4M3 round-to-nearest error on `[1/2, 1]` is `1/32`. Two-slice `q1(x)+2^{-6} q1(2^6(x-q1(x)))` attains `1/1024` at `529/1024`. `9.75e-4 = 39/40000 = 1/1024 - 1/640000`, so the decimal sits strictly under the attained error. `1/1024 < 1/512`. The kernel states the sharp `1/1024` bound and does not use `9.75e-4`. Production store in the neon spec is fp16 body plus E4M3 residual (`RESID_EXP=6`); the kernel's unit-interval figure for that path is `1/65536`.

`run_certificate()` exited 0. `gpu_launched=false`, `wall_clock_claimed=false`, K-06 text says speedup is not claimed. Polar rows are an `n=8` Jacobi experiment at κ in `{10,100,500,1000}`. Largest observed ortho defects there include CERT6 fp64 `8.6e-2` and CERT8 fp64 `1.2e-11`. Those rows are a seeded float experiment.

## split_flags falsifier

`mb_schedules.py` says the certificate assumes the split on every step, and a plan with fewer residual steps has measured errors only. `mb_ns_fp16.py` calls the CERT6 preset a measurement. `PRESET_RESIDUAL_STEPS = 3` is in `mb_ns_fp16_spec.py`. The kernel records `split_flags` as not simulated: the quantizer is reapplied every step.

Class window is `±102/100000`. `3.3 × 2^{-10} = 33/10240 > 102/100000`. A last-step additive error of `3.3` copies of the attained two-slice error leaves that window on every schedule, even when the unperturbed image is `{1}`.

Independent uniform-radius search on the band (receipt `rho_*`), and the rational cert's per-step BAND search, agree:

- CERT6 full two-slice (`k=6`, radius `2^{-10}`): outside the window. BAND safety bracket about `[0.04785, 0.04883]`.
- CERT7 full two-slice: inside at radius `2^{-10}`, BAND safety about `[1.0293, 1.0303]`.
- CERT8 full two-slice: inside at radius `2^{-10}`, BAND safety about `[1.0439, 1.0449]`.
- Any plain-E4M3 tail (`2^{-5}` on a dropped step) exits the window for CERT6, CERT7, and CERT8. CERT7/8 BAND `s≥33/10` fails at every `k`, including the full split. SCALE (peak `≤ (21/20) M_k`) passes only at full split, with brackets near 40 / 28 / 28.
- Higham `2^{24}/(2^{24}-m)` moves those brackets by about one unit in the fourth decimal from `m=512` to `m=7168`.

Docstring safety labels `4.29/3.57`, `4.15/4.14`, `4.32/3.51`, gains `194/475/1080`, and the κ column are not computed by `mb_ns16_schedule.py`. `F'(0)` of the three schedules is about `1497`, `3796`, and `8260`.

`ORTHO_MARGIN = 1.0125` is the dyadic `4559894622712627/2^52`. The gap `81/80 - binary64(1.0125)` equals `1/(5·2^{52}) = 1/22517998136852480`. The rational cert writes `1.0125 = 81/80` and certifies `[1/250, 80/81]`. The dyadic band still matches the printed band errors. The fp32 rounding of that dyadic is `4246733/2^{22}`, and `4246733/2^{22} - 81/80 = 1/(5·2^{22})`. fp32 of `1e-7` is `14073749/2^{47}`. The kernel polar denom is `s4_norm * f32(1.0125) + f32(1e-7)`, so every polar row stays on that fp32 margin. Intermediate peaks on `[0, 80/81]` reach `2.089` (CERT6) and `2.170` (CERT7). CERT7's one-step image on `[0, 81/80]` reaches `2.683`. CERT8's one-step image on that interval reaches `2.177`.

## Binade scale of the 2-slice error

The same significand `529/1024`, scaled into each binade, attains the absolute cap. Relative error at each witness is `1/529`.

| Interval | Absolute error | Witness | q1 | q2 |
| --- | --- | --- | --- | --- |
| `[1/2, 1]` | `1/1024` | `529/1024` | `1/2` | `33/64` |
| `[1, 2]` | `1/512` | `529/512` | `1` | `33/32` |
| `[2, 4]` | `1/256` | `529/256` | `2` | `33/16` |
| `[4, 8]` | `1/128` | `529/128` | `4` | `33/8` |

On `[2, 4)`, eight cells `L + 17/256` for the eight codepoints `L` attain `1/256`. The supremum of `|x-q2(x)|` on `(0, 4]` is `1/256`. On the normal range `[2^{-6}, 4]` the maximum relative error is `1/529`. Below the normal minimum the relative error reaches `1` (witness `2^{-16}`). A uniform radius `1/1024` understates the absolute error on the published peaks, which sit in `[2, 4)`.

SCALE on `[0, 80/81]` with additive radius `S · (1/256) · 16384/16377` (`m = 7168`) still clears `S = 33/10` at full split. Outward brackets for the largest such `S` are CERT6 `[10.15295, 10.15302]`, CERT7 `[7.14490, 7.14496]`, CERT8 `[7.07324, 7.07331]`. BAND does not: `1/256 > 102/100000`. The rational file is outside the HOLD list. The only hold reason is the missing Lean module. Receipt hex for the posted CERT8 polar decimals matches within the printed rounding. CERT6 at κ=1000 has `σ_min/(S4·margin) = 0x1.01a61869f8a38p-10` (`9.83e-4`) and fp64 defect `0x1.6079e5336bac9p-4` (`8.61e-2`). `N_max` under `2^{62}-1` is `4294967807`. The NaN cap `2^{41}` gives flat length `4194303`.

## What would clear HOLD

A pure `import Init` `lean_mb/MockingbirdCert.lean` with binder-quantified theorems, zero `sorry` / `axiom` / `native_decide`, clean `lean -DwarningAsError=true`, and `leanchecker --fresh` exit 0, with every numeric literal checked against the fractions above.
