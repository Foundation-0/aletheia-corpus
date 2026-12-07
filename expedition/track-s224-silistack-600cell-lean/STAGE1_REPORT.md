# Track S224 Stage-1 Verification Report

- **Track:** `S224` (`silistack#1` 600-Cell / `V720` / 64B / RoPE-Hopf + `ANNA` vs `EpiJEPA` + `SOP-16` Heritage)
- **Verdict:** `PASS` (`overall_pass=True`)
- **Lean Verification Mode:** live_lean_verified (`24` zero-axiom theorems, `lake_build_rc=0`, `leanchecker_rc=0`, `verify_axioms_rc=0`)
- **PREREGISTRATION SHA-256:** `1bf78fb5b9a08ee474a2c6803e9aa3ad09cc2b0d56a1c8896612779dcee4cf4b`
- **Payload SHA-256:** `1efd61a71af3c57949db19fc23c71177196a52e3f3ef662b1eb1803a1dc1fee2`

## Kill Gates

| Gate | Status | Summary |
| :--- | :--- | :--- |
| `KG-1` | `PASS` | 600-cell `V120` (`120` verts, `14,400` 2I closure, `600` cells & `V600` centers, global `cos^2(theta_cov)=(2+3*phi)/8 < (2+phi)/4`, `>23%` chord gap) + disjoint `V720` (`720` pts, constructive `qStarV720` `1+5=6` hits, `9423/10000 < 1/||q*||^2 < 9424/10000`, Machin+Taylor `cos^2(13.6 deg) > 9447/10000`) |
| `KG-2` | `PASS` | `C4` `66 B` misalignment vs `V720` `64 B` exact alignment (`4x` 32k KV VRAM), `60 -> 2` (`30x`) LUT register bound, `(rad << 10) | idx` bijection, two-sided `pL*q*pR` RoPE vs `pR^-1` sign-swap bug, Hopf `S^1` invariance & `2*beta` doubling, `0-bpw` `k_bias` linearity & `quantErr` invariance |
| `KG-3` | `PASS` | `ANNA` chordal Dirichlet + 4-row Rank-1 antipodal collapse witness (`L_ANNA=0`, `rank=1`, formal `offset_share=0` vs shifted `1/4`) vs `EpiJEPA` `det(I+eta W^T W)=1+n*eta < (1+eta)^n` + `SOP-16` Girih / Al-Kashi (`1/225`, `1/625`) / Al-Tusi |
| `KG-4` | `PASS` | Pure-`Init` Lean `4.36.0` (`24/24` zero-axiom, `32` bound constants, `live_lean_executed=True`) + `30/30` regex-checked R5 must-fail controls + hardened AST/TOML/symlink hygiene |

## Exact Oracle Summary

- **Family 1 (`V120`/`V600`/`V720`):** `v120_count=120`, `closure_pairs=14400`, `cells=600`, `v600_distinct=600`, `v720_union=720`, `qstar_hits=1+5`, `cov_v120_cos2 in ['8567/10000', '8568/10000']`, `cov_v720_cos2 in ['9423/10000', '9424/10000']`, `chord_ratio_lower_pct>123%`.
- **Family 2 (`Hardware`):** `c4_t1=66 B` (`2` lines), `v720=64 B` (`4` bpw, 8B `1/4` GiB, 3B `288/1152` MiB), LUT `60 -> 2` regs (`30x`).
- **Family 3 (`RoPE-Hopf`):** `54` exact Pythagorean cases, sign-swap witness delta `-96/65`, `k_bias` scale `1000000000`.
- **Family 4 (`ANNA/EpiJEPA/SOP-16`):** `n=4` antipodal `L_ANNA=0` (`rank=1`, `offset_share=0`, shifted `1/4`), `12` exact Gram det checks (`4x4` gap at `eta=1`: `11`), Al-Kashi `1/225` & `1/625`.

## Gate Verification Scope

- **In-Script Checks Active:** `preregistration_md_table_gates_theorems_and_sha256, family1_600cell_v600_v720_qstar_machin_taylor_exact, family2_hardware_64b_and_lut_exact, family3_rope_hopf_kbias_quant_err_exact, family4_anna_offset_share_epijepa_heritage_exact, lean_static_lexer_tomllib_constants_and_axiom_log, python_ast_dunder_folded_leak_and_symlink_hygiene, r5_30_regex_checked_must_fail_controls`
- **External CLI Gates Required:** `3x_python3_I_bit_identical_check, aletheia_mutate_max_mutants_0, aletheia_audit_check_lean_audit_safety_scan`
