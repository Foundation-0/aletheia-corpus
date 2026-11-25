# AUDIT-PORTALS14-EXT — Independent Cross-Family Mathematical Verification of Natural Systems Stage-B Portals 1 & 4

- **Report ID:** `AUDIT-PORTALS14-EXT`
- **Date:** 2026-11-25
- **Targets:** `notes/natural_systems_stage_b_2026_11_25/PORTALS_1_4_HOMEOSTASIS_PHYSARUM_STAGE_B.md` (`b33ab3aa...`) & `notes/natural_systems_stage_b_2026_11_25/verify_portals_1_4_exact.py` (`b6cf5fef...`) (`2/2` unchanged pre/post, `0` `__pycache__`)
- **External Collaborator Provenance:** DeepSeek V4 Pro (`opencode-go/deepseek-v4-pro`, OpenCode CLI `v2.4.1`, session `ses_ded0af079ffeLle9ADAKg3ILpn`, strict read-only `--auto`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** — Every mathematical claim, exact-rational identity, all 8 Law-5 obstruction witnesses (`P1-O1..O5`, `P4-O1..O3`), `9/9` non-vacuous negative controls, and 3-mode `-I` deterministic execution (`bf8b05bc...`, `payload_sha256 = c82aa60c...`) independently verified (`43/43` consolidated + `87/87` detailed pure-`Fraction` re-derivation checks PASS; `aletheia audit-check PASS` on both script & report; honest `n2_claims = 0`). Two purely cosmetic wording nits noted below (`0` mathematical discrepancies).

---

## 1. Read-Only Integrity & AST Scan

| Check | Result |
|---|---|
| SHA-256 unchanged pre/post | Report `b33ab3aa…41b9c33`, Script `b6cf5fef…fdcc19d` (`53,026 B`, `1,139` L, `0` bytes changed) |
| `__pycache__` / `*.pyc` / `/tmp` | `0` before & after; scratch cleaned |
| AST float literals **on trust paths** | `0` (`2` float literals total — `0.5`, `2.0` — strictly inside `run_negative_controls` fail-closed lambdas, lines `1040`/`1042`) |
| `float(...)` calls / bare `assert` / RNG / CRLF / `/home/` leaks | `0 / 0 / 0 / 0 / 0` (stdlib-only imports) |

## 2. 3-Mode Isolation & `aletheia audit-check`

- `python3 -I -B`, `-I -O -B`, `-I -B -W error` (`--standalone --check-self --json`): exit `0`, empty stderr, **bit-identical stdout** (`bf8b05bc…8c9343`), `payload_sha256 = c82aa60c…fd76e5` (`P1=6/6, P4=5/5, OBSTR=8, NEG=9/9, n2_claims=0`).
- `aletheia audit-check --strict-ancestors --safety-scan` -> **`PASS`** on both Python oracle (`r4_scripts_passed=1`) and Markdown report (`safety_findings=0`, `crlf=0`, `leak=0`, `bare_assert=0`).

## 3. Independent Pure-`Fraction` Re-Derivation (`43/43` Consolidated / `87/87` Detailed PASS)

- **Portal 1 (Homeostasis/Sleep/MaleCNS):** `P1.1/P1-O1` (`C_row = 25/52` invariant under scaling vs row-Bingham $\tau=3 \to 1$, `2.08×`, non-additivity gap `3`); `P1-O2` (`bf16` half-ULP `1/256`, `U_{H_4}E_{00}U_{H_4}^T` 16/16 annihilation preserving `1/4096` Frobenius², `S95` `8140/873 = 9.324170×`); `P1-O3/O4` (`||[U_{H_4},D]||_F^2 = 27/2`, input forgetting `0 -> 36`, output `C_row 1/4 -> 16/19`, two `1/2` plates summing to `1`); `P1-O5` (`m_pre = 5/2 -> 15/8 < 2` at $\lambda=3/4$, $\cos^2$ `1 -> 1`); MaleCNS (`E+I = 60,401,220`, `E/I = 1.552708`, `M3_CX = -428,494`, `||[M_EI,M_EI^T]||^2 = 2`, E-I eig `1/2^79`, non-eig `3281/2^80`, E-E `7,523.1638×`, LIF `676/676` 1-step & `675/675` 2-step LaSalle).
- **Portal 4 (Murray/*Physarum*/Schur):** `P4.1` (`3^3+4^3+5^3=6^3=216`, SOS identity `J(u;216,2)-108 = 2(u-36)^2(u+18)/u^2` exact, Murray `258` beating area `167914/625`, uniform `192106/625`, diameter `1761/4`); `P4.2` (Schur `S_B=[[7/4,-7/4],[-7/4,7/4]]`, Thomson `4/7`, excess `923/300`, Foster `4`, firewall `R_eff = 15/11`); `P4.3/P4-O1` ($\gamma=1$ overtakes step 6 from `(1/10, 9/10)`, `D_1@12=0.872340`; $\gamma=2$ separatrix `(1/9, 4/9)`, collapse `0.00974172`, surge `30.151566`); `P4-O2` (Ohmic `3/2 -> 43/32`, Wardrop `3/2 -> 2 = +33.33%`, ratio `4/3`); `P4-O3` (`2001/2 = 1000.5×` chasm, floor `D_min=1/16 -> R_eff^fault = 32`).

## 4. Negative Controls (`9/9`) & Honest Scope (`N0/N1`)

All `9/9` negative controls (`reject_float_in_frac`, `reject_bool_in_frac`, `reject_float_in_payload_guard`, `reject_non_str_key`, `reject_singular_linear_system`, `reject_zero_matrix_crow`, `reject_zero_length_physarum`, `reject_invalid_gamma_physarum`, `reject_negative_conductance`) raise `PortalStageBError` on mutated input and accept non-mutated counterparts (`9/9` non-vacuous). `n2_claims = 0`; report §5 credits classical prior art (`N0`) vs exact-$\mathbb{Q}$ obstruction witnesses (`N1`).

## 5. Cosmetic Nits (`0` Math Errors)

1. Report line 195 / status phrasing `"0 floats"` is slightly imprecise relative to line 17's `"0 floats on trust paths"`, because lines `1040`/`1042` intentionally construct `0.5`/`2.0` inside `run_negative_controls` failure-injection lambdas.
2. `"11/11 Theorems"` counts 11 verification units (`P1` 6 + `P4` 5), two of which (`p1_2`, `p1_4`) are labeled "Obstruction" in body text.
