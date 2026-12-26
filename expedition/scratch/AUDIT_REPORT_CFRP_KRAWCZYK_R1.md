All files read. I have everything needed for the audit; here is the structured report.

---

# Adversarial Audit Report: `studies/row-lipschitz-krawczyk-cert`

## Overall Verdict: `PASS_WITH_MINOR_NOTES`

No critical or high findings. The mathematics, both implementations, fail-closed verification, and mutation coverage are sound. The notes below are low-severity hygiene/parity items.

---

## Dimension 1 — Mathematical soundness: CONFIRMED

**4D lift and residual equations.** The lift `u = (c/d_f, κd_f/ε_cu, ε_c/ε_cu, α1β1)` with `F1 = u0·u1 − u2` (strain compatibility), `F2 = u3 − u2/P0 + u2²/(3P0²)` (stress-block resultant, `C = b·fc·c·u3` consistent with `force_balance_1d_point`), `F3 = u0·u3 + (Cs−Ts−Tf)/F_ref`, and `F0 = u2−1` (crushing) / `u1−u2−L0` (debonding) is internally consistent across all branches in both `krawczyk_cert.py:527-590` and `certify.c:1506-1600`. Steel branches (`ts_yield/ts_elastic`, `cs_none/cs_yield_comp/cs_yield_tens/cs_elastic`) are affine in `(u1,u2)` exactly as claimed; on debonding `Tf` is constant, on crushing it is affine — matching the `eta` vector `(ΔL, 0, 0, k_tf·ΔL)`.

**Row-Lipschitz exactness.** Hessians are constant per regime: `w = (0, 2, 2/(3P0²), 2)`, `q = w/2`. Verified term-by-term: `F1` Hessian contributes `2` (cross term counted at both `(0,1),(1,0)`), `F2` gives `2/(3P0²)`, `F3 = u0u3` gives `2`. The `require(2*q_k >= w_k)` guard (`krawczyk_cert.py:302`, `certify.c:1057`) enforces the MVT consistency. The generic null-suite `w=2q` with `q = Σ|c|` over `a≤b` is also correct (cross terms contribute `2|c|` to the full Hessian sum). The `η` slack for irrational `ε_fd` is a valid parameter-perturbation bound: `|L0 − L0.mid| ≤ half_width` propagates to `F0` and to `Tf` via `k_tf`, exactly as encoded.

**Regime-staying checks.** All inequalities are strict and use conservative interval endpoints: crushing mode uses `(u1−u2)+2r < L0.lo` (accounts for `ε_fd` uncertainty); debonding mode uses `u2+r < 1` — sufficient because any crushing-branch solution requires `u2 = 1` exactly, which is excluded on the whole box; steel yield switches use `ey_bar` with strict `>`/`<` on the correct box-extremal corners (`krawczyk_cert.py:597-650`). `compute_capacity_intervals` propagates the full `efd_lim` interval into `curv`, hence into `es`, `Mn`, `phi`, `phiMn` (`krawczyk_cert.py:660-712`), so `ε_fd` uncertainty is covered in the moment/φ enclosures too. The `β1 = (4−r)/(6−2r)` endpoint evaluation is valid (derivative `2/(6−2r)² > 0`), and the `r(1−r/3) = 3/4 − (r−3/2)²/3` single-occurrence rewrite in the interval 1D balance is exact.

**Kink handling (09/10/11).** Smooth certification is refused, one-sided slopes required strictly positive, Clarke-hull mismatch `max(‖I−Y_L J_R‖∞, ‖I−Y_R J_L‖∞)` computed exactly, both one-sided extensions certified with `κ < 1` at `r = 2^-24`, and exact equilibrium `g(c)=[0,0]` plus strict sign change at `c ± 2^-20` verified in both generate and verify paths.

**65 null systems.** Non-vacuous: positives `require(certified and contained)`; negatives `require` the specific failure mode (`κ ≥ 1` for inflated-radius and ill-conditioned, `κ < 1 ∧ ρ ≥ r` for displaced). Values in `certificate.txt` match the README/receipt claims.

## Dimension 2 — C11 implementation: CONFIRMED

- **BigInt/BigRat:** normalization, sign handling, `bi_sub_abs` precondition, `bi_divmod_u32_abs` (no `rem<<32` overflow since `rem < dv`), `bi_isqrt` (Newton from `2^⌈bl/2⌉`, guaranteed decrease, exact post-condition `y² ≤ x < (y+1)²` enforced by `req`), and `qr_*` canonical-form invariants all check out. `qr_add`'s unreduced fast path is provably still canonical (any common prime factor would contradict input normalization). `qr_eq` on canonical forms is valid. No aliasing bugs found — all ops take `const *` inputs and return by value.
- **SHA-256 / `--verify` parser:** FIPS 180-4 transform is standard and correct; padding/bitlen correct. `read_line_strict` rejects non-ASCII, CR, overlong lines, and trailing data after SUMMARY; all parses are bounds-checked (`req(strlen(line) < sizeof(copy))`, token count caps, `snprintf` return checks). Every mismatch calls `die`/`req` → exit 1. Fail-closed.

## Dimension 3 — Fail-closed verification & mutations: CONFIRMED

Both `--verify` paths recompute the full certificate from the section specs and compare exact rationals and formatted lines; tampering with status, mode, ductility, `u0`, `efd`, `c`, `kappa`, decimals, slopes, or null rows is rejected. `test_mutations.py` M01–M26 are non-tautological (boundary `κ=1`, `ρ=r`, MVT violation, singular Jacobian, branch mislabeling, malformed tokens, 14 end-to-end tampers rejected by *both* verifiers). No bypass found.

## Dimension 4 — Honesty & hygiene: CONFIRMED

Every README number matches `certificate.txt` (κ values, c enclosures, q_Clarke ≈ 8.15/3.35/1.40, slopes 63→80.44, 87→219.5, 81.52→71.52, SHA-256 `54ba66…c695`, 27,059 bytes, section-12 `ε_s < 0.005` / `φ < 0.90`). No host paths leaked. Scope disclaimers are present and accurate.

---

## Ranked Findings

| # | Severity | Location | Finding | Fix |
|---|----------|----------|---------|-----|
| 1 | Low | `krawczyk_cert.py:1305` (`verify_certificate_text`) vs `certify.c:2712` (`read_line_strict`) | Python `--verify` splits with `str.splitlines()`, which silently accepts CRLF; the C11 verifier rejects CR bytes. No bypass (both recompute from specs), but the two verifiers are not byte-equivalent on line-ending edge cases. | Reject `\r` explicitly in Python before `splitlines()`, or document the difference. |
| 2 | Low | `krawczyk_cert.py:620-624` | On the debonding branch the debond/crush switch is guarded only by `u2 + r < 1`, not by an explicit `u1−u2` vs `L0.hi` inequality. This is mathematically sufficient (crushing-branch solutions require `u2 = 1`), but the reasoning is undocumented. | Add a one-line comment citing that `u2 = 1` is necessary for crushing. |
| 3 | Low | `README.md:88` | "All 12 structural sections … are certified" — sections 09–11 are `KINK_STRADDLING`, not `CERTIFIED_SMOOTH` (the table does clarify). | Reword to "all 12 sections are certified (9 smooth, 3 kink-straddling)". |
| 4 | Low | `test_mutations.py:142` | The `math.h` banned-token regex lacks a word boundary (`re.escape("math.h")` lets `.` match any char). Effective in practice; cosmetic. | Use `math\.h`. |
| 5 | Low | `krawczyk_cert.py:1489-1493` | `--verify` catches `ValueError`/`OSError`/etc. but not `MemoryError`/`RecursionError`; DoS-only, not a verification bypass. | Optionally catch `Exception` broadly in `main`. |

**Confirmation summary:** (1) math/4D lift/regime checks/kink logic — sound; (2) C11 exact arithmetic and verifier — sound, fail-closed; (3) no verification bypass, mutation suite non-tautological; (4) claims match artifacts, no leaks or overclaims beyond note #3.