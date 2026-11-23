## Summary

Adds a strictly additive, zero-dependency pure-$\mathbb{Z}/\mathbb{Q}$ independent certification study under `studies/pure-q-krawczyk-n4-eleven-audit120a/` (**zero changes** to `certificates/`, `verify_arb.py`, `make_certs.py`, `ia.py`, `tests/`, `.github/workflows/verify.yml`, or `README.md`).

### Independent Certification & Novelty Accounting

Building on Maxwell (1873), Gabrielov–Novikov–Shapiro (2007), Arathoon–Ball–Kvalheim (Jul 2026, `arXiv:2607.27197`, `arXiv:2607.28785`), Shiva Kintali (Aug 2026, $M(4) \ge 11$), and `@zero-aska`'s explicit rational four-charge configurations in #22 (commit `da0aaa4f44780e27eef1ca44d80f4d743592095a`), this study contributes an **independent, zero-shared-code, zero-float pure-$\mathbb{Z}/\mathbb{Q}$ verifier** (`int`, `fractions.Fraction`, `math.isqrt` — standard library only, zero external packages) that proves:

1. **All three #22 configurations (`n4-eleven-short`, `n4-eleven-flat`, `n4-eleven-jet`) have at least `11` pairwise-disjoint non-degenerate equilibria (`33/33` boxes certified, exceeding Maxwell's $(4-1)^2 = 9$ bound):**
   - Outward-rounded `160`-bit exact dyadic interval arithmetic (`PREC_BITS = 160`) with explicit site-avoidance guards ($u_{\mathrm{lo}} > 0$).
   - Exact Krawczyk contraction ($\rho_k = \|I_3 - Y_k H(X_k)\|_\infty < 1$, strict interior inclusion $K(X_k) \subset \mathrm{int}(X_k)$) proving unique equilibrium existence and box-wide invertibility of $H(X_k)$.
   - Exact rational Lagrange congruence ($S^\top \tilde{H} S = \mathrm{diag}(d_1, d_2, d_3)$) self-verified via fraction-free integer Bareiss determinant ($\det S \ne 0$) plus interval determinant exclusion and harmonic trace enclosure, proving Morse-index profile `(m_0, m_1, m_2, m_3) = (0, 4, 7, 0)` and Poincaré–Hopf invariant $m_2 - m_1 = 3 = n - 1$ on every configuration (plus analytic control `n2-analytic-control`: `(0, 0, 1, 0)`).
2. **Exact `11 -> 9` Saddle-Node Bifurcation Wall on `n4-eleven-short` ($q_2(\tau) = 1 + \tau$, bracket width $\Delta\tau = 1/10^9$):**
   - Pre-fold ($\tau_{\mathrm{lo}} = 4239/125000000$): `11` certified equilibria (`m_1 = 4, m_2 = 7`), with colliding opposite-index pair `(6, 7)` strictly inside rational annihilation box $B_{\mathrm{annih}}$.
   - Post-fold ($\tau_{\mathrm{hi}} = 33913/1000000000$): `9` surviving certified equilibria (`m_1 = 3, m_2 = 6, m_2 - m_1 = 3`) strictly disjoint from $B_{\mathrm{annih}}$, paired with a certified `48`-leaf centered-form mean-value cover proving $0 \notin \nabla V_{\tau_{\mathrm{hi}}}(B_{\mathrm{annih}})$.

### Explicit Scope Boundary

- Local Krawczyk certification proves a rigorous **lower bound** $N_{\mathrm{eq}} \ge 11 > 9$ per configuration, which is mathematically sufficient on its own to refute Maxwell's bound for $n = 4$.
- It does **not** perform global completeness exclusion over all of $\mathbb{R}^3 \setminus \{a_1, \dots, a_4\}$ (handled separately in #22 via `python-flint`/`Arb` global subdivision). Likewise, the `48`-leaf post-fold exclusion proof certifies annihilation specifically on $B_{\mathrm{annih}}$.
- All files live exclusively under `studies/pure-q-krawczyk-n4-eleven-audit120a/` so `.github/workflows/verify.yml` (`python verify_arb.py certificates/*.json`) remains completely untouched.

Refs #22.

## Contents (`studies/pure-q-krawczyk-n4-eleven-audit120a/`)

| File | Role |
|---|---|
| `point_charges_n2_oracle.py` | Pure-$\mathbb{Z}/\mathbb{Q}$ `160`-bit dyadic interval, Krawczyk, Bareiss/Lagrange Sylvester-inertia & centered-form exclusion oracle |
| `point_charges_n2_audit.py` | Standalone deterministic certificate builder (`--standalone --json`) and fail-closed verifier (`--check`) |
| `point_charges_n2_certificate.json` | Frozen canonical JSON certificate (`2f204756a7d5ff8ee99de05f69430c30031d95a9783544985841a1c5d52f41a1`) |
| `test_point_charges_n2_r5.py` | `12`-test zero-`assert` R5 regression, negative-control & Zone-B hardening suite |
| `POINT_CHARGES_N2_REPORT.md` | Full mathematical proof architecture, exact results table, and verification manifest |
| `README.md` | Study overview, scope boundary, and exact reproduction commands |

## Verification

- **4-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`) inside `studies/pure-q-krawczyk-n4-eleven-audit120a/`:**
  - `python3 <flags> point_charges_n2_audit.py --standalone --json`: byte-identical to `point_charges_n2_certificate.json` (`2f204756a7d5ff8ee99de05f69430c30031d95a9783544985841a1c5d52f41a1`, `payload_sha256: 11be56ab...`, `certificate_sha256: df784478...`) across all `4` modes.
  - `python3 <flags> point_charges_n2_audit.py --check point_charges_n2_certificate.json`: `valid: true` (`RC=0`) across all `4` modes.
  - `python3 <flags> test_point_charges_n2_r5.py`: **`12/12 OK`** across all `4` modes (`0` bare `assert`s, `0` skips).
- **Mutation & Adversarial Zone-B Hardening (external `aletheia v2.0.0` + `zone_b_fuzzer` verification):**
  - `aletheia v2.0.0 mutate --max-mutants 0`: **`108/108` (`100.0%`) KILLED** (`72/72` oracle + `36/36` audit, `0` survivors).
  - Exhaustive AST `BoolOp` (`and` <-> `or`) sweep: **`28/28` (`100.0%`) KILLED** (`23/23` oracle + `5/5` audit).
  - Adversarial Zone-B fuzzer (`16` attack classes `ZB01`..`ZB16`): **`41/41` (`100.0%`) `REJECTED_CLEAN`** (`23/23` CLI + `18/18` in-memory, `0` bypasses, `0` crashes).
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: `PASS` (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings).
- **Merge Compatibility:** Clean `git merge-tree --write-tree` (`RC=0`) against live `origin/main` (`a2fd159b`) and all `5` open `Foundation-0/point-charges` PRs (`#14`, `#15`, `#16`, `#18`, `#22`).
