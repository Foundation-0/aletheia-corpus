# LPI-28 · Wave 3D-1 · 2026-12-11 · Synthetic railing BOM
Local [REDACTED_SECRET:unix_home_path]/Projects/astra-w3d-railing-bom @ f8aa0cf499a0f592233f991f97e0edb08e7594cf. No remotes, Lean builds, GPU or paid APIs.
Replay with `make demo && make test`. See README.md, RESULTS.md and examples/review.html.
```text
n = ceil(max(s*d/P, s*h/(G+a)))     (glass)
span = s*d/n
sum(p[i] for i in B) + (|B|-1)*kerf <= stock
lower <= OPT <= upper = len(bars)
gap = (upper-lower)/lower  (0 for empty demand)
T = sum_i amount_i
cents = [floor(100*L), ceil(100*U)]
sum_i Δ$_i = T_B - T_A
Δcost ∈ [L_B - U_A, U_B - L_A]
apply(A,delta) = B
apply(B,inverse(delta)) = A
```
Seed 0x3d1dec11 · 224 multi-balcony/stair/gate pairs · 471 quotes · 611 regimes · 1,222 evaluations · 19,552 line amounts.
3,928 C-checked plans · 3,925 minima · 3 forced zero-budget gaps (1/2) · 44 searches · 41 stronger bounds · 1,644 DP and 1,172 uniform checks.
224 round trips · 448 directions · 2,464 changed rows · 224 dangling, 112 duplicate, 224 note and 1 stock-gap flags.
24/24 output mutants killed · 15 invalid jobs and 4 corrupt patches rejected · 6 valid / 16 invalid direct C tests · zero bare assertions.
Byte-identical stdout for -I -B, -I -O -B, -I -B -W error. CPU 32.884 / 32.463 / 41.294 s, wall 167.010 s total, max RSS 22,624 KiB per process.
Rev B USD [62827381/16000, 576017371/144000] → $3,926.71–$4,000.13, 3 unresolved. Interior regression endpoints $4 each, full range $3–$6.
Law-4 caveats · exact within declared scope, one stock length per SKU, between-cut kerf and shared scale. No protection against absent source work.
Estimator review required. Synthetic inputs only. No compliance or structural signoff. Four views, 204 linked parts, simulated JS only. Human <60 s unmeasured.
```text
fdb44be50420ce469b3fef222893c7dc56b8d6f07ffb97aab198cee3337c10e7  SHA256SUMS
fa2578e542546f1863706593733a1e1eb37ccdfbc859dc809bf09c1db73bcd54  railing_bom.py
65fb2f12d9958d9b0425b23f75c98791c9eb7683a70d47744262cb921309ae48  cutting_stock.py
d6d5a5b7c09bc5c28042f47f4fac308e99a2704146cc5ea5776ba59ddaa0d5ff  cut_check.c
c849a10669d783e4d87e6737f3e189c7e7631de8e17514cd9694da1d377a0eae  revision_audit.py
6e26f41ab477c55e1323cea29016af3005d78da7b7d9593b022f10f4d5e2a3d7  render_review_sheet.py
51ef84d2f3e163abd9b87c17f8449a6ed5c50b3db04acbca2ba651eb3406b2e3  verify.py
6d1aea8478853243ab69c801367e4af674d979d3bfefc5a569b31572bc7f824d  evidence/verification.stdout
83e029537b0ffdcb9511f069beb127fcadd440096a393b4cbe0d36f4fc9a2c5f  examples/review.html
```
