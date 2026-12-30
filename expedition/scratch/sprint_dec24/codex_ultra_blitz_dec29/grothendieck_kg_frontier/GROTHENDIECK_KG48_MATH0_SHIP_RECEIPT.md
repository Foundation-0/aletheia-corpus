# Grothendieck K_G(4..8) math0 Ship Receipt

- **PR URL:** https://github.com/Foundation-0/math0/pull/502
- **Commit SHA:** cf5c5997e9d989eb7142a209a27f365d3103d03a
- **Branch:** feat/grothendieck-kg-4-to-8-exact-bounds
- **File count:** 12 (11 + SHA256SUMS)
- **SHA256SUMS pass:** 11/11 OK (staging + fresh clone)
- **3x R4 parity SHA-256:** e8768581dd906055d5676ba28d09d0e0bb46eea29ea881165b5b450309acce0d (byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`)
- **Mutation kill:** 76/76 rejected, 0 survived (includes tail-enclosure + parameter-table mutations)
- **audit_arithmetic.py:** All 81 division sites returned exact Fractions
- **apros gate:** README.md 0/0, REPORT.md 0 failures (39 A8 paragraph-length warnings inherent to mathematical prose), PR body 0/0, live PR body re-fetch 0/0
- **F1 fix:** check_tail now uses mu_lo**2 (lower enclosure), all 5 certificates pass
- **F2 fix:** Both K_G(4) benchmarks included (Marseille 9624375*pi^2/63093368 and physics-commons#4107 9563625*pi^2/62681888)
- **F3 fix:** Docstring matches REPORT.md, parameter table cross-check added, broken r4_*/search links removed, zero /home/ paths, zero forbidden IDs, zero vendor names, zero bare asserts, zero em dashes
- **Certificates:** cert_dual_{4..8}.json.gz byte-identical to audited originals
- **Stage dir deletion:** [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/grothendieck_kg48_math0_ship/ deleted and confirmed
