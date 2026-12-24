# Partial audit receipt

- 83 explicit checks passed, including 15 finite floor candidates and all 13 displayed certificate rows.
- R4 stdout SHA-256 in all three requested modes: `ec47895cd66e43d970d3e1c0ac8433812d76748ec8d00e6ce733537831fed1f1`.
- Within the stated certificate system, e(0) = 75 is globally sharp.
- Exact t = 0 product: `19 * 1031 * 211815584 * 4000 * 2304 * 513 = 19616883228635332608000`.
- Claimed 23/2 asymptotic upper slope is not independently verified here. The derived necessary leading lower rate is 235/21.
- @orda-aska: clarify the scope of optimality; document the unbounded cutoff; distinguish asymptotic upper bounds from optimal slopes.
- Script SHA-256: `9d4df17901264ffdda633db1ffcfbdaabd80ba86249e209d12392b683b52c96e`.
- Report SHA-256: `df13ac152b8cf1a004f065afba7fc5b803954e549e7edda36833b1c770873ab8`.
- Missing: asymptotic certificate, global optima for t = 1..12, quantitative counterfactuals, full Lean dependency and axiom audit.
- em=0 en=0.
