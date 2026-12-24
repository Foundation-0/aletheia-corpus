# LPI-293 Phase 1 Receipt — Historical Exact-Operator Catalog

- Output: `HISTORICAL_OPERATOR_CATALOG.json` (schema `lpi293.historical_operator_catalog.v1`, 24-tag controlled feature vocabulary embedded for bitmask encoding).
- Historical operators cataloged: **59** — bayt-al-hikma 28, hist0ria 13, hist0ria-dead-branch-operators 12, bayt-zij-b50 3, islamic-scientific-heritage-text 3 (metadata/index level only; no raw dumps read).
- Century span: 18th c. BCE (Plimpton 322) to 20th c. CE (Hurwitz/DWT atlas entries); 47/59 carry Lean4 or exact-rational (R4) machine verification.
- Modern frontier classes cataloged: **18** (odd-girth, Clebsch 2K_2, spectral Turan rank-3, union-closed, 3D Gram envelope, rank-4 frontier, Maxwell caustic 6->4, N=5/7/8 charges, incentre fractal + quadrilateral maps, copositivity/fibre pricing, H_a=H+aI, Hadamard rotation, SO(3) Gram, SGQ4/P537, bare-metal C++ diffusion, F_p finite-difference lifting, trace-one axial) — same 24 tags, zero private repo names.
- Top 5 dead-branch / unopened-door candidates:
  1. `tusi_cubic_margin` (Sharaf al-Din al-Tusi, 12c): extremum-as-classifier SOS identity `(x-2a/3)^2(x+a/3) >= 0` — direct ancestor of the trace-one Gram axial envelope; quartic/rank-4 lift unopened.
  2. `haytham_reflection_hyperbola_quartic` + `haytham_ferrari_resolvent_mod3` (Ibn al-Haytham, 11c): circle∩hyperbola specular quartic with mod-3 resolvent irreducibility — Galois stratification of caustics never pursued.
  3. `kashi_cancellation_bitwidth_wall` (al-Kashi, 15c): measured bit-loss wall (54/64 bits at k=26/31) — a precision-wall operator with no higher-order (quartic correction) extension.
  4. `karaji_samawal_laurent_valuation`: archimedean sum 283/4 provably breaks the ultrametric inequality — a ready-made noncommutative_obstruction witness.
  5. `kindi_doubling_scale_gromov_split` (al-Kindi, 9c): 2-adic tree delta=0 vs C4 cycle delta=1 — discrete metric split pointing at the incentre-fractal branch.
- SHA-256 (`HISTORICAL_OPERATOR_CATALOG.json`): `930e9c46a0a670b10e5c9d1d58a56c9ff730c0096e3072ee6d60e6f83b28907d`
- Validation: `python3 -I -B -m json.tool` passes (valid JSON); all feature tags within the 24-tag vocabulary; `__pycache__` count: 0.
