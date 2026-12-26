# Claims Ledger (`CLAIMS.md`)

Every substantive technical claim for `dimension-omega-singularity` (`v5.4.0`) is listed below with its epistemic tier, verification command, evidence artifact, and explicit refutation criterion.

## Epistemic Tiers

- **`program-audited`:** Deterministically verified by automated static checks (`scripts/verify.mjs`) on the current commit.
- **`indicator-only`:** Real-time browser mathematical operators and UI telemetry proxies; explicitly **not** evidence of consciousness, sentience, biological life, or physical quantum computation.
- **`unverified-in-ci`:** Runtime browser WebGL2 FPS/GPU measurements that require a live WebGL2 GPU browser session rather than headless Node.js CI.

## Scoped Claims

| ID | Epistemic Tier | Scoped Claim | Verification Command | Artifact | What Would Prove Us Wrong |
|---|---|---|---|---|---|
| C01 | `program-audited` | All inline `<script>` blocks in `index.html`, `quantum_neural_manifold_3d.html`, and `studio.html` parse as syntactically valid JavaScript under Node.js `vm.Script`. | `node scripts/verify.mjs` | `index.html`, `quantum_neural_manifold_3d.html`, `studio.html`, `scripts/verify.mjs` | Any `SyntaxError` thrown during `vm.Script` compilation of any inline `<script>` block. |
| C02 | `program-audited` | `index.html` and `quantum_neural_manifold_3d.html` are byte-identical mirrors, and the declared version in `VERSION` (`5.4.0`) matches `CHANGELOG.md` and `CITATION.cff`. | `node scripts/verify.mjs` | `VERSION`, `CHANGELOG.md`, `CITATION.cff`, `index.html`, `quantum_neural_manifold_3d.html` | Any byte diff between the two HTML workbenches or any version mismatch across metadata files. |
| C03 | `program-audited` | The catalog inside `index.html` defines 60 domains across the three paired Markdown reports (`#0001`–`#3000`), and the repository contains zero tracked local drive-letter or user-home filesystem paths. | `node scripts/verify.mjs` | `index.html`, `*_REPORT.md`, `scripts/verify.mjs` | Missing domain IDs in the catalog array or any local filesystem path leak detected in tracked text files. |
| C04 | `indicator-only` | Consciousness-indicator, biological, metabolic, and quantum-inspired routines inside `index.html` are purely classical floating-point browser visualizations and diagnostic telemetry proxies. | Inspect `index.html` and `LIMITATIONS.md` | `index.html`, `LIMITATIONS.md` | Any claim in live docs asserting phenomenal sentience, biological life, or quantum-hardware speedup. |
| C05 | `unverified-in-ci` | Interactive 60-FPS rendering and WebGL2 shader execution require a WebGL2-capable GPU browser; headless Node.js CI verifies JavaScript syntax and structural invariants only, not GPU frame rate. | Open `index.html` in a WebGL2 browser via `python3 -m http.server 8080` | `index.html`, `REPLICATION.md` | WebGL2 shader compile/link errors or uncaught runtime exceptions when opened in a modern desktop browser. |
