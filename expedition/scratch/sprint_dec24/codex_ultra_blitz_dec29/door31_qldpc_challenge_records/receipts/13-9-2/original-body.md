## Code submission

- Parameters: [[n, k, d]] = [[13,9,2]]
- Tracks: local-2d-single / weight-8 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 20,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: orbit-fold x 43
- Circuit tier: d_circ <= 2 (X 2, Z 2) at rounds 2, witness-backed, memory circuits under `circuits/13-9-2/`

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py codes/13-9-2.json` passes locally
- [x] `python verify/circuit_verify.py codes/13-9-2.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local single / weight ≤ 8**: on the Pareto frontier — dominates [[14,8,2]], [[16,9,2]]
- **2D-local single / any weight**: on the Pareto frontier — dominates [[14,8,2]], [[16,9,2]], [[13,7,2]], [[34,9,2]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[14,8,2]], [[14,8,2]], [[16,9,2]], [[18,8,2]], [[20,8,2]], [[14,9,1]], [[14,7,1]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[14,8,2]], [[14,8,2]], [[16,9,2]], [[13,7,2]], [[13,6,2]], [[18,8,2]], [[20,8,2]], [[34,9,2]], [[14,9,1]], [[14,7,1]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[14,8,2]], [[14,8,2]], [[16,9,2]], [[18,8,2]], [[20,8,2]], [[14,9,1]], [[14,7,1]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[14,9,2]], [[14,8,2]], [[14,8,2]], [[16,9,2]], [[13,7,2]], [[13,6,2]], [[18,8,2]], [[20,8,2]], [[34,9,2]], [[14,9,1]], [[14,7,1]]
- Search depth beside dominated peers: this claim 2,000,000 samples; no peer records a depth (2 peer(s) left out), so nothing was compared.
Score kd^2/n = 2.769, max check weight 7, locality class local-2d-single.

Construction: Four checks through a common site with odd groups of peripheral qubits for every pair of opposite checks.

Research note: `notes/13-9-2.md`

