## Code submission

- Parameters: [[n, k, d]] = [[76,13,5]]
- Tracks: local-2d-bilayer / weight-6 (computed by the verifier from H and the layout)
- Distance confidence: X: upper_bound, Z: upper_bound
- Local search depth: RIS 20,000 trials per side; accelerator 2,000,000 trials per side at pair depth 8; gate stages before the RIS battery: none applies
- Circuit tier: d_circ <= 5 (X 5, Z 5) at rounds 5, witness-backed, memory circuits under `circuits/76-13-5/`

Family tag: other (a self-declared filter, never used for ranking).

### Checklist
- [x] One JSON file under `codes/`, conforming to `schema/code.schema.json`
- [x] Distance witness(es) included for each reported side
- [x] `python verify/qldpc_verify.py codes/76-13-5.json` passes locally
- [x] `python verify/circuit_verify.py codes/76-13-5.json` passes locally
- [x] Construction and references filled in under `provenance`
- [x] Checked against the current board by exact fingerprint and WL signature, local-Hadamard images included: no equivalent entry

### What frontier does this advance?
(Computed by `qldpc submit` against the current board; review and edit.)
- **2D-local bilayer / weight ≤ 6**: on the Pareto frontier — dominates [[76,13,4]], [[76,13,4]], [[77,13,4]], [[76,12,4]], [[77,12,4]], [[78,12,4]], [[76,11,4]], [[77,11,4]], [[78,11,4]], [[100,8,5]], [[251,13,5]], [[252,13,5]], [[168,12,4]]
- **2D-local bilayer / weight ≤ 8**: on the Pareto frontier — dominates [[76,13,4]], [[76,13,4]], [[77,13,4]], [[76,12,4]], [[77,12,4]], [[78,12,4]], [[76,11,4]], [[77,11,4]], [[78,11,4]], [[100,8,5]], [[251,13,5]], [[252,13,5]], [[168,12,4]]
- **2D-local bilayer / any weight**: on the Pareto frontier — dominates [[76,13,4]], [[76,13,4]], [[77,13,4]], [[76,12,4]], [[77,12,4]], [[78,12,4]], [[76,11,4]], [[77,11,4]], [[78,11,4]], [[100,8,5]], [[251,13,5]], [[252,13,5]], [[168,12,4]]
- **unrestricted / weight ≤ 6**: on the Pareto frontier — dominates [[76,13,4]], [[76,13,4]], [[77,13,4]], [[76,12,4]], [[77,12,4]], [[78,12,4]], [[76,11,4]], [[77,11,4]], [[78,11,4]], [[100,8,5]], [[251,13,5]], [[252,13,5]], [[168,12,4]]
- **unrestricted / weight ≤ 8**: on the Pareto frontier — dominates [[76,13,4]], [[76,13,4]], [[77,13,4]], [[76,12,4]], [[77,12,4]], [[78,12,4]], [[76,11,4]], [[77,11,4]], [[78,11,4]], [[100,8,5]], [[251,13,5]], [[252,13,5]], [[168,12,4]]
- **unrestricted / any weight**: on the Pareto frontier — dominates [[76,13,4]], [[76,13,4]], [[77,13,4]], [[76,12,4]], [[77,12,4]], [[78,12,4]], [[76,11,4]], [[77,11,4]], [[78,11,4]], [[100,8,5]], [[251,13,5]], [[252,13,5]], [[168,12,4]]
- Gain over [[76,13,4]] w=5 76-13-4-b.json, [[76,13,4]] w=5 76-13-4.json is on d alone; matched-depth peer audit (`research/audits/leader_audit.py pair`): credible: both claims held at matched depth -- the gain survives; 2,000,000 trials per seed, seeds 51, 52, pair depth 10
- Search depth beside dominated peers: this claim 2,000,000 samples; peers (samples survived): 78-11-4 (d=4) 2,100,000, 251-13-5 (d=5) 2,000,000, 76-11-4 (d=4) 2,000,000; 4 peer(s) record no depth and are left out.
Score kd^2/n = 4.276, max check weight 5, locality class local-2d-bilayer.

Construction: Puncture X checks at qubit 25 of codes/77-14-5.json, discard affected Z checks, compact indices and promote three weight-five Z logicals. The parent derives from codes/80-18-5.json.

Research note: `notes/76-13-5.md`

