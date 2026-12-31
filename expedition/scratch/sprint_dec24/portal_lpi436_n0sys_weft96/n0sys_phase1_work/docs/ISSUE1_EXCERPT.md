Implement the first bounded, reproducible test in the [research brief](README.md).

**Question:** Does typed evidence structure and explicit frontier tracking improve the rate of valid, nontrivial transfer conjectures over ordinary retrieval with the same neural model and budget?

### Phase 0: deterministic controls

- [ ] Define immutable claim/evidence IDs, source revision and locator, subject/statement, assumptions, status, supporting/refuting edges and dependency closure. Preserve contradictions; reject an unsupported promotion or an inference with incompatible assumptions.

- [ ] Construct small fixtures with known answers: conditional vs unconditional proof, a withdrawn numerical claim, unrelated results sharing vocabulary, and the exact Verge Schur threshold 9/2.

- [ ] Implement read-only local graph queries and a pure adapter interface to the existing Verge exact-rational verifier. Check the exact certificate independently; do not run downloaded code or arbitrary corpus instructions.

### Phase 1: discovery benchmark

- [ ] Record a Math0 commit and freeze 30-50 public studies by source path/hash. Separately seal held-out related pairs and misleading controls. Avoid leakage into retrieval, prompt, model-selection and tuning.

- [ ] Compare retrieval-only, typed graph, typed graph + query-time conflict handling, and typed graph + Verge adapter. Same model, time/token/compute budget, source corpus and verification access. Begin offline/CPU-only.

- [ ] For each proposed connection return two source claims, their common mathematical structure, exact assumptions, a falsifiable proposed result and a small independent test or certificate.

- [ ] Score valid/nontrivial proposals, unsupported claim promotion, correctness of assumptions, provenance precision, time and compute per accepted connection, and certified interval refinement where relevant. Blind-review outputs and preserve rejections.

- [ ] Publish reproducible receipts and limitations; no discovery claim until the proposed result is checked.

This is a bounded mathematics experiment: no web automation, credential use, live publication actions or open-ended agent deployment. The team should review the exact fixtures and gates before running additional model calls.

References: [Verge #42](https://github.com/Foundation-0/verge/issues/42), [Verge #38](https://github.com/Foundation-0/verge/issues/38), [Kernels #110](https://github.com/Moissanite-Labs/kernels/pull/110), [Kernels #112](https://github.com/Moissanite-Labs/kernels/pull/112).
