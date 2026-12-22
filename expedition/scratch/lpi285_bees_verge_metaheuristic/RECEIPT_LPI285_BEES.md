# RECEIPT LPI-285 | Verge-BeeACO
**Verdict: PARTIAL.** Both theorems hold; strict dominance is **falsified**. The braid beats both parents only on Suite C, never loses significantly, and never significantly beats oracle-guided greedy.
- **Theorem 1 (soundness):** proved; 4,001 exact checks + 22 tamper checks. PSD decision agrees with shipped Verge 400/400.
- **Theorem 2 (separation on G(K,s)):** proved; 1,089 exact checks. ACO >= (1-2^-n)(n/2)^n at K=1; Bees >= (B^-K - 1)/2; braid <= (6/5)K s(2s^2+2s+1).
- **Scope:** idealised radius-1 models. Bees needs a trap in every block (plain separability is easy for it). The proof uses only abandonment + closed-block retention.
- Self-test total: 5,729 exact checks, all pass.

20 held-out seeds, 4,000 evaluations each. Cells: solved/20, median score. D: median best defect.
| Solver | A SOS/PSD | B syzygy | C Schur | D null |
|---|---|---|---|---|
| random_uniform | 0, 4952.5 | 0, 6000 | 0, 5473 | 7 |
| verge_greedy_local | 6, 4101 | 6, 4750 | 19, 770.5 | 7 |
| aco_mmas_hcf | 3, 4298.5 | 1, 5000 | 1, 4321.5 | 7 |
| aco_physarum | 0, 4267 | 0, 5000 | 2, 4222 | 7 |
| bees_canonical | 6, 4125.5 | 8, 4500 | 9, 4210 | 7 |
| bees_no_abandon | 3, 4245.5 | 3, 4500 | 8, 4210 | 7 |
| bees_no_shrink | 3, 4200 | 4, 4500 | 1, 4222 | 7 |
| verge_bee_aco_full | 11, 2747.5 | 3, 4500 | 17, 1044 | 7 |
| verge_bee_aco_no_antipher | 7, 4085 | 3, 5000 | 13, 1034.5 | 7 |
- **Braid significantly better than (Holm, m=40):** A: random, MMAS, Physarum, bees_no_shrink. B: random only. C: all except greedy and no_antipher.
- **SURVIVES_HOLM (C only, supplementary family m=20):** exact oracle coupling; neighbourhood shrink (in braid).
- **DECORATIVE_KILL:** abandonment (Bees and braid), shrink (Bees), anti-pheromone, component pheromone (ablated jointly with closed-block retention). Means no effect detected, not zero effect.
- **DESTRUCTIVE_INTERFERENCE:** none significant; null suite clean (0/15). Pheromone layer trends harmful on B in exploratory fresh seeds (13/40 vs 25/40 without it).
- **Bridge G(16,8), descriptive:** braid 13/20, both parents 0/20, braid without shrink 20/20.
- proto sha256 `ed2c6881e521591124ca6cbdc4cbb21fb3b8c151d49ac052939c37e9a2f108f5`
- bench sha256 `5e1709e18a420d157a7159caf9f3245f79c3570eeeccb6ff57191f50d98e5f97`
- **R4 PASS**, 3 modes identical, self-test stdout sha256 `890ea8e18ec0068ba5faf1524f062ed2ecc0ad5d4228feb00ec20ad7de158600`; no bare asserts.
- Bench deterministic sha256 `9a35afebb61ee50e94257d8d1d27f9fbb5e6d386fc2615ade7ce0c9bd2a7a6d3` (reproduced under `-O`).
