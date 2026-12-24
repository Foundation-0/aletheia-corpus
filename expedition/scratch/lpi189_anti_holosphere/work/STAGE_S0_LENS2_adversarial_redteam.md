# STAGE S0 — Lens 2: Adversarial Red-Team of Fork A (Tooling Imprint Cancellation)

Independent adversarial lens on `STAGE_S0_FORK_MISTRAL_TOOLING.md` (Fork A). Purpose: attack the
fork's method and conclusions before they harden into bedrock. This lens did not re-run the
benchmark; it audits its design against the live tool sources.

## A. Attacks on fidelity (strongest first)

1. **The dense channel is a proxy, not the live path.** Fork A's "unmodified" dense channel is an
   exact integer term-count cosine; the live tool embeds with torch and $L^2$-normalizes
   (`tools/epistemic_rag_graph.py:1593`) and scores with `cosine_i16_exact`
   (`tools/epistemic_rag_graph.py:1209`). Neural embeddings can carry holospheric bias that a
   term-count proxy structurally cannot see (semantic similarity without shared tokens). Fork A's
   `Delta_ns = 7/120` is therefore a **lower bound candidate**, not an upper bound: the true live
   imprint could be larger. Trust boundary: hand-rolled proxy vs live neural path.
2. **The FTS channel is a proxy.** Live retrieval uses SQLite FTS5/BM25
   (`tools/epistemic_rag_graph.py:1532`); Fork A uses exact term density
   `Fraction(overlap, doc_len)`. BM25's IDF component is unmodeled; rare-token queries behave
   differently live.
3. **The Stage-3 Law-5 anti-smuggle gate is unmodeled.** Live queries pass hits through
   `classify_law5_gate` (`tools/epistemic_rag_graph.py:897`); Fork A retrieves raw top-12. The gate
   may filter or promote holospheric nodes live, in either direction.
4. **The W5 portal anchor injection was measured (3/7 holospheric anchors,
   `tools/portal_ingest_interpose.py:32`) but not retrieval-benchmarked.** Fork A's own G3
   higher-order-residuals section flags this; the red-team upgrades it: until the anchor path is
   benchmarked end-to-end, the total tooling imprint is **underestimated by an unknown exact
   amount**.

## B. Attacks on the metrics

5. **Tag-metric saturation.** With `115/233` of the corpus holo-tagged, the HOLO_TAG top-12 metric
   is near its ceiling in both variants (`23/40` vs `17/30`); its `Delta_ns_tag = 1/120` is
   uninformative noise around saturation, and Fork A says so — but the saturation number itself
   depends on the enrichment step (`tools/epistemic_rag_graph.py:1072`) re-tagging node text, so
   it measures the *builder*, not the shipped index tags alone. Both readings are defensible;
   they answer different questions and Fork A should state which one `115/233` answers.
6. **Content-lexicon breadth.** The HOLO_CONTENT regex includes `e8`, `stereographic`,
   `astrolabe`; a node about the Moscow papyrus frustum or an astrolabe treatise can trip the
   classifier without being sphere/Cayley content. Direction of bias: inflates both variants
   roughly equally, but per-query noise at n=10, k=12 is large (single-query swings of 2-3 hits
   are visible in Fork A's own table, e.g. the Fisher-Rao row 1 vs 3).
7. **Small-sample exactness.** All deltas are exact rationals, but exactness of arithmetic is not
   statistical power: `7/120` rests on 10 queries x 12 slots. A single query flip changes
   `Delta_ns` by `1/10` of a slot-rate step. The preregistered T-1 kill gate (k=24, 40 queries)
   is the correct response and should be treated as mandatory, not optional.

## C. Attacks on the interpretation

8. **"Geometric control exactly intact" cuts both ways.** `Delta_g = 0/1` is consistent with
   Fork A's reading (imprint indistinguishable from relevance on geometric queries) but also with
   the weaker reading that the cancelled variant simply retrieves the same nodes for different
   reasons. Fork A's Q3 collision-line claim (imprint and relevance indistinguishable inside
   geometric queries) is an interpretation layered on one exact zero; it should be tagged as
   conjecture-grade (cf. metatheorem target M-1), not measurement-grade.
9. **Query-set authorship.** Fork A authored all 20 queries. An adversary could author queries
   that maximize or minimize the measured delta (e.g., loading non-spherical queries with
   `coprime`/`divisor` tokens guarantees holo-hub fingerprints). The query list is published in
   the output JSON, which mitigates this, but independent query authorship (the sibling forks)
   is required before any cross-family claim.
10. **Single model family.** This lens and Fork A are one family; SOP-27 G6 multi-family coverage
    is only satisfied at the treatise level when the sibling blinded forks are merged. Any
    "VERDICT=PASS" at this stage is stage-local.

## D. What would falsify Fork A

- A live-path run (real SQLite DB + real dense backend) showing `Delta_ns <= 0` on the same
  20 queries falsifies the retrieval-level imprint claim.
- Exact document-frequency computation showing holo-hub tags are *not* explained by token
  frequency (falsifies lemma target L-1 and weakens the saturation mechanism story).
- An end-to-end portal-ingest benchmark showing anchor stripping changes retrieval by
  `> 7/120` on non-spherical queries (would move imprint mass from the rag_graph path to the
  portal path and require re-attributing Fork A's delta).

## E. Verdict of this lens

Fork A's **ontology-level** findings (hardcoded hubs, anchors, weights; exact citations C1-C46)
are direct textual facts and survive this red-team unchanged. Its **retrieval-level** delta
(`7/120`) is exact-but-proxy-bound and small-sample; treat as a preregistered lower-bound
candidate pending the live-path run and the T-1 kill gate. Its **Q3 collision-line**
interpretation is conjecture-grade. No factual errors found in citations; two over-claims
flagged (items 6 and 8).
