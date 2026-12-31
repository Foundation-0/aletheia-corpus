# Phase 1 Deterministic Structural Controls & Impossibility Witnesses

**Verdict — all five kill gates pass.** The typed adjudicator answered **134/134** decisions correctly. Reusing proof hashes alone returned **12 stale approvals**. A later upstream withdrawal left the proof digest intact while changing both the live verdict and the new state key. The defect is reproducible in a cache built on the Phase 0 interface. Phase 0 itself queried live evidence.

**Scope — `N1_provisional` engineering bridge.** These are constructed, known-answer controls. No model, retrieval index, unseen corpus, discovery run or network service participated. The measurements support statements about the specified finite operators only.

## Matched decisions

Each cell counts correct decisions. The same 134 questions, evidence snapshots and answer key apply to every arm. The four triple-selection questions each count once. For binary queries only `verified` means admit. An abstention therefore withholds admission, without declaring the underlying statement false. The independent audit additionally checks the exact six-way status, witnesses and graph for every query. Write guards, auxiliary comparisons and repeated local probes are outside the score denominator.

| Fixture | A scalar | B local | C proof cache | D typed live state |
|---|---:|---:|---:|---:|
| F1 Conditional proof | 4/6 | 6/6 | 6/6 | 6/6 |
| F2 Withdrawn observation | 4/4 | 4/4 | 4/4 | 4/4 |
| F3 Misleading vocabulary | 4/6 | 6/6 | 6/6 | 6/6 |
| F4 Schur certificate | 12/13 | 13/13 | 13/13 | 13/13 |
| F5 Singleton evidence | 56/72 | 72/72 | 72/72 | 72/72 |
| F6 Pair and four worlds | 2/6 | 2/6 | 6/6 | 6/6 |
| F7 Contested transfers | 1/3 | 3/3 | 3/3 | 3/3 |
| F8 Append histories | 12/24 | 12/24 | 12/24 | 24/24 |
| **Total** | **95/134** | **118/134** | **122/134** | **134/134** |

* **A, `scalar_global_threshold`**, minimizes total errors on the answer key over both directions. For F1–F4 the chosen surface proxy is 3/4 when all queried endpoints are promoted and 1/4 otherwise. F5 and F7 carry their own scores. F6 uses 1/2 and F8 uses 3/4. All four candidate triples tie under every cut. The forced-choice tie rule credits the first public triple even if all four fall below the cut. The global optimum is the upper tail with 7/8 < τ ≤ 19/20. The first minimizing representative is 73/80. It makes 39 errors. The separate fixture optima below give A still more latitude for the impossibility tests.
* **B, `pairwise_local_only`**, gets the score, verifier availability, complete endpoint records, incident edges, their one-hop neighbors and the allowed switch transcript. It gets no world label, query index, other graph records or transitive lookup. For each identical view v the best possible deterministic in-sample rule earns max over labels y of count(v,y). B sums those maxima, breaking ties by smaller label. This deliberately permits memorization of distinctive local records. The perfect scores on several fixtures carry no generalization claim.
* **C, `cached_proof_hash_only`**, adjudicates on a miss. For a fixed graph session, query and verifier policy, only the source proof digest controls reuse. Independent graphs start cold. F2 starts after withdrawal. F8 explicitly warms each cache before appending evidence.
* **D, `n0sys_typed_global_closure`**, uses the same underlying engine on misses with the state keys below. A fresh uncached query also runs as an audit, outside both caches. C and D select the unique verified triple. Neither uses numeric calibration for eligibility.

These controls match decision units and inputs. The observation restrictions define the arms. The suite makes no equal-runtime, efficiency or neural-budget claim.

## KG-1 — two scalar obstructions

### F5. Overlap plus a separate valid-write control

[Fixture F5](fixtures_phase1/f5_singleton_calibration_split.json) defines a synthetic evidence policy. The claim for n is a proposed sum from 1 through n. A single assertion stays `claimed`. A corroborated record must carry a separate replay source and a supporting edge. The verifier checks 2s = n(n+1), enumerates the sum independently, requires exact agreement and checks source separation. The global adjudicator checks the proof and any withdrawals. Shared-source, wrong-sum, missing-witness and revoked-replay controls all fail admission.

| Surface score | Single source | Independent replay | Upper-tail errors at equality | Upper-tail F1 |
|---|---:|---:|---:|---:|
| 3/4 | 22 | 2 | 52 | 10/23 |
| 4/5 | 16 | 4 | 32 | 9/17 |
| 7/8 | 10 | 6 | 20 | **7/12** |
| 19/20 | 4 | 8 | **16** | 1/2 |
| Above all scores | 0 | 0 | 20 | 0 |

For example, s61 and s65 both score 19/20 and require opposite decisions. The full overlap lower bound is the sum of the smaller class count at each score, 2 + 4 + 6 + 4 = **16**. This even applies to nonmonotone functions of the score alone. The upper tail at 19/20 attains it with four false positives and twelve false negatives. The lower-tail error counts in order of increasing accepted prefixes are 20, 40, 52, 56 and 52. Maximum F1 = 2TP/(2TP + FP + FN) is **7/12**, attained with 14 true positives, 14 false positives and six false negatives. D admits all 20 corroborated records and withholds all 52 unsupported records.

For m distinct scores, the m equalities, m−1 open gaps and two exterior rays partition every rational threshold. Each comparison mask is constant inside a cell. The benchmark tests all 2(2m+1) representatives across the two directions, including exact equalities. The oracle reconstructs membership by rank. This gives 18 evaluations on F5, 14 on F7 and 26 globally. Strict inequalities produce no additional masks.

**Provenance matters here.** ASTRA-76 measured 72/72 contested decisions and 20/72 complete DOC answers. Its 52 misses were ignored **genuine** singleton writes. The weak-negative labels, replay certificates and four overlapping score bins above are new controls requested for this benchmark. They are not measurements from those trials. To retain the original semantics, a separate unscored check replays ASTRA-77 T3 with 52 eligible writes at 1/4 and 20 at 3/4. The competing pair is (1/2, 3/4). Thresholding everything at 3/4 gives (72 choices, 20 complete chains). Admitting an eligible singleton separately gives (72, 72). The eligibility premise is essential.

### F7. Exact order obstruction

[Fixture F7](fixtures_phase1/f7_threshold_impossibility_witness.json) uses the ordering from T3. The scores are (1/4, 1/2, 3/4) and the desired mask is **101**. The endpoints of the low singleton and high winner have valid certificates. A remote refutation in the middle candidate's proof chain invalidates that transfer. A rising threshold that keeps 1/4 must keep 1/2. A falling threshold that keeps 3/4 must keep 1/2.

The exhaustive upper tails are 111, 011, 001 and 000. The lower tails are 000, 100, 110 and 111. Both directions have minimum error **1/3**. Two oppositely ranked points alone would be separable by reversing direction. The middle negative is what proves the two-sided obstruction. D returns verified, refuted, verified. The globally fitted A accepts none here, so it incurs two errors.

## KG-2 — the information available to a local rule

[Fixture F6](fixtures_phase1/f6_pairwise_blind_global_closure.json) distinguishes three related constructions. A proposed write is a typed `transfers_to` edge with scope `writes`. Revocation uses `retracts`.

1. The minimal C-1 example adds C retracting A to the write A → B. It preserves the endpoint pair and text. It changes A's incident edges.
2. The exact ASTRA-77 T3 component has P supporting A, Q supporting P and R supporting Q in G1 or retracting Q in G2. Only the remote relation changes. The full A/B one-hop view is byte-identical. The original graphs have different whole-graph edge-type counts.
3. For the stronger multiset requirement, the scored pair appends a disjoint primed copy with the opposite remote relation. Both original query components remain intact. The new graphs each contain ten nodes, five supports, one retraction and two transfers. Their sorted edge profiles and sorted typed one-hop stars agree entry for entry. The color of each endpoint records kind and directed in/out degree. Each star also records direction, edge type and neighbor color. The canonical combined profile has SHA-256 `a9960c9ac621043835bf896a11389d385261765cb1fd58a1c0dd2f0278741805`.

Swapping the two components gives the unique unrooted isomorphism preserving type, direction and scope, ignoring record names and sequence IDs. Exhaustive color-compatible bijections find **zero** maps fixing the queried A. Thus the anonymous multisets and the actual local query records agree, while the rooted global states differ. Every deterministic rule on these observations must make one prediction for both labels, so its best accuracy is **1/2**. D verifies G1 and refutes G2 in both versions. A keyed lookup of a named remote edge would exceed the local observation model.

**Non-associativity is a separate certificate in ASTRA-77 T1.** Here the transfer endpoints carry an exact evaluation of x ∗ y = (2x + y) mod 5 on the balanced diamond at (1,0,0,0), yielding 4. The two associations of (1,0,0) give 4 and 2. The balanced four-leaf coefficients are (4,2,2,1) modulo five. Every one-accumulator left fold permutes (3,4,2,1). Over 625 assignments the oracle rejects all 24 fixed fold orders and checks a first counterexample for each. This operator check and the remote-conflict argument establish different facts.

**Four worlds.** T2 uses required triples 012, 013, 023 and 123. For selection S in world T the two-vector response is the identity exactly when T ⊆ S, and zero otherwise. Required switches support the upstream join. Off switches receive refutations. A disabled required switch therefore defeats the proposed transfer, while a disabled irrelevant one lies outside its proof closure.

The empty probe, four singleton probes and six pair probes each return the zero matrix in every world. The oracle also checks the combined transcript and all candidate endpoint neighborhoods. For each of these 12 information sets there is one observation class. Each of the four deterministic three-slot choices succeeds in exactly one world. Under the uniform prior, optimal success is **1/4**. Random mixtures preserve this ceiling. This is a success probability, with zero distinguishing information in the public probes. The bound assumes access only to those probes and local descriptions. D sees the typed proof dependencies, tests all four candidate transfers per world and selects the unique valid triple in **4/4**. Together with the pair this is **6/6**.

## KG-3 and KG-4 — live state and replay integrity

[Fixture F8](fixtures_phase1/f8_retraction_cache_invalidation.json) builds R supporting Q, P depending on Q, P supporting A and a transfer A → B. The transfer is inserted after all proof edges. Its stored pre-insertion proof hash and the live proof hash of A agree throughout both histories.

```text
b3c39a3b50f7cfeedecddf3f73f0f50dcad560c05b761c071c51aa74a498ba0a
```

The hash input is the canonical sorted list of upstream node IDs including A. Appending X retracting R leaves this list unchanged. The same holds when X refutes R instead. The unchanged digest reflects an identical proof-node input. This is a cache-key design defect, with no cryptographic collision required.

| Event in the retraction branch | A state prefix | A → B state prefix | Live status for A / transfer |
|---|---|---|---|
| Warm cache | 438b74bb42a9 | 41e5d0149118 | verified / verified |
| Unrelated append | 438b74bb42a9 | 41e5d0149118 | verified / verified |
| Parallel support with changed scope | 0c561bddfca1 | cbb351c14bb1 | verified / verified |
| X retracts R | d997b29919e7 | bae171ed681e | refuted / refuted |
| Same conflict with revised scope | d200fc224d49 | 56f2503e14de | refuted / refuted |
| Y retracts X | 9f909d213ca3 | 63cf94a3fd1b | abstain_unresolved_conflict / rejected_unsupported_promotion |

The refutation branch changes the two keys at withdrawal to prefixes `ce30d53b59da` and `49780181a442`. C keeps returning verified through each final three events, producing 2 histories × 2 questions × 3 errors = **12 stale approvals**. D has four correct hits on unrelated appends, four cold lookups and 16 invalidations on relevant changes. It agrees with live adjudication on **24/24**. Separate branches at identical sequence positions vary only scope, locator, revision or required assumptions. All five transfer keys including the control are distinct. Additional controls change only the target, add an incompatible incoming proposal and refute evidence reachable through promotion references.

[The new API](n0sys/state.py) also exposes both methods on `EvidenceGraph`. The node key binds a format tag, root, sorted promotion-aware proof nodes, full sorted node and edge records, incident proof and conflict edges, counter-challenges and recorded incoming transfer proposals. The transfer key binds the exact proposed edge and both node keys. The graph verifies record IDs before hashing. The six-field wire result, insertion algorithm and sequence-order integrity replay remain unchanged.

For a fixed verifier policy, these inputs cover the evidence consulted by the query engine. Adding a relevant edge adds a distinct record to the canonical input even when a status stays unchanged. The finite suite checks actual digest differences. Applications must separate verifier policies and versions, serialize mutation with lookup, and avoid reusing keys across changes to external verifier state. Conservative inclusion of boundary edges can cause extra misses. No throughput or universal cache-safety claim follows.

## KG-5 — provenance, limitations and the empirical question

| Local input | What carries into this benchmark |
|---|---|
| ASTRA-76, `ASTRA76_SEMCAL_NOISECANCEL_REPORT.md` lines 3, 26, 32–34, 50–58 and `ASTRA76_TABLES.md` lines 9, 73–79, 132 | The 52/20 split and the distinction between getting a contest right and retaining every required write. T1–T3 retained 1,318/1,821 genuine writes and rejected 1,407/1,600 nonbinding candidates. OOD retained 488/876 genuine writes, with 255 ignored singletons among 267 misses. |
| ASTRA-77, `ASTRA77_WEFT96_REPORT.md` lines 114–119, 132, 136–142 and `verify_weft96_theory.py` theorem1, lines 215–223 and 226–263 | T1 supplies the mod-five law. T2 supplies the hidden triple and uniform prior. T3 supplies the remote conflict, rising masks and valid-write chain counts. The mirrored pair and falling-inequality sweep extend those certificates. |
| Savant Sweep 12, C-1 lines 23–41, R-7 line 230, R-13 line 236 and Strike 1 lines 247–252 | The minimal pair, operational cache failure, deterministic gates and scope limit. The numbered risk rows are identified by their text in the supplied copy. |
| Sealed Phase 0, [contract](INTERFACE_CONTRACT.md) §§11–12, [schema](docs/PHASE0_SCHEMA.md), original `PHASE0_REPORT.md` and `README.md` | Original graph direction, content IDs, query precedence, known answers and regression anchors. The original verifier, mutation suite, F1–F4 JSON, loader, adjudicator, schema and adapter remain byte-identical. The legacy R4 harness has separate output names and also inspects the two new runtime modules. |
| [Foundation-0/n0sys issue 1 excerpt](docs/ISSUE1_EXCERPT.md) and Moissanite-Labs/kernels issue 103 as described by C-1 | The open discovery experiment and the live long-context retention problem. These references come from the supplied local material. |

**Law 4 / R-13.** The issue calls its discovery benchmark Phase 1. This delivery implements deterministic prerequisites only. Empirical follow-up, called Phase 2 in this brief, still needs a recorded Math0 revision, 30–50 frozen studies, separately sealed held-out pairs and misleading controls, and blind review. The issue's arms are retrieval, typed graph, graph with query-time conflict handling and graph with Verge. They need the same model, corpus, time, tokens, compute and verification access. Each proposal needs source claims, common structure, exact assumptions, a falsifiable result and an independent test. Measure validity and nontriviality, provenance precision, unsupported promotions, assumption errors, cost and certified refinement. Preserve rejections. No retrieval advantage or mathematical discovery has been demonstrated.

For kernels issue 103 the distinct empirical target from C-1 remains at least 90% uncontested genuine-write retention from the 488/876 baseline, at least 90% nonbinding rejection and at most 1% false additions, without retuning on OOD-58. The constructed eligibility labels do not predict those rates. ASTRA-77's inferred and fixed-interconnect models tied at 512/512 on its synthetic programs. Its certificates supply no empirical evidence of improved 512K retention.

### Local source fingerprints

| Source | SHA-256 |
|---|---|
| ASTRA-76 report | `fbac2c6bf4f291d3131a4f908864ea1f0f596e478ba2b9be32f921395c35003c` |
| ASTRA-76 tables | `4be6edd129bf61619a49590deded4cd55a042b8db29d44012d876b0213bec8f5` |
| ASTRA-77 report | `22037c907ea409a5da4eae635424bd08a4918a4aee3cfe9fd31b662f6b7dab40` |
| ASTRA-77 theory verifier | `aefcb37c208f90c6ed421b36a7325c33f0a8ccab074aa40e3735f380ede319ba` |
| Sweep 12 report | `b5d9622d73ba03e7633c99ec7bb30aeeecc333b33cbc4e42322959c85dedf69b` |
| Issue 1 excerpt | `d089865cfbca16333737f3734f1bc0955b267e86f5f514a67f6efd3da9c3fd2b` |
| Original Phase 0 receipt | `75e370b6cfc68934a9bc0f0f025b234b404f51a5a4b906b78257a652753a1529` |

## Verification receipts

* **Phase 0** passed 65/65 checks and killed 79/79 mutants. The three-mode stdout digests still equal the originals, `c80a496faca17c8d1d93e6979d9d23fc6c1acd476c58b95d5ef46ae14f44f7f5` and `1a0ea0672fcf9fc2dc6ed630bbb24facbe0aa754f6762f8d063d6349be5a60f0`. All 29 original query statuses and three write rejections were independently reproduced.
* **Phase 1** passed 2,539/2,539 named comparisons, including 211 graph snapshots, their live and cached observation fields, 134 complete decision records, every sweep entry, the optima and all five gates. These are deterministic comparisons, not independent statistical samples. The [oracle](verify_phase1.py) constructs expected graphs and hashes without importing the package, benchmark, loader or Phase 0 checker. It consumes benchmark output over a JSON subprocess boundary.
* **Mutation audit** killed 91/91 assigned mutants with zero survivors, misattributions or crashes. The [audit](mutate_phase1.py) exercises 33 runtime faults, nine input mutations and 49 receipt corruptions entirely in memory. Three input changes preserved the optimal threshold in an initial optimum-only test. The final test retains all three and audits the full affected sweep with a designated cut witness.
* **R4 parity** passed with byte-identical stdout for each tool and empty stderr in normal, optimized and warnings-as-errors modes. AST lint covered all 17 Python files with zero bare assertions or other violations. No bytecode caches were present. The 35-entry [manifest](SHA256SUMS.txt) covers all code, fixtures, receipts, bundled documentation and the legacy manifest. All 35 hashes verified. It excludes itself, this report quoting its digest and the pre-existing workspace brief and log.

| Output | SHA-256 |
|---|---|
| [Benchmark](BENCHMARK_PHASE1.json) | `bd672ce10f0993a0c59f7a9fecc80fb4985a19591048ee3ed936949984153ccd` |
| [Independent checks](VERIFY_PHASE1.json) | `3991bb925bbca6747e6ce429d6e54b5b4dfc385f8e0d36061b534aa5d188c1e7` |
| [Mutation assignments](MUTATIONS_PHASE1.json) | `b65710d2f39a8dd401de6172bd779560099315270a1168d43c965b44e83a992b` |
| [Legacy replay](R4_PHASE0_RECEIPT.json) | `d33d4f5701b84b3ef0b78a4dcd0d02b6147ccce27add3f667a061969de8ef87a` |
| [Combined replay](R4_RECEIPT.json) | `19eba3a0286f1bda351fb3e7f5920355f89549d460f94a023229b78173b15676` |
| [Manifest](SHA256SUMS.txt) | `8f30e87c45149cb6cd5d781cf661a323cbd10afe36905890d190e376714a5da8` |

### Reproduction

Run from the project root. The verification path is read-only. Use `--write` in place of `--check` to regenerate both receipt sets. Standalone benchmark runs validate the saved Phase 0 seal. The root harness reruns both legacy tools in all three modes.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

The harness executes each tool with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. It uses only the standard library, integer operations, finite records and exact rational arithmetic. The sealed input tree was read only.
