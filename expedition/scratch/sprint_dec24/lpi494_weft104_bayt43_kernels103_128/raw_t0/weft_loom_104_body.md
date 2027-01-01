# Research: language-independent conceptual computation vs token inference
(ahrazzle @ 2027-01-01T10:10:45Z)

Follow-up to #96, #61 and [Kernels #103](https://github.com/Moissanite-Labs/kernels/issues/103). Origin: Ahraz's Jan 1 discussion connecting the obstruction behind attention's invention to the next inference architecture, and to [Bayt al-Hikma's Arabic lexical topology research](https://github.com/Foundation-0/bayt-al-hikma/blob/main/arabic-lexicon/ARABIC_LEXICON_TOPOLOGY_REPORT.md).

## Question

Does stripping language-specific representation before reasoning improve reasoning quality per unit compute? Translation is an instrument to identify potentially invariant concepts and relations, not the target application. The hypothesis is that language may be an input/output interface to conceptual computation rather than its necessary substrate. Test alternatives rather than assuming this is true.

For paired expressions x and x' of the same meaning, learn representations E(x)=(C,R) where C is candidate shared conceptual structure and R is expression-specific residual. Do not define C as an intersection of shared words, or discard a grammatical distinction that carries task-relevant meaning. Agent/patient roles, scope, quantifiers, modality, negation, time, numerical values, uncertainty, evidentiality, and identity are potential semantic data even when encoded by morphology. Preserve ambiguity rather than invent canonical facts. Use typed edges/hyperedges, or learned continuous latent structure, not a requirement that all reasoning be symbolic.

## Experimental arms (same problems, same data, comparable model size)

- **A: token baseline.** Ordinary transformer; matched recurrent/token baseline as a separate control.
- **B: invariant-only.** Encode text into C; remove original token states and R before the reasoning core. Decode answers in the requested language. This is the strongest language-as-interface hypothesis.
- **C: split representation.** Reason on C only, retain R separately for output realization. The reasoning core cannot read R. Count retention, access and output costs.
- **D: adaptive residual access.** Reason on C; request limited original spans or residual features only when ambiguity or task demands them. Count selection, lookup, and recomputation costs.
- **E: dual stream.** Ordinary text and conceptual graph/latent stream exchange information during inference; ablate graph-aware tokenization and cross-attention. Compare fixed or learned fusion.
- **F: non-graph conceptual latent.** Same semantic supervision and bottleneck budget with a continuous compressed sequence, to separate benefits of abstraction from graph structure.
- **Controls:** matched generic pooling/compression, learned graph without cross-language alignment, translation into a single pivot language, retrieval-only with equivalent information, shuffled graph, oracle annotations (diagnostic ceiling only). Avoid gold annotations or test-answer leakage in deployable arms.

Separate fixed-depth computation, bounded recurrent updates, and graph-conditioned operator composition only after isolating the representation effect. #632–638 suggest mathematical tools for analyzing rigidity, topology, stability and information destruction, not a guarantee that useful inference survives. Use synthetic controls to test when a convergent rule erases task-relevant distinctions, and when reversible or persistent state preserves them.

## Protocol

Use controlled language-independent worlds with independently generated paraphrases and translations in Arabic, English, and at least one typologically distinct language; include native-authored examples and held-out languages, structures and compositions. Start with small CPU-scale tasks, then a small matched learned model. Distinguish relational reasoning, logical entailment, numerical problem solving, multi-hop recall, contradiction, and correction. Add paired adversarial semantic changes (negation, role swap, quantifier, scope, time, evidentiality, ambiguous pronouns) and exact-quotation/wordplay tasks where discarding residuals should fail. Use independently adjudicated ground truth, not translation agreement alone. Hold out semantic worlds and paraphrase/template families, not just sentences. Preregister data, seeds, metrics, promotion gates and failure cases; use permissively licensed/public or synthetic inputs.

**Primary outcome:** Pareto frontier of task quality vs end-to-end FLOPs, latency, peak memory and energy per correct answer. Compare quality at equal cost and cost at matched quality, including encoder/parser, graph construction, recurrent updates, residual storage/access, decoding and training overhead. Track input bytes, conceptual-state bits/edges, and output length. Compare multiple sequence lengths and task depths; report at least five paired seeds for learned results with uncertainty. No claim based on compression ratio, translation quality, kernel speed or oracle graph alone. Include costs of learning the representation, not only its use at inference.

**Promotion:** reproducible improvement in held-out reasoning quality per compute without material loss in scope-sensitive tasks, under matched baseline and equal information access. If invariant-only loses, identify the specific semantic content that was removed and test whether residual access recovers it at a net cost advantage. If all gains disappear after accounting for encode/decode, extra supervision or matched compression, report the negative result.

## Handoff

Bayt al-Hikma: source-language controls and semantic-vs-lexical loss benchmark. Weft-Loom: preregister and implement the matched representation/architecture experiment. Kernels: cost instrumentation and implementation follow-up, extending #103 rather than duplicating it. Runtime/training integration only after the evidence supports it. No new external spending or production changes implied.
---
ahrazzle @ 2027-01-01T10:11:08Z

Cross-repo handoff: [Bayt al-Hikma #43](https://github.com/Foundation-0/bayt-al-hikma/issues/43) owns the source-language benchmark/annotation and semantic-vs-lexical loss analysis. [Kernels #103](https://github.com/Moissanite-Labs/kernels/issues/103) now has the matching end-to-end cost instrumentation and implementation follow-up. One shared protocol and fixture, independent arms, no duplicate experiments.
