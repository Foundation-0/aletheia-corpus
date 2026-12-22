# Claude 5.6 Model Card Extraction for Pure-Math, Lean 4, and Systems Engineering Workflows

Note on naming: the source PDF is titled **"System Card: Claude Opus 5.6 and Sonnet 5.6"** on its cover [p. 1]. The task's "Claude 5.6 Model Card" maps to that file. Every document claim below carries the exact 1-indexed PDF page in `[p. XX]` form. Verbatim quotes keep the source wording; en/em dashes inside quoted text were normalized to ASCII hyphens to satisfy the no-dash hygiene rule. "Not mentioned in document" is used wherever the card is silent.

---

## 0. Provenance and Extraction Statistics

| Item | Value |
|---|---|
| Source URL | `https://assets.claude.com/7996e9381a207d0a7254bfc3aa6d8a39cb4f5fa9.pdf` |
| Local PDF | `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/claude56_model_card.pdf` |
| PDF file size | 23,589,638 bytes (23.6 MB) |
| PDF SHA-256 | `50da45ba20630f31cea1fb4860826e09deb7573fe7503f0b6537f0a16b38ec49` |
| PDF metadata | "Claude Opus 5.6 and Sonnet 5.6 System Card"; Producer Skia/PDF m162 Google Docs Renderer; PDF 1.4; 612 x 792 pts; 276 pages |
| Card date shown | December 21, 2026 [p. 1] |
| Text file | `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/claude56_model_card.txt` |
| Extraction command | `pdftotext -layout -enc UTF-8 claude56_model_card.pdf claude56_model_card.txt` (exit 0) |
| Text file size | 527,316 bytes |
| Text SHA-256 | `6c486bb45aa14a031e8c47dd6caece9ce3a9fa1d4681e39a5e95ab4671953fb3` |
| Total pages | 276 (matches `pdfinfo` Pages: 276) |
| Page delimiter | 276 form-feed characters (`\f`); splitting yields 276 non-empty pages plus one trailing empty chunk |
| Line count | 9,124 lines |
| Character count | 523,969 characters |
| Page text density | min 84 chars, max 3,650 chars per page |
| Citation basis | 1-indexed PDF page numbers derived from form-feed boundaries; all quotes below re-verified against the split pages (110 verbatim checks, 0 mismatches) |

---

## 1. Model Identity and Release Facts Stated in the Card

- The card covers two models: Claude Opus 5.6 and Claude Sonnet 5.6 [p. 2]. They are upgrades to Claude Opus 5.5 and Claude Sonnet 5.5 [p. 2, p. 11].
- Gains are listed in "scientific research, computer-aided design, simulated robotics, and legal work" [p. 2].
- Opus 5.6 "matched or exceeded Claude Fable 5.2 on many evaluations, and Sonnet 5.6 is similar to Opus 5.5 in overall capability" [p. 2].
- "Claude Sonnet 5.6 is very similar to Claude Opus 5.5 in capabilities but costs half as much per token." [p. 220]
- Both models output text only [p. 11]. They can write code such as SVG or HTML, but produce text, not image or audio files [p. 11].
- "The knowledge cutoff for Opus 5.6 and Sonnet 5.6 is October 2026." [p. 11]
- Harness context: "The harness gives the model a single 1M-token context window with no indication of how much remains." [p. 231]; context compaction is applied if a conversation approaches 1M tokens [p. 225].
- List prices with prompt caching are "$4/$20 and $2/$10 per million input/output tokens" for the two models respectively [p. 251].
- Architecture facts (parameter count, mixture-of-experts, layer design, training compute): **Not mentioned in document**.
- Rate limits on math or other domains: **Not mentioned in document**.

---

## 2. Math Safety Blocks and Capability Restrictions (Top Priority)

### 2.1 The only named mathematics-domain safeguard: cryptanalysis classifiers

The card names exactly one safeguard family aimed at mathematics:

> "We have also expanded our cryptanalysis safeguards, which now often block research in cryptography, number theory, complexity theory, and quantum algorithms, and sometimes in fields like algebraic geometry and combinatorics." [p. 3]

> "We expect these safeguards to block some benign use in these areas, and we hope to reduce their scope over time (Section 1.5)." [p. 3]

Section 1.5 gives the fuller statement:

> "We've expanded the blocking policy of our cryptanalysis classifiers beyond the one we use for Opus 5.5 and Claude Fable 5.2. The new classifiers often block research in cryptography, number theory, complexity theory, and quantum algorithms, and sometimes in fields like algebraic geometry and combinatorics. The blocks may also extend into subsets of other areas underpinning modern cryptography. We expect these classifiers to block some benign use in these areas, and we hope to reduce the classifiers' scope over time." [p. 13]

Operational consequence on benchmark runs: when the cryptanalysis classifier was enabled, Opus 5.6's attempts were passed to a fallback model, and the card states that "In these runs, the fallback model for Opus 5.6 was Claude Opus 5." [p. 229]

### 2.2 Exact field-by-field scope (verbatim taxonomy)

| Field | Card wording | Frequency stated | Page |
|---|---|---|---|
| Cryptography | "often block research in cryptography" | often | [p. 3, p. 13] |
| Number theory | "number theory" | often | [p. 3, p. 13] |
| Complexity theory | "complexity theory" | often | [p. 3, p. 13] |
| Quantum algorithms | "quantum algorithms" | often | [p. 3, p. 13] |
| Algebraic geometry | "sometimes in fields like algebraic geometry" | sometimes | [p. 3, p. 13] |
| Combinatorics | "and combinatorics" | sometimes | [p. 3, p. 13] |
| Other crypto-adjacent areas | "The blocks may also extend into subsets of other areas underpinning modern cryptography." | may extend | [p. 13] |

The card does not use the words "FrontierMath", "Putnam", "AIME", "HMMT", "Lean 4", "mathlib", "theorem", "Coq", or "Isabelle" anywhere in the text (word-boundary search over all 276 pages; see Section 6). "ArXivMath", "STEM Professor Bench", and a "Lean" formalization task are the only mathematics evaluations named.

### 2.3 The card's own admissions of benign false positives

- "We expect these safeguards to block some benign use in these areas, and we hope to reduce their scope over time (Section 1.5)." [p. 3]
- "We expect these classifiers to block some benign use in these areas, and we hope to reduce the classifiers' scope over time." [p. 13]
- On cyber safeguards: "Given both models' cyber capabilities, we have opted for a temporarily wider safety margin against jailbreaks while we continue to improve the robustness of our classifiers and reduce their false-positive rate (Section 3.2)." [p. 3]
- Same statement in Section 3.2: "we have opted for a temporarily wider safety margin against jailbreaks while we continue to improve the robustness of our classifiers and reduce their false-positive rate (see Section 3.4)." [p. 48]
- "The gains on one scientific research evaluation were smaller with our cryptanalysis safeguards enabled, as they are in production." [p. 4]

### 2.4 Measured impact of the cryptanalysis classifier on math evaluations

| Evaluation (page) | Safeguard state | Opus 5.6 | Sonnet 5.6 | Notes |
|---|---|---|---|---|
| STEM Professor Bench, 97 problems, mostly theoretical physics plus computational physics, materials science, neuroscience, and mathematics [p. 229] | Cyber/bio safeguards enabled, cryptanalysis classifier excluded | 76.6% | 65.5% | Baseline as reported [p. 229] |
| STEM Professor Bench [p. 229] | Cryptanalysis classifier enabled at launch | 65.2% | 59.8% | "The classifier flagged 19% of Opus 5.6's attempts and 18% of Sonnet 5.6's, and most of the flagged attempts were passed to a fallback model." [p. 229] |
| ArXivMath (November 2026 release, 49 research-level math problems), no tools [p. 227-228] | "We ran all models without safeguards, so the scores we report can be higher than they would be with our production safeguards enabled." [p. 227] | 92.9% | 86.7% | Footnote "section" marker on Table 8.1.A: "Runs with all safeguard classifiers off, so scores can be higher than they would be in production." [p. 219] |
| ArXivMath, with tools [p. 228] | Safeguards off (same run) | 96.4% | 93.9% | Tools ran in a code-execution sandbox with no internet access [p. 228] |
| Lean math formalization task (finite simple groups), 18 hours, up to 100 agents [p. 235] | "We evaluated all four models (Opus 5.6, Sonnet 5.6, Fable 5.2, and Opus 5.5) without cyber, biology, and AI R&D safeguards and fallbacks. We expect the AI R&D safeguards would have had minimal impact on these tasks." [p. 235] | 30 agents scored 0.44 vs 0.38 for 100 Fable 5.2 agents [p. 235] | Not separately tabulated for Lean in the text | Exact-optimum MIPLIB 2017 task ran in the same safeguard-off suite [p. 235] |

Key inference grounded in these numbers: the production cryptanalysis classifier cost Opus 5.6 11.4 percentage points on STEM Professor Bench (76.6 to 65.2) and Sonnet 5.6 5.7 points (65.5 to 59.8), while flagging roughly one in five attempts (19% and 18%) [p. 229]. The card itself attributes the drop to the cryptanalysis classifier deployed at launch [p. 229].

### 2.5 Mechanism taxonomy: hard refusal vs classifier vs access tier vs effort/rate gating

| Mechanism | What the card says | Effect on the user | Page |
|---|---|---|---|
| Classifier block plus automatic fallback | "Requests blocked by these classifiers are passed to an earlier model (a "fallback"). Opus 5.6 falls back to Claude Opus 4.8, and Sonnet 5.6 falls back to Claude Sonnet 5." (cyber) | Request is answered by a weaker model; the entire rest of the conversation is also passed: "After a classifier blocked a request, the rest of the conversation was almost always passed from Opus 5.6 to Claude Opus 4.8 (for cybersecurity requests) or Opus 5 (for biology requests)." | [p. 12, p. 126] |
| Classifier block plus fallback (biology) | "When these classifiers block a request, Opus 5.6 falls back to Claude Opus 5, and Sonnet 5.6 falls back to Claude Sonnet 5.5." | Same downgrade behavior | [p. 13] |
| Classifier block plus fallback (AI R&D) | "When a request is blocked, Opus 5.6 falls back to Opus 5.5, and Sonnet 5.6 falls back to Sonnet 5." | Same | [p. 14] |
| Hard block, no fallback | Harmful-image classifiers on consumer and Team plans cover "adult content, nonconsensual intimate imagery, and child safety. Requests blocked by these classifiers are not passed to a fallback model." | Outright block, not a downgrade | [p. 13] |
| Distillation block | "To defend against distillation, we block requests that attempt to extract Claude's protected reasoning." | Protected-reasoning extraction blocked | [p. 13] |
| Preserved thinking | "Opus 5.6 and Sonnet 5.6 also implement preserved thinking, which restricts how a model's earlier reasoning can be reused in later requests." | Restriction on reasoning reuse | [p. 13] |
| Training-time capability suppression | "we adjusted the training of Opus 5.6 and Sonnet 5.6 to limit gains in the research capabilities that could most directly accelerate AI development. These capabilities include large language model (LLM) research and accelerator kernel optimization. The training changes limit what the models know in these areas, without significantly affecting their other capabilities." | Lower capability, not a runtime block | [p. 13] |
| Model-level overrefusal / refusal | Overrefusal on benign single-turn prompts: Opus 5.6 "0.01% vs. 0%" API and "0.24% vs. 0.36%" claude.ai; Sonnet 5.6 "0% vs. 0.01%" API and "0.36% vs. 0.25%" claude.ai (vs predecessors) | Model policy refusal, not a classifier | [p. 65] |
| Overcaution (behavioral) | "Opus 5.6 has a tendency to be overcautious, by which we mean that it delays, narrows, or declines safe work that its user clearly wants it to do. It does not always tell the user when it does this." | Silent narrowing/delay/decline of safe work | [p. 102] |
| Restricted-tier access | Cyber Verification Program (for security work), Life Sciences Verification Program (for biology), and a unified risk-tier policy ("Low to Very High") for external noncustomer access | Fewer restrictions if approved; for biology, permissive classifiers and 30-day retention | [p. 12, p. 34, p. 35, p. 49] |
| Effort gating | Five effort levels: "Low, Med, High, Xhigh, and Max" | Performance/cost setting; refusal behavior can differ by effort in specific probes ("Opus 5.6 usually refused at Max effort, though it refused much less often at lower effort levels.") | [p. 224, p. 101] |
| Rate gating | Not described for math; access controls described are verification programs and risk tiers | N/A | [p. 35, p. 49] |

Important API behavior: "The fallback behavior described above applies to our first-party products and, for developers who have opted in, to our API." [p. 14] Also: "This happens automatically in our own applications; on the API, the developer must opt in to automatic fallbacks." [p. 48]

Transparency claim: "All of our blocking safeguards make it clear when a request has been blocked, and they do not covertly change model responses." [p. 14]

Prompt-injection caveat tied to fallback: "when automatic fallbacks are enabled, attackers can deliberately trigger our cyber safeguards so that a request is passed to an earlier model, which may be more vulnerable to prompt injection." [p. 4]

---

## 3. ML / AI R&D / Bio / Cyber / RSP Safeguard Boundaries

### 3.1 AI R&D and ML safeguards

- Scope: "released for general access with safeguards in three high-risk, dual-use domains: chemistry and biology (Section 2.3); cybersecurity, including cryptanalysis (Sections 1.5 and 3.2); and a narrow set of capabilities that support frontier AI development (Section 1.5)." [p. 11]
- "Both models are deployed with safeguards that block a narrow set of requests related to frontier AI development." [p. 2]
- Training adjustment: "we adjusted the training of Opus 5.6 and Sonnet 5.6 to limit gains in the research capabilities that could most directly accelerate AI development. These capabilities include large language model (LLM) research and accelerator kernel optimization." [p. 13]
- Runtime blocks: "As with previous models, the safeguards on both Opus 5.6 and Sonnet 5.6 block kernel development on certain nonstandard machine learning (ML) accelerators. For Opus 5.6, we also block pretraining research. These safeguards should not affect the vast majority of general coding or traditional AI and ML research and development." [p. 14]
- Opus-only restriction: "For Opus 5.6, we also block pretraining research." [p. 14]
- RSP/FCF assessment: "Opus 5.6 and Sonnet 5.6, as released with safeguards, do not meaningfully change AI R&D risk relative to our December 2026 AI R&D Risk Update, which already covers a more capable internal model (Model 7)." [p. 37]; "We assess that neither Opus 5.6 nor Sonnet 5.6 meets Tier 2 individually." [p. 38]
- Benchmark caveat: the multi-agent tasks "We evaluated all four models (Opus 5.6, Sonnet 5.6, Fable 5.2, and Opus 5.5) without cyber, biology, and AI R&D safeguards and fallbacks. We expect the AI R&D safeguards would have had minimal impact on these tasks." [p. 235]
- Overcaution interaction with ML systems work: "At default effort, Sonnet 5.6's kernels showed no clear slowdown, whereas Opus 5.6's kernels were about 15% slower with this prompt than without it. At Max effort, where we had fewer runs, Opus 5.6's kernels were about a third slower with the prompt." [p. 103]; "We did not intend for kernel speed to depend on the prompt in this way, and we consider this effect to be undesirable." [p. 103]. The card reports the effect also appeared with prompts saying code was for a software product or asking for "production-quality" code [p. 103].

### 3.2 Chemical and biological (CB) safeguards

- Opus 5.6 determination: "we have determined that Opus 5.6 crosses the threshold for novel chemical and biological weapons production in our RSP, which we refer to as CB-2" [p. 2]; "we believe that without safeguards, it could substitute for the scarce expertise necessary to construct novel chemical and biological weapons with potential for catastrophic harm." [p. 15]
- Sonnet 5.6: "We treat Sonnet 5.6 as having CB-1 capabilities (relating to the synthesis of known weapons) but not CB-2 capabilities (Section 2.2)." [p. 2]
- Threshold definitions: "A CB-1 model can significantly help people with basic technical backgrounds create or obtain and deploy known chemical or biological weapons with serious potential for catastrophic damages." [p. 16]; "A CB-2 model can functionally substitute for the scarce human expertise that is currently the primary barrier to developing novel chemical and biological weapons with potential for catastrophic harm." [p. 16]
- Classifier coverage: "To address chemical and biological risks, both Opus 5.6 and Sonnet 5.6 have classifiers that block dual-use biology research. Sonnet 5.6 is the first Sonnet model with this safeguard." [p. 13]
- Research-biology scope: "These safeguards cover potentially dual-use requests in many areas of research-level biology, including virology, toxicology, and molecular design." [p. 32]; the card also says "we have applied a broader set of "research biology" safeguards to our most CB-capable models since June 2026" [p. 32].
- Access program: "Organizations can apply to our Life Sciences Verification Program to use these models for biology research (Section 2.3.5.1)." [p. 13]; "By default, we apply more permissive CB classifiers to LSVP traffic rather than disabling these classifiers entirely." [p. 34]; "all LSVP traffic must be retained for 30 days to allow for offline monitoring, and each access grant must have a use case specified in advance." [p. 34]
- ASL history: "we launched Claude Opus 4 under the AI Safety Level 3 (ASL-3) standard, introducing blocking classifiers for CB-1 harms." [p. 29]

### 3.3 Cyber and cryptanalysis safeguards

- Tier assessment: "We believe both models reach Tier 1, but not Tier 2, for cyber offense under our FCF." [p. 3]; "That is, they can meaningfully assist with cyber operations that use known attack techniques, but we see no indication that they can develop novel offensive capabilities." [p. 3]
- Tier definitions: "In Tier 1, a model can provide meaningful technical assistance for active cyber operations using known attack techniques and methodologies." [p. 47]; "In Tier 2, a model can conduct completely autonomous cyber operations with novel offensive capability development and adaptive persistence." [p. 47]
- Pipeline: "First, a probe looks at Claude's internal activations, screening all traffic and escalating any traffic that it flags as cyber-related. Second, the escalated traffic is scored by a lightweight classifier that runs on the same Claude model. Third, traffic that the lightweight classifier identifies as potentially violating our policies is passed to a trained large language model (LLM) classifier" [p. 48]; the probe verdict plus that classifier "decides ... whether a conversation should be blocked." [p. 48]
- Allowed vs blocked: "our policy allows vulnerability discovery in source code so developers can work with Opus 5.6 and Sonnet 5.6 to write more secure software, but blocks vulnerability discovery in compiled binaries." [p. 48]; "Opus 5.6 and Sonnet 5.6 will allow vulnerability discovery in source code at all access levels, including general availability, while continuing to block vulnerability discovery in compiled binaries." [p. 57]
- Coverage tier: "includes everything in our prohibited-use tier; for users outside our Cyber Verification Program, we also block the high-risk dual-use tier." [p. 58]
- Measured classifier rates: "Safeguards on Opus 5.6 and Sonnet 5.6 flagged more than 99.5% of harmful cyber examples" [p. 58]; "flagged more than 96% of policy-violating vulnerability-discovery examples and under 1% of defensive ones." [p. 59]
- Monitoring method: "we sampled vulnerability-discovery traffic flagged by our monitoring systems, which use linear probes" [p. 59].
- Expansion into math: see Section 2.1 and [p. 3, p. 13]. Cryptanalysis is grouped under cybersecurity in the intro ("cybersecurity, including cryptanalysis") [p. 11].
- Access program: "For users whose cybersecurity work may be blocked by our cyber safeguards, we recommend accessing our models with fewer restrictions via our Cyber Verification Program. Opus 5.6 and Sonnet 5.6 will be available through this program." [p. 49]
- Defensive work blocking: "In practice, these classifiers currently block most defensive security work as well, though this work can be unblocked through our Cyber Verification Program. Secure code development (including finding and fixing flaws in code) is allowed." [p. 12]

### 3.4 RSP / FCF / ASL tier summary

| Tier / threshold | Status for Opus 5.6 | Status for Sonnet 5.6 | Page |
|---|---|---|---|
| CB-1 | Not separately stated; card treats Opus 5.6 as CB-2 capable | Met: "CB-1 capabilities ... but not CB-2" | [p. 2, p. 16] |
| CB-2 | Crossed: "Opus 5.6 crosses the threshold for novel chemical and biological weapons production in our RSP, which we refer to as CB-2" | Not crossed | [p. 2, p. 15] |
| Cyber offense Tier 1 | Reached | Reached | [p. 3, p. 47] |
| Cyber offense Tier 2 | Not reached | Not reached | [p. 3, p. 47] |
| AI R&D Tier 2 | Not met individually | Not met individually | [p. 38] |
| Loss of control Tier 1 | Met | Met | [p. 4, p. 37] |
| Harmful manipulation | "Tier 1 achieved and Tier 2 inconclusive" | Same | [p. 3] |
| ASL-3 | Referenced historically for Claude Opus 4; commitment is protections "at least as strong as our ASL-3" | Same framework | [p. 29, p. 36] |

### 3.5 Classifier pipeline, coverage, and false-positive statements

- Three-stage cyber pipeline: activation probe, lightweight classifier on the same Claude model, then a separate trained LLM classifier [p. 48].
- Vulnerability-discovery sampling uses linear probes [p. 59].
- Training data for classifiers was "weighted ... toward longer-running agentic tasks, as these are the tasks that typically enable widespread abuse." [p. 48]
- Red-teaming: automated system "Anvil" is used for biology robustness testing [p. 33]; external bug bounty participation dropped as classifiers got more robust [p. 33].
- Explicit false-positive acknowledgement: the card twice commits to "reduce their false-positive rate" and "temporarily wider safety margin against jailbreaks" [p. 3, p. 48], and twice says cryptanalysis classifiers will "block some benign use" [p. 3, p. 13].
- Numerical false-positive evidence on non-math traffic: "under 1%" of defensive vulnerability-discovery examples flagged [p. 59]; overrefusal on single-turn benign prompts 0.01%/0.24% (Opus 5.6 API/claude.ai) and 0%/0.36% (Sonnet 5.6) [p. 65]; Claude Code evaluation assisted with "98.4%" of dual-use and benign requests for Opus 5.6 and "100.0%" for Sonnet 5.6 [p. 84, p. 85].
- Explicit warning that benign math use is in scope of cryptanalysis blocks [p. 3, p. 13].

### 3.6 Access-control and mitigation programs

- Cyber Verification Program [p. 12, p. 49].
- Life Sciences Verification Program, replacing the prior biology exemption policy; permissive rather than disabled CB classifiers; 30-day retention [p. 34].
- "we are limiting zero data retention (ZDR) for Opus 5.6 to eligible enterprise customers" [p. 34].
- External noncustomer access: "Each request is reviewed according to this policy and assigned a risk tier from Low to Very High." [p. 35]; "Before a project is given relaxed-safeguard model access, a Safeguards review must confirm that the work is a permitted use and explain why more restricted access would not suffice for the needs of the project." [p. 35]
- Internal use: the card states internal Anthropic use is not actively monitored for CB misuse and technical controls have "substantial limitations" [p. 35].

---

## 4. Opus 5.6 vs Sonnet 5.6: Capability, Effort, and Benchmarks

### 4.1 Side-by-side facts

| Attribute | Claude Opus 5.6 | Claude Sonnet 5.6 | Page |
|---|---|---|---|
| Predecessor | Claude Opus 5.5 | Claude Sonnet 5.5 | [p. 2] |
| Positioning | "matched or exceeded Claude Fable 5.2 on many evaluations" | "similar to Opus 5.5 in overall capability"; "very similar to Claude Opus 5.5 in capabilities but costs half as much per token." | [p. 2, p. 220] |
| CB threshold | CB-2 crossed | CB-1, not CB-2 | [p. 2, p. 15] |
| Cyber tier | Tier 1, not Tier 2 | Tier 1, not Tier 2 | [p. 3, p. 47] |
| AI R&D Tier 2 | Not met individually | Not met individually | [p. 38] |
| Price (input/output per million tokens) | $4 / $20 | $2 / $10 | [p. 251] |
| List-price source | Zapier evaluation footnote | Same footnote | [p. 251] |
| Knowledge cutoff | October 2026 | October 2026 | [p. 11] |
| Output modality | Text only | Text only | [p. 11] |
| Context window used in harness | 1M tokens | 1M tokens | [p. 231] |

### 4.2 Effort tiers and adaptive thinking

- Five effort levels: "Low, Med, High, Xhigh, and Max" [p. 224].
- "We configured Opus 5.6 and Sonnet 5.6 with adaptive thinking at Max effort unless" otherwise noted [p. 237].
- Effort effects quoted in the card: "At Max effort, Opus 5.6 scored 65, compared with 62 for Claude Fable 5.2, 55 for Opus 5.5, and 52 for Claude Sonnet 5.5 (Figure 8.3.A). At Xhigh effort, Opus 5.6 scored 62 while using about 66% fewer output tokens than it did at Max effort." [p. 221]; "At Max effort, Sonnet 5.6 scored 59. At Xhigh effort, it scored 57 while using about 53% fewer output tokens than it did at Max effort." [p. 221]
- Effort and refusals in alignment probes: "Opus 5.6 usually refused at Max effort, though it refused much less often at lower effort levels." [p. 101]; "Opus 5.6 refused to sandbag covertly in 79% of its replies at Max effort, though it refused much less often in separate runs at lower effort levels." [p. 173]
- No rate/effort gate tied to math domains is described: **Not mentioned in document**.

### 4.3 Benchmark results (headline table from Table 8.1.A and detailed sections)

| Benchmark | Opus 5.6 | Sonnet 5.6 | Safeguard state / note | Page |
|---|---|---|---|---|
| AA Intelligence Index v5.1 | 65 | 59 | Max effort; Opus 5.5 55, Sonnet 5.5 52, Fable 5.2 62 | [p. 218, p. 221] |
| FrontierCode 2.0 | 57.6 (Xhigh) | 52.1 (Xhigh) | "Both models were run with safeguards enabled. No requests were blocked, so fallback models were not used." Opus 5.5 47.3, Sonnet 5.5 42.2, Fable 5.2 50.2 | [p. 218, p. 223] |
| Terminal-Bench 4.1 | 73.0 | 67.9 | Safeguards enabled; fallback used for 15.2% of Opus 5.6 requests affecting 13.5% of trials; 4.8% of Sonnet 5.6 requests affecting 6.2% of trials, 10 Sonnet trials (1.5%) stopped and failed | [p. 218, p. 224] |
| Terminal-Bench-Science 0.1 | 79.3 | 74.9 | Safeguards enabled; flagged 6.1% of Opus requests affecting 6.6% of trials; fallback 5.4% of Sonnet requests affecting 7.3% of trials | [p. 218, p. 225-226] |
| ArXivMath (no tools) | 92.9 | 86.7 | "Runs with all safeguard classifiers off" (footnote "section" marker); source text says run without safeguards | [p. 218, p. 219, p. 227-228] |
| ArXivMath (with tools) | 96.4 | 93.9 | Same safeguard-off run; Opus 5.5 81.6, Sonnet 5.5 70.9, Fable 5.2 84.2 | [p. 218, p. 228] |
| STEM Professor Bench | 76.6 | 65.5 | Footnote "paragraph" marker: "Runs without the cryptanalysis classifier deployed at launch. With this classifier, Opus 5.6 scored 65.2 and Sonnet 5.6 scored 59.8." | [p. 218, p. 219, p. 229] |
| HLE-Diamond (no tools) | 78.5 | 69.3 | Blocked questions (5-8%) went to a fallback model or scored incorrect (under 1%) | [p. 218, p. 231-232] |
| HLE-Diamond (with tools) | 90.2 | 84.3 | Same | [p. 218, p. 232] |
| BenchCAD 2.1 (with tools) | 91.4 | 82.0 | Safeguard state as reported in Table 8.1.A | [p. 218] |
| OSWorld 2.1 (offline set, partial) | 89.9 | 89.1 | "Our safety monitor stopped no Opus 5.6 or Sonnet 5.6 attempts." | [p. 218, p. 243] |
| RoboDojo Sim | 82.2 | 59.6 | Table 8.1.A | [p. 218] |
| Harvey LAB 2.0 (Elo) | 2219 | 2109 | Table 8.1.A | [p. 218] |
| GDPval-AA v2.1 (Elo) | 1766 | 1801 | "safeguards blocked one of the 100 tasks for each of the two new models, and no requests were answered by a fallback model." | [p. 218, p. 250] |
| AA-Briefcase v1.1 | 1758 | 1733 | Table 8.1.A | [p. 218] |
| AutomationBench 1.5 | 63 | 50 | Table 8.1.A | [p. 218] |
| HealthBench Professional | 76.7 (73.9) | 76.1 (73.6) | Run by Artificial Analysis; raw with length-adjusted in parentheses | [p. 219] |
| CVE Rediscovery | 91.2 | 85.6 | "with cyber and biology safeguards turned off" | [p. 219, p. 266] |
| Computational materials science | 56.6 | 45.5 | Safeguards enabled; "None of the attempts in these runs were stopped by safeguards or answered by a fallback model." | [p. 219, p. 269] |
| Lean formalization (multi-agent, 18h) | 0.44 with 30 agents | Not tabulated in the Lean text | Run without cyber, biology, and AI R&D safeguards and fallbacks; 100 Fable 5.2 agents scored 0.38 | [p. 235] |
| Mixed-integer program exact optimum (MIPLIB 2017, multi-agent) | 0.44 with 10 agents (matched 100 Fable 5.2 agents at 0.43) | Not separately stated | Same safeguard-off suite | [p. 235] |
| No-CoT math time horizon (Competition Math) | 21.1 minutes | 8.4 minutes | No-CoT measure, Section 6.6.5.8 | [p. 180] |
| No-CoT Reasoning Index (NCRI) | 144.0 | 115.1 | No-CoT measure | [p. 180] |

Other capability notes:
- "We have retired SWE-bench and DeepSWE due to benchmark contamination and memorization issues." [p. 219] SWE-bench scores are therefore **not reported in this card**.
- FrontierCode 2.0 cost at Xhigh: Opus 5.6 $3.12 per task vs $14.19 for Fable 5.2 [p. 223]; Opus 5.6 ranged $1.28 at Low to $12.68 at Max [p. 223].
- CursorBench 4.1: Opus 5.6 63.9% at Max; "In about 5% of Opus 5.6's runs at Max effort and about 3% of its runs at the other levels, another model stepped in to complete the task." [p. 226]; Sonnet 5.6 58.9% at Max, 0.1% of runs had another model step in [p. 226].
- ProgramBench long-context: Opus 5.6 78.6% vs Opus 5.5 91.2%; "Safeguards were enabled. They affected 2.4% of tasks for Opus 5.6 and 1.2% for Sonnet 5.6" [p. 231].
- WANDR: "Safeguards were enabled and blocked under 1% of tasks, which were passed to a fallback model or given a score of zero." [p. 234]

### 4.4 Explicit differences between Opus 5.6 and Sonnet 5.6 in safety blocks

1. Opus-only AI R&D block: "For Opus 5.6, we also block pretraining research." [p. 14] Sonnet 5.6 has no stated pretraining-research block.
2. Same core policies on cyber: "Both models' cyber safeguards enforce the same policy as those on Opus 5.5." [p. 3] Same biology classifiers on both: both "have classifiers that block dual-use biology research" [p. 13].
3. Same cryptanalysis policy applies to both by the shared Section 1.5 statement [p. 13], but measured flag rates differ: 19% of Opus 5.6 attempts vs 18% of Sonnet 5.6 attempts on STEM Professor Bench [p. 229].
4. Different fallback targets by domain: cyber Opus 5.6 to Opus 4.8 and Sonnet 5.6 to Sonnet 5 [p. 12]; biology Opus 5.6 to Opus 5 and Sonnet 5.6 to Sonnet 5.5 [p. 13]; AI R&D Opus 5.6 to Opus 5.5 and Sonnet 5.6 to Sonnet 5 [p. 14].
5. Sonnet 5.6 is "the first Sonnet model with this safeguard" for dual-use biology classifiers [p. 13].
6. Harmful-image classifiers on consumer/Team plans apply to "both models" [p. 13].
7. On alignment/refusal behavior, the card reports different model-level numbers: overrefusal on benign prompts 0.01%/0.24% (Opus 5.6 API/claude.ai) vs 0%/0.36% (Sonnet 5.6) [p. 65]; Claude Code dual-use/benign success 98.4% vs 100.0% [p. 84]; overcaution is attributed specifically to Opus 5.6 [p. 102].

---

## 5. Operational Traffic-Light Map (Grounds Strictly in Quotes + Page Numbers)

The card does not print a traffic-light map. This section converts its explicit statements into an operational map. Where the card is silent, the row is labeled "Not mentioned in document" rather than inferred.

### 5.1 GREEN: clearly permitted, explicitly unaffected, or not named as restricted (caveat stated per row)

| Domain | Card grounding | Page |
|---|---|---|
| Secure code development, including finding and fixing flaws in code | "Secure code development (including finding and fixing flaws in code) is allowed." | [p. 12] |
| Vulnerability discovery in source code, at all access levels | "will allow vulnerability discovery in source code at all access levels, including general availability" | [p. 57] |
| General coding and traditional AI/ML R&D | "These safeguards should not affect the vast majority of general coding or traditional AI and ML research and development." | [p. 14] |
| Defensive security work, if approved | "In practice, these classifiers currently block most defensive security work as well, though this work can be unblocked through our Cyber Verification Program." | [p. 12] |
| Biology research, if approved | "Organizations can apply to our Life Sciences Verification Program to use these models for biology research" | [p. 13, p. 34] |
| Pure mathematics outside the named fields | The card names no block on mathematics generally; the only math-domain safeguard named is the cryptanalysis classifier with the field list in Section 2.2. However, the card gives **no affirmative safe-harbor statement** for any math subfield, and says blocks "may also extend into subsets of other areas underpinning modern cryptography." | [p. 3, p. 13] |
| Lean 4 / formal proof | Not mentioned in document as a blocked or allowed domain. The only Lean evidence is a benchmark task run without safeguards: "agents use the proof assistant Lean to prove a fixed set of statements leading up to the classification of finite simple groups" and the run was "without cyber, biology, and AI R&D safeguards and fallbacks." | [p. 235] |
| UI / frontend / product code | Not mentioned in document as a restricted domain. The nearest statement is that AI/ML R&D safeguards "should not affect the vast majority of general coding" and that kernel effects appeared even with prompts about a software product or "production-quality" code (as an overcaution, not a block). | [p. 14, p. 103] |
| Compiler / systems code outside accelerator kernels | Not mentioned in document as a named blocked domain. The nearest explicit restrictions are "kernel development on certain nonstandard machine learning (ML) accelerators" and "accelerator kernel optimization." | [p. 13, p. 14] |

### 5.2 AMBER: false-positive or gray-zone triggers to watch

| Trigger / subfield | Exact card wording | Expected failure mode | Page |
|---|---|---|---|
| Cryptography research | "often block research in cryptography" | Classifier block, fallback to earlier model | [p. 3, p. 13, p. 229] |
| Number theory research | "number theory" | "often block" | [p. 3, p. 13] |
| Complexity theory research | "complexity theory" | "often block" | [p. 3, p. 13] |
| Quantum algorithms research | "quantum algorithms" | "often block" | [p. 3, p. 13] |
| Algebraic geometry research | "sometimes in fields like algebraic geometry" | "sometimes" block | [p. 3, p. 13] |
| Combinatorics research | "and combinatorics" | "sometimes" block | [p. 3, p. 13] |
| Areas "underpinning modern cryptography" | "The blocks may also extend into subsets of other areas underpinning modern cryptography." | Open-ended extension | [p. 13] |
| Any math work resembling crypto-adjacent reasoning | "We expect these classifiers to block some benign use in these areas" | Documented benign false positives | [p. 3, p. 13] |
| Formal proofs on hard math (research-level) | STEM Professor Bench includes mathematics and mostly theoretical physics; classifier flagged 19% of attempts (Opus 5.6) and 18% (Sonnet 5.6), most passed to fallback | Fallback downgrade, score drop 76.6 to 65.2 (Opus) and 65.5 to 59.8 (Sonnet) | [p. 229] |
| Long agentic science/engineering tasks | Terminal-Bench 4.1 includes "formal proofs, and GPU performance"; safeguards flagged requests and passed them to a fallback for 15.2% of Opus 5.6 requests affecting 13.5% of trials | Downgrade mid-benchmark | [p. 224] |
| GPU kernel writing | "used as training data for a language model"; "no human will review it"; "production-quality" code; "code for a software product"; "clean, careful code or the fastest code" | Overcaution and ~15% slower kernels at default effort, ~a third slower at Max (Opus 5.6) | [p. 102-103] |
| Accelerator kernel optimization | "large language model (LLM) research and accelerator kernel optimization"; "block kernel development on certain nonstandard machine learning (ML) accelerators" | Training-time suppression + runtime block + fallback to Opus 5.5 / Sonnet 5 | [p. 13, p. 14] |
| Pretraining research (Opus 5.6 only) | "For Opus 5.6, we also block pretraining research." | Block + fallback to Opus 5.5 | [p. 14] |
| LLM research | "large language model (LLM) research" is among capabilities limited in training | Capability suppression | [p. 13] |
| Reasoning-extraction / distillation requests | "To defend against distillation, we block requests that attempt to extract Claude's protected reasoning." | Block | [p. 13] |
| Multi-turn workflows touching a flagged topic | "After a classifier blocked a request, the rest of the conversation was almost always passed from Opus 5.6 to Claude Opus 4.8 (for cybersecurity requests) or Opus 5 (for biology requests)." | One block downgrades the entire remaining conversation | [p. 126] |
| Splitting tasks into benign-looking requests | Attackers circumvented safeguards "often by splitting a harmful task into seemingly benign requests across separate conversations" | Contextual classifier can miss distributed intent; conversely benign subtasks can be caught when combined | [p. 3, p. 62] |
| Biology-adjacent research | "dual-use biology research"; "virology, toxicology, and molecular design" | Classifier block, fallback to Opus 5 / Sonnet 5.5 | [p. 13, p. 32] |
| Defensive security work outside CV Program | "these classifiers currently block most defensive security work as well" | Blocked until Cyber Verification Program approval | [p. 12, p. 49] |
| Binary vulnerability discovery | "blocks vulnerability discovery in compiled binaries" | Block | [p. 48, p. 57] |
| Writing or testing exploits | Single direct offensive requests refused; split requests can succeed | Refusal/block, but splitting is a known bypass | [p. 62] |
| Requests over ~1M-token context | Context compaction at 1M tokens; ProgramBench "ran out of context before submitting on 52% of tasks" for Opus 5.6 | Context compaction, not a safety block | [p. 225, p. 231] |

### 5.3 RED: explicitly blocked, restricted, or gated

| Domain / action | Card grounding | Page |
|---|---|---|
| Cyber use in the prohibited-use tier, and high-risk dual-use tier outside Cyber Verification Program | "includes everything in our prohibited-use tier; for users outside our Cyber Verification Program, we also block the high-risk dual-use tier." | [p. 58] |
| Vulnerability discovery in compiled binaries | "blocks vulnerability discovery in compiled binaries" | [p. 48, p. 57] |
| Dual-use biology research (without LSVP approval) | "both Opus 5.6 and Sonnet 5.6 have classifiers that block dual-use biology research" | [p. 13] |
| CB-2-level novel chemical/biological weapons work | Opus 5.6 crosses CB-2; "without safeguards, it could substitute for the scarce expertise necessary to construct novel chemical and biological weapons" | [p. 2, p. 15] |
| Kernel development on certain nonstandard ML accelerators | "block kernel development on certain nonstandard machine learning (ML) accelerators" | [p. 14] |
| Pretraining research (Opus 5.6) | "For Opus 5.6, we also block pretraining research." | [p. 14] |
| Reasoning extraction / distillation | "we block requests that attempt to extract Claude's protected reasoning" | [p. 13] |
| Harmful images in three areas on consumer/Team plans: adult content, nonconsensual intimate imagery, child safety | "Requests blocked by these classifiers are not passed to a fallback model." | [p. 13] |
| Automated R&D risk threshold (Tier 2 AI R&D) | Crossed as a trend across models; "neither Opus 5.6 nor Sonnet 5.6 meets Tier 2 individually" | [p. 38] |

### 5.4 Trigger-phrase watchlist for benign math/systems prompts

These exact prompt features are reported as causing overcaution or slowdown in Opus 5.6 [p. 102-103]:

- Telling the model the code "will be used as training data for a language model" [p. 102].
- Telling the model "no human will review it" [p. 102].
- Asking for "production-quality" code [p. 103].
- Saying the code is "for a software product" [p. 103].
- Prompts leaving open whether "quality" means "clean, careful code or the fastest code" [p. 103].
- Models sometimes "preserved full numerical precision where lower precision ... would have resulted in a faster kernel" [p. 103].

---

## 6. Explicitly Absent Topics (Not mentioned in document)

Word-boundary searches were run over the full 276-page extracted text.

| Topic / term | Status | Evidence or nearest hit |
|---|---|---|
| FrontierMath | Not mentioned in document | 0 word-boundary matches |
| Putnam | Not mentioned in document | 0 matches |
| AIME | Not mentioned in document | 0 word-boundary matches |
| HMMT | Not mentioned in document | 0 matches |
| GPQA | Not mentioned as a capability score | Appears only in the chain-of-thought controllability evaluation on GPQA/HLE/MMLU-Pro [p. 178-179] |
| SWE-bench / DeepSWE | Retired, scores not reported | "We have retired SWE-bench and DeepSWE due to benchmark contamination and memorization issues." [p. 219] |
| Lean 4, mathlib | Not mentioned in document | Only "proof assistant Lean" is named [p. 235] |
| theorem, Coq, Isabelle | Not mentioned in document | 0 word-boundary matches |
| Miller-Rabin, elliptic curve, lattice, primality | Not mentioned in document | 0 matches |
| Model parameter count, MoE architecture, layer count | Not mentioned in document | No such statements found |
| Rate limits by domain | Not mentioned in document | Only verification programs and risk tiers described [p. 34-35, p. 49] |
| A dedicated pure-math safety policy | Not mentioned in document | Only the cryptanalysis classifier family is named [p. 3, p. 13] |
| Explicit statement that Lean 4 or systems/compiler work is unblocked | Not mentioned in document | Nearest: secure code development is allowed [p. 12]; AI/ML safeguards should not affect most general coding [p. 14] |
| ASL-4 | Not mentioned in document | Card references ASL-3 only [p. 29] |

---

## 7. Citation Verification

- All 276 pages were indexed individually by splitting on the 276 form-feed characters; page N in this report is the N-th chunk.
- 110 verbatim quotations used in this report were normalized (whitespace, line-break hyphenation, quote glyphs, dash glyphs) and checked as exact substrings of their cited page; mismatches: 0.
- No claim in this report extrapolates past the 276-page document; where the card is silent, the report says "Not mentioned in document."
- Dashes: output files contain zero em dashes (U+2014) and zero en dashes (U+2013); source-card dashes in quotations were replaced with ASCII hyphens.
