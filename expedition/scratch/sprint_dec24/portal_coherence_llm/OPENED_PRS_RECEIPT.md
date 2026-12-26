# Coherence LLM upstream PRs

Base `a32095c4d5c3d94913367ed0063359010e6ccfbb` on `project-89/coherence-llm:main`. Fork `ahrazzle/coherence-llm`.

| Candidate | Upstream PR | Head commit | Blinded audit | `apros --dupes` |
| --- | --- | --- | --- | --- |
| OLMo-2 Q/K normalisation | [#1](https://github.com/project-89/coherence-llm/pull/1) | `40842068b66f047a32a69b1e764dd763de6083c3` | PASS | 0 failures, 0 warnings, draft and live |
| MonoidFold prefix causality | Held for approval | Pending | Original FAIL, revision PASS | 0 failures, 0 warnings, both drafts |
| FoldKV batch remap | [#2](https://github.com/project-89/coherence-llm/pull/2) | `0cbb0bbbecd4c09631d9961dc18d2ea11ac52bc5` | PASS | 0 failures, 0 warnings, draft and live |

The original MonoidFold patch disables retrieval for all multi-token calls. The local first-query revision passed the blinded audit and all CPU and hygiene gates. Publication approval for the revised patch is pending.

All three original CPU witnesses failed on base and passed on their independent patches under `-I -B`, `-I -O -B` and `-I -B -W error`. Base, individual patches and combined patches each reported 37 passed and 1 skipped. Published titles, bodies and head SHAs matched the staged payloads.

[Blinded audit verdict](pr_gate_evidence/audit/verdict.txt) · [CPU matrix](pr_gate_evidence/regression/evidence/r4.log) · [Apros output](pr_gate_evidence/prose/apros.log) · [Hygiene](pr_gate_evidence/hygiene.log) · [Revised audit](pr_gate_evidence/revision/audit/verdict.txt) · [Revised CPU matrix](pr_gate_evidence/revision/regression/evidence/r4.log) · [Revised apros](pr_gate_evidence/revision/apros.log)
