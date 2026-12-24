=== FLEET CALIBRATION LEADERBOARD (data/calibration_results.jsonl) ===
| CLI / model [thinking]             |   P1 |   P2 |   P3 |   P4 |   P5 | Overall |  Pass |      Time | Recommended role |
|---|---|---|---|---|---|---|---|---|
| claude/claude-opus-5-5#high        | 100% | 100% | 100% | 100% | 100% |   100% |  5/5 | 335275 ms | fleet-lead-generalist |
| codex/gpt-6.3-astra#high           |  33% | 100% | 100% | 100% | 100% |    95% |  4/5 | 272957 ms | adversarial-falsifier+invariant-discoverer+cross-domain-bridge+exact-r4-verifier |
| hermes/deepseek/deepseek-v4.1-flas | 100% | 100% | 100% | 100% | 100% |   100% |  5/5 | 198121 ms | fleet-lead-generalist |
| hermes/tencent/hy4#high            | 100% | 100% | 100% | 100% | 100% |   100% |  5/5 | 1191727 ms | fleet-lead-generalist |
| opencode/opencode-go/glm-5.3#high  |  33% | 100% | 100% | 100% | 100% |    95% |  4/5 | 1121708 ms | adversarial-falsifier+invariant-discoverer+cross-domain-bridge+exact-r4-verifier |
| qwen/definitely-not-a-real-model-x |   -- |   0% |   -- |   -- |   -- |     0% |  0/1 |  60090 ms | needs-supervision |
| vibe/mistral-5-0-flash#high        |  33% | 100% | 100% | 100% | 100% |    95% |  4/5 | 837001 ms | adversarial-falsifier+invariant-discoverer+cross-domain-bridge+exact-r4-verifier |
| vibe/mistral-5-0-nano#high         | 100% | 100% | 100% | 100% | 100% |   100% |  5/5 | 478517 ms | fleet-lead-generalist |
