# Third-party PR receipt · 2026-12-26

Raz approved posting both sets on Dec 26. Verification was CPU-only with no `lake build` or Claude usage.

| Target | Status | Head |
| --- | --- | --- |
| [project-89/coherence-llm#3](https://github.com/project-89/coherence-llm/pull/3) | OPEN | `23b31fa29484257fed8bb5d1d69b08b53cd8e34b` |

- Coherence LLM current main `276a18aa050165c49a85b4ed74df029804f6c673`. Prefix delta `10.1824045 → 0` in all three CPU modes. Pytest 51 passed, 1 skipped on base and head.
- Coherence LLM staged and live prose gates `0/0`. GitHub title, body and head matched the staged payload. Temporary worktree removed. [Evidence](portal_coherence_llm/pr_gate_evidence/publication/)
- MarsMV4 master matched `420e29b58196f2a6270bd178c97a2411ea9bc08f`. All six source patches passed the fresh three-mode CPU replay using synthetic fixtures. CUDA and Metal execution were not run.
- MarsMV4's six independent patches passed the blinded audit and staged prose gates `0/0`. The diffs preserve `LICENSE` and notices and add no weights or data. [Evidence](portal_marsmv4/evidence/pr_publication/)
- MarsMV4 is held pending clarification of the zero-redistribution instruction. GitHub's public fork copies the bundled checkpoint and four datasets. No fork or PRs were created. The temporary clone was removed.
