# Brief: `fixer-s231-r1` — Surgical CPU-Only R1 Fix for `Track S231` (`S231-M1` + `S231-L1..L7`, ZERO GPU!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU, preserve locked `PREREG.json` `24e69a57` & raw GPU `paired_outcomes.json` `af752b98` verbatim!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S231-QA-SELFDISTILL-R1.md` (`0H / 1M / 7L`)
- Track dir: `$HOME/Projects/expedition/track-s231-qa-selfdistill-k2/`

## Mandatory Surgical Fixes
1. **`S231-M1`:** Harden `scan_python_ast_source` (`py:485-665`) against `vars`/`__dict__`/`__builtins__`/`setattr`/`sys` subscript/attr access AND constant-folded / split-literal label keys (`"gold"+"_idx"`, f-strings, `join`, dict unpacking) inside `LABEL_FREE_GUARDED_FUNCS` — add R5 selftests proving EVERY bypass is caught!
2. **`S231-L1..L7`:** Resolve clean LOWs (`1e-999->0.0`/`-0.0` JSON check, `_assert_unlabeled_qa_item` check, bind `immutable_anchors`, `PARTIAL_UNLOCK` threshold alignment, R5 bounds/coverage, `AE` vs `AC` denom guard, NVML `__exit__` join timeout).
3. Verify: `--cpu-selftest` PASS, CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`) PASS, `6x -I` R4 `--check` bit-identical PASS, `audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`.
4. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure summary & SHA-256s) + `swarm_wait` in the SAME final turn.
