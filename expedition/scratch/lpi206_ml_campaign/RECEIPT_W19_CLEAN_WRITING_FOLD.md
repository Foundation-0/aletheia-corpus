# RECEIPT W19-FOLD-CLEAN-WRITING
Fetched from `[REDACTED_SECRET:private_org_ref]/corpus` (main), commit `b3e9687f0ef759c87a76aebb21208163eb6d1bd5`:
`skills/clean-writing/SKILL.md` (v1.9.2, Proteus, MIT); also `skills/apros/SKILL.md`, `principles/writing.md` for context.
Verbatim copy: `~/.agents/skills/apros/references/clean-writing.md`, sha256 `d5c3fbd60d3b068b6eab95d1e86a137f324ba3d548ac51ecb1de707ddef3929c`.
Folded into `~/.agents/skills/apros/SKILL.md` (zero U+2014; fixed 2 pre-existing em dashes):
core rule; plain-language floor + stranger test; hyphen-compound and method-name rules;
approval boundary (exact-text lock); short corrections; review style; evidence-led register;
auto-post disclosure; no @-mention of thread owner; forbidden closing jobs;
full AI-tell list; sweep-as-blocking-gate; banned openers; worked example; long-document rules;
--dupes rule; mandatory load; handoff rules (task/speaker match, style modes, evidence, tooling fallback).
Gate upgraded (`scripts/verify_apros_gate.py` sha256 `03d2955835735845e2da22798d8c26a0ce1c29efb0c96874c4cb60c5956f7a6d`):
A4 extended (30 new tell phrases, sentence-openers, regex tells, frame openers); new A6 @-mentions
(email/LaTeX exempt), A7 `--dupes` (skips .tex), A8 >420-char paragraph warning (tables/code exempt).
Zero bare asserts (AST-verified); test file updated, 65 tests.
3x `--self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical, 70/70 PASS; unittest OK rc=0 x3.
`--skip-hygiene references/source-examples.md`: rc=0, 0 failures, 5 A8 warnings (source's long paragraphs,
lines 21/33/64/103/111). SKILL.md self-gate: A1 hits only for literal ban docs in inline code, as before.
