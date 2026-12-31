# n0sys Phase 0 — Deterministic Controls Report
Swarm n0sys-phase0-swarm (lead / schema-arch / verge-adapter / adversary-qa), 2026-12-31.
Scope: Phase 0 deterministic controls, Foundation-0/n0sys Issue #1 — pure stdlib, exact rational arithmetic, zero network / LLM / corpus-code execution.

## Deliverables (21 files in SHA256SUMS.txt; sha256sum -c RC=0)
- n0sys/{schema,graph,adjudicate,__init__}.py (schema-arch): versioned append-only
  content-addressed evidence graph + query-time adjudicator over the full
  transitive proof/retraction DAG.
- n0sys/verge_adapter.py + fixtures/ (verge-adapter): exact-rational pencil
  certificate verifier (LDL^T + ray + interval + assumption compat), backend
  protocol, 4 known-answer fixtures F1-F4 (canonical JSON + loader).
- n0sys/{runner,verify_phase0,mutate_phase0,run_r4}.py (adversary-qa): bounded
  runner, 0-shared-code verifier, in-memory mutation suite, 3x-R4 harness +
  AST linter + sums generator/checker.
- docs/PHASE0_SCHEMA.md (authoritative spec), INTERFACE_CONTRACT.md (locked wire
  contract §1-12), R4_RECEIPT.json, SHA256SUMS.txt.

## Key design points
- schema_version "0.1.0"; canonical JSON; SHA-256 content IDs incl. seq.
- Node kinds claimed|proven_under_assumptions|numerical_observation|refutation;
  edge kinds supports|refutes|retracts|depends_on|transfers_to;
  dependency_closure_hash per edge (pre-insertion upstream closure incl. src) —
  edge classification is a global closure property, not pairwise.
- AdjudicationResult wire dict = exactly 6 fields; fail-closed statuses:
  verified|refuted|rejected_incompatible_assumptions|rejected_unsupported_promotion|
  abstain_incomplete_closure|abstain_unresolved_conflict.
- Invariants: append-only, acyclic proof deps, per-kind assumption-subset guards,
  fail-closed promotion, verify_integrity() tamper detection.

## Adversarial catches resolved (lead-reproduced, owner-fixed, re-verified SEALED)
1. HIGH seq-27: adjudicate_transfer returned verified into abstain/rejected
   targets (fail-closed violated). Fixed: verified only if target itself
   verified; rejected_* propagates; abstain_* -> abstain_incomplete_closure.
2. MEDIUM seq-28: canonical_assumptions aliased caller dicts — stored records
   mutable after add_node. Fixed: deepcopy at ingestion (nodes + edges).
3. LOW seq-29: wrong-typed cert domain_tag/assumptions bypassed generic
   pre-checks (lenient verifier -> verified). Fixed: fail closed pre-verifier.
4. seq-23/24: stale milestone hashes/filenames caught by lead disk check;
   corrected hashes re-posted (seq-30). seq-43/44: WIP syntax error in
   verify_phase0.py flagged; milestone gate = clean compile+run under -I -B.
5. seq-47/48 ruling: equivalent-mutant policy for the implied M(α*)-symmetry
   sub-check (mutation granularity = independently falsifiable checks).
Campaign otherwise clean: all cycle / assumption-drop / transitive-retraction /
tamper probes rejected, 15/15 forged Q_Schur certs rejected, verifier never
raises on garbage input.

## Verification battery (run independently by lead, PYTHONDONTWRITEBYTECODE=1)
- verify_phase0.py: RC=0, 65/65 checks PASS, ledger 65==65, 0 stderr; 3x modes
  (-I -B / -I -O -B / -I -B -W error) byte-identical stdout (c80a496f…).
- mutate_phase0.py: RC=0, 79/79 KILLED, 0 survivors, 0 misattributed, 0 crashes,
  65/65 checks covered, in-memory only; 3x byte-identical (1a0ea067…).
- run_r4.py: --write RC=0 deterministic (re-run byte-identical receipts);
  --check / default RC=0 problems=0 fresh gates ok; strict CLI exit 2 clean on
  --bogus and -h --bogus; AST lint 11 files 0 violations; 0 pycache.
- sha256sum -c SHA256SUMS.txt: RC=0, 21/21 OK, relative paths only.
- Leak scan (n0sys/, fixtures/, docs/PHASE0_SCHEMA.md, SHA256SUMS.txt,
  R4_RECEIPT.json, INTERFACE_CONTRACT.md): 0 home paths, 0 internal IDs,
  0 vendor names, 0 pycache, 0 eval/exec/subprocess in runtime libs; 2 grep
  hits confirmed false positives (json.loads("[0.5]") float probe; "assert"
  in a docstring).
- Fixtures independently reproduced by lead: 29/29 queries + expected
  write-errors, 0 mismatches; verify_integrity ok on all 4 graphs; F4 covers
  valid / 7 forgeries / 3 assumption-incompatible sub-cases, all as specified.

## SHA-256 checksums (full 64-hex list in SHA256SUMS.txt)
schema.py a2f1b022bc7ada7cc80a845f6ff7fa98a6588b776d491e688a9f1a10444bac8b | graph.py 1bd43e03a57c4b1af7d91d1ac270871303bbb7a15d8179c097f3708d3dd8b001
adjudicate.py c81aebdf19fdcb216117163988fd611ab2c5685e20f93d24ca173c01531c1832 | __init__.py fb128f96e6c045303da76d1b543ce036c077d92f5f68c8212f4995bd8fc20f93
verge_adapter.py 016011c0f237dd5f1375bbc6aae3f0ac8ffac26e642a3087f9f784b1c04814ea | runner.py cd7a6912ee0c5dd12f7efabe5e27ea2b70b84ac719dfa77ad094603b8e20585f
verify_phase0.py 2bcaccca64a480cf5b6cb333b6e1e2c99146e369e2081dbbea6a372bc802f751 | mutate_phase0.py 5aa13da9200445b6fa9a793bff31e1f232188b67ab227017637666a176ab63f6
run_r4.py 99c68ef48720aacf2eb9726664bd6799c383bf04e8601ec21e2a96925e405a86 | known_answers.py 0ed8fdd47eb5fc11b1bcfd277d5ced8fe77105669eee4ec69c517aa18c9358a8
fixtures/__init__.py ca55d2aa3611c5e9466f2ad64cf34428e8c0cd4a7bd9bcc5dcb80a30e261e700 | F1-F4 JSON 00a2c8cc… / 23a34856… / e943f6d8… / 0f21c362…
PHASE0_SCHEMA.md 2ea5534922f1a3eb29dd78697ba3748e6cbe903ce96cb381e095e9daf83a956e | INTERFACE_CONTRACT.md 61959e948ae2f170a087c3459bdfdd29268eb6691cc5d6c51e84781f1e4c7153
R4_RECEIPT.json 75e370b6cfc68934a9bc0f0f025b234b404f51a5a4b906b78257a652753a1529 | SHA256SUMS.txt 1c6f4155564118891d9d58d0f471d2a725b967108dc8760e58e3abe0e28695e1

## Notes for the coordinator
- Root dev/attack scripts deleted before final receipts (scope ruling: deliverable set only).
- docs/SOP27_CONSTRAINTS.md (pre-existing briefing context, outside the hygiene scan scope) is in SHA256SUMS.txt via the docs/*.md ruling and contains internal tracking IDs — decision requested on excluding it from the public deliverable set.
