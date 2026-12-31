**VERDICT: FAIL | P0:7 | P1:7 | P2:5**

The original replay passed, but substantive mutations survived verification and independent tests exposed unsound promotions.

**File delivery blocked.** The project directory is mounted read-only. Automatic approval rejected both attempts to create the requested verdict file with `approval request failed`. The snapshot remains unchanged.

The completed 34-line verdict follows.

```markdown
VERDICT: FAIL | P0:7 | P1:7 | P2:5

## Blocking findings
- P0. Changing all 52 weak F5 payload scores to 3/4 makes perfect separation possible. Changing N_quarter to 3/4 does likewise in F7. Each passed both verifiers with unchanged stdout. n0sys/verify_phase1.py:329-340,639-644 and n0sys/independent_checks.py:526-584,902-964.
- P0. Both verifiers accepted 52 duplicate weak entries with empty F5 queries and a false sweep row, and separately empty F7 queries and intervals. n0sys/verify_phase1.py:236-264,647-663 and n0sys/independent_checks.py:608-637,977-1004.
- P0. Adding a third edge duplicating support to every probe world passed both verifiers, violating the two-edge premise. PHASE1_REPORT.md:79-94, n0sys/verify_phase1.py:493-528 and n0sys/independent_checks.py:727-753,797-827.
- P0. The prose gate searches for isolated substrings. A scratch copy with both score changes and the reported upper bound changed from 20 to 19 passed fresh --write and --check. PHASE1_REPORT.md:34-36 and n0sys/run_r4.py:14-16,336-362.
- P0. Restricting counteredges to retracts changed B retracts A, C refutes B from abstention to refuted. All five tools retained identical stdout hashes and exited 0. n0sys/adjudicate.py:538 and n0sys/verify_phase0.py:2430-2446,2752-2769.
- P0. A rejected F4 forged_bad_ray node used as sole support produced a verified downstream promotion with clean integrity. A numerical observation also sufficed. INTERFACE_CONTRACT.md:61-64, n0sys/graph.py:280-322 and n0sys/adjudicate.py:316-361,601-602.
- P0. The valid 9/2 certificate verified a node explicitly stating the exact Q_Schur threshold is 4. The certified conclusion is unbound. n0sys/adjudicate.py:372-394,440-456 and n0sys/verge_adapter.py:483-522,696-720.

## Significant gaps
- P1. F6 has four node records per graph. Bp is queried. B itself abstains in G1. Both proof closures have roles {A,B,Bp}. Metadata and sequence numbers change IDs. Appending only C retracts A flipped Bp without changing its hash. PHASE1_REPORT.md:61-70, fixtures/F6_pairwise_impossibility_G1_G2.json:1 and n0sys/adjudicate.py:219-237.
- P1. Limit F6 to fixed edge indices returning only statement pairs and kind. Metadata varies. Reading the retraction destination solves 4/4. The checker groups observations and takes majorities without enumerating trees. PHASE1_REPORT.md:72-75,86-102 and n0sys/independent_checks.py:783-825.
- P1. One countered refuter masks a second uncontested refuter. The engine abstained despite an active withdrawal. INTERFACE_CONTRACT.md:88-91,224-226 and n0sys/adjudicate.py:532-555.
- P1. A supports edge requiring H between unconditional endpoints yielded unconditional verified promotion. Promotion also accepted a changed domain. n0sys/graph.py:295-322,398-423 and n0sys/adjudicate.py:339-361,557-580.
- P1. S supports T, promoted Tp refers to T, then Tp supports S. Integrity passed and Tp verified despite circular proof ancestry. n0sys/graph.py:462-492,594-613 and n0sys/adjudicate.py:150-167,219-231.
- P1. A verifier raising TypeError with node context was retried without it and returned verified. A callback editing its certificate corrupted graph integrity during a query. n0sys/adjudicate.py:362-365,440-456, n0sys/graph.py:103-109 and INTERFACE_CONTRACT.md:53-56,74-75.
- P1. All 29 mutations change verifier predicates, counts or expected statuses. None changes the adjudicator or independent model. A forced ZeroDivisionError in the targeted check was classified as killed. n0sys/verify_phase1.py:713-801,854-860 and n0sys/mutate_phase1.py:130-158,229-248.

## Precision and release hygiene
- P2. No runtime helper imports or identical adjudicator function bodies found. Both verifiers contain identical JSON, hash, duplicate-key and registry helper bodies. Narrow zero-shared-code wording to import independence. PHASE1_REPORT.md:5-8, n0sys/independent_checks.py:28-34,54-59,83-89,366-370 and n0sys/verify_phase1.py:51-65,157-161.
- P2. Strict acceptance requires tau < 1/4 at the weak boundary. Conflict handling precedes proof revalidation. PHASE1_REPORT.md:37-39,49-53, n0sys/independent_checks.py:553-560 and n0sys/adjudicate.py:532-557,601-602.
- P2. Reconcile object-only payloads, permissive JSON predicates and superseded build/expected signatures. INTERFACE_CONTRACT.md:28-30,127-129,250-256, n0sys/graph.py:228-235, n0sys/schema.py:105-120 and fixtures/known_answers.py:151-156,212-224.
- P2. Distinguish implemented synthetic controls from the proposed discovery benchmark. README.md:18-20, PHASE1_REPORT.md:1-8 and docs/ISSUE1_EXCERPT.md:10-15 use different status and phase descriptions.
- P2. Remove internal workflow notes and the reconstructible prefix list. The scanner omits Users paths and vendor checks. INTERFACE_CONTRACT.md:3-5,181-186, docs/PHASE0_SCHEMA.md:148-149 and n0sys/run_r4.py:81-91,275-311.

## Independent evidence
- Original snapshot passed sha256sum 27/27 and read-only R4 --check --jobs 2, exit 0. All 15 separate runs exited 0 with empty stderr and identical bytes per tool. No bytecode remained.
- Phase 0 passed 65 checks and killed 79 registered mutants. F1-F4 validation passed 31/22/29/68 checks. F4 gave ray forms 4 and -18, threshold 9/2 and LDL pivots 9/2, 16/9, 0. Phase 1 passed 29 checks, killed 29 registered mutants and passed 27 independent checks.
- Isolated /dev/shm script with no snapshot imports matched all 18 F5 and 14 F7 sweep rows. F5 verified 52+10+10 singletons, resolved 10 pairs and refuted 5 revoked. Zero perfect cuts, at most 20 valid with all pairs correct. F7 best 2/3, split 3/3.
- G1/G2 had identical local support triples and opposite Bp statuses. Worlds split refuted/refuted/verified/verified. All 202 binary trees of depth at most two allowing stops and repeat probes scored 1/2 on uniform worlds.
- All 14 Python files passed AST checks for asserts, floating/complex literals and calls, and true division. Exact calculations used no floats. n0sys/verify_phase0.py:1633-1635 creates 0.5 only for rejection tests. No raw home paths, tracking IDs or en/em dashes across 27 entries and both metadata files.
- README.md:18-40,45-46 describes a proposed discovery experiment. The cited Kernels results agree with PRs 110 and 112. These synthetic fixtures do not run the Math0 comparison in docs/ISSUE1_EXCERPT.md:10-15.
```

Prior-art figures were cross-checked against [Kernels #110](https://github.com/Moissanite-Labs/kernels/pull/110) and [Kernels #112](https://github.com/Moissanite-Labs/kernels/pull/112).
