# n0sys Phase 1 Receipt -- Strike O-2 (C-01)

Date: 2026-12-31
Scope: Phase 1 fixtures F5/F6/F7 + exact adjudication verification suite,
built inside `n0sys_phase1_work/` as a clean extension of the R4-sealed
Phase 0 baseline. Phase 0 directory `n0sys_phase0_work/` was NOT modified.

## Phase 0 Non-Regression Proof

| Tool | Result | Detail |
|---|---|---|
| `verify_phase0.py` | 65/65 PASS | Ledger 65==65, RC=0 |
| `mutate_phase0.py` | 79/79 KILLED | 0 survivors, 0 misattributed, 0 crashes |
| 3-mode parity (-I -B / -I -O -B / -I -B -W error) | byte-identical | All Phase 0 tools |

Phase 0 source files copied into Phase 1 are byte-identical to the originals
(sha256 match per SHA256SUMS.txt). Internal tracking IDs (seq-NN references,
team handles) and em/en dashes were cleaned from copied prose files.
`docs/SOP27_CONSTRAINTS.md` and `.swarm_briefs/` were excluded per the
coordinator note resolution.

## Phase 1 R4 Counts

| Tool | Checks/Mutants | Result |
|---|---|---|
| `verify_phase1.py` | 29 checks | 29/29 PASS, ledger 29==29 |
| `mutate_phase1.py` | 29 mutants | 29/29 KILLED, 0 survivors, 0 misattributed, 0 crashes |
| `independent_checks.py` | 27 checks | 27/27 PASS, ledger 27==27, zero shared code |
| `run_r4.py --write --jobs 2` | all gates | RC=0, gates_ok=true |
| `run_r4.py --check --jobs 2` | all gates | RC=0, problems=0 |

All 5 tools (verify_phase0, mutate_phase0, verify_phase1, mutate_phase1,
independent_checks) run in 3 isolated Python modes with byte-identical
stdout and consistent receipt hashes. Strict CLI probes (--bogus,
-h --bogus) exit 2 with clean stderr for all 6 CLIs.

## F5 Exact Verified Numbers (72-Chain Singleton vs. Contested)

| Metric | Value | Verified by |
|---|---|---|
| Weak singletons (confidence 1/4) | 52 | independent_checks + verify_phase1 |
| Strong singletons (3/4 x10, 7/8 x10) | 20 | independent_checks + verify_phase1 |
| Total valid singletons | 72 | independent_checks + verify_phase1 |
| Contested pairs | 10 | independent_checks + verify_phase1 |
| Revoked singletons | 5 | independent_checks + verify_phase1 |
| Perfect single thresholds | 0 | exhaustive rational sweep (both < and <=) |
| Max valid when contested perfect | 20/72 | exhaustive rational sweep |
| Split protocol: valid verified | 72/72 | real graph API |
| Split protocol: contested correct | 10/10 | real graph API |
| Split protocol: revoked refuted | 5/5 | real graph API |
| F5 graph integrity | OK | verify_integrity() |
| F5 build errors | 0 | public API build |
| F5 queries | 97/97 PASS | real graph API |

## F6 Exact Verified Numbers (Pairwise Impossibility G1 vs G2)

| Metric | Value | Verified by |
|---|---|---|
| G1 verdict on B | verified | real graph API + independent model |
| G2 verdict on B | refuted | real graph API + independent model |
| Pairwise features on (A,B) | byte-identical | ("Statement A holds", "Statement B holds", "supports") |
| Closure hashes | distinct | g1=ffcc9e68... g2=c8ff70e7... |
| Probe worlds | 4 | all with 2 edges, identical pairwise features |
| Probe verdict split | 2 verified / 2 refuted | real graph API + independent model |
| Max pairwise-only accuracy | 1/2 (exact Fraction) | exhaustive enumeration |
| Kill gate | PASS | no pairwise-only classifier separates G1/G2 |

## F7 Exact Verified Numbers (1/4 < 1/2 < 3/4 Non-Separability)

| Metric | Value | Verified by |
|---|---|---|
| N_quarter score | 1/4 | fixture JSON + independent parse |
| N_half score | 1/2 | fixture JSON + independent parse |
| N_three_q score | 3/4 | fixture JSON + independent parse |
| N_quarter status | verified | real graph API |
| N_half status | refuted | real graph API |
| N_three_q status | verified | real graph API |
| Perfect single thresholds | 0 | exhaustive 7-interval sweep (both < and <=) |
| Split protocol | 3/3 | real graph API |
| F7 graph integrity | OK | verify_integrity() |

## Cleanliness Scan (AST-folded, all 27 tracked files)

| Check | Result |
|---|---|
| Internal ID prefixes (LPI-, SOP-, ASTRA-, OPUS-, AUDIT-, EXP-, CS-) | 0 violations |
| Internal seq-NN references | 0 violations |
| Home paths ([REDACTED_SECRET:unix_home_path]) | 0 violations |
| Em/en dashes in prose | 0 violations |
| AST lint: float/complex literals/calls | 0 violations (14 Python files) |
| AST lint: bare assert | 0 violations |
| AST lint: true division (/) | 0 violations |
| AST lint: eval/exec/subprocess in runtime modules | 0 violations |
| __pycache__ directories | 0 |

## SHA256SUMS.txt (27 files, sha256sum -c RC=0)

```
8dd28c53105c38ecaecfde11437fb608743ea63e955a54526e2828dcdbbea070  INTERFACE_CONTRACT.md
754270b1be655b134fff6fec61f897b077b4cd3c139e8cc4208e9f2e44cdec9c  PHASE1_REPORT.md
59785e492ed1d745e11fd5c8f4735a6678222382e53ccc01086a4d634bd8ac4f  README.md
8c49c5e5e619f5a9289730e7466d99b93f9618a3af86aad61ef9981d03e0fa8a  docs/ISSUE1_EXCERPT.md
e66d1606ea4c695a56908582e015c3f99edd40f8ac873e058389484d91038c49  docs/PHASE0_SCHEMA.md
a3306d5fa5ac40a2fad8595428bc91cdcd7b117dd7eee8a08a9db4cec13eed02  docs/VERGE_SCHUR_SPEC.md
00a2c8cc720d103f1904874b2bcd049dff371572dac9400b796528c1d75dd119  fixtures/F1_conditional_vs_unconditional.json
23a3485604d731e67e896f6edd41fb2fa3cf895f81303647eea38dba98d44dbd  fixtures/F2_withdrawn_numerical.json
e943f6d8f2ea20b4eb2cf72f5762e5c44b85c11efeaa9c0a69f9352b4014de75  fixtures/F3_misleading_vocabulary.json
0f21c362043d0766076bef64bc63124810377dcc810d3dd61e3f1d34eb55df6c  fixtures/F4_verge_schur_9_2.json
cd5e740666a0574beb46c21cc69393e3aee9fb93395a21e1f38f0469ccc15cdb  fixtures/F5_singleton_vs_contested_72.json
357e039074dc8129d07b91fa8ec0b6d24304eaa3d84c89c295ed72cd46ed79f0  fixtures/F6_pairwise_impossibility_G1_G2.json
ded6bc655df80ae3e0bfa80113e5f295ae7d9b7bb3aec19115371a62de44ab8d  fixtures/F7_threshold_impossibility_quarter_half_threequarters.json
ca55d2aa3611c5e9466f2ad64cf34428e8c0cd4a7bd9bcc5dcb80a30e261e700  fixtures/__init__.py
0ed8fdd47eb5fc11b1bcfd277d5ced8fe77105669eee4ec69c517aa18c9358a8  fixtures/known_answers.py
fb128f96e6c045303da76d1b543ce036c077d92f5f68c8212f4995bd8fc20f93  n0sys/__init__.py
491b69f8216279e8959f66e514e7b977e505e4f06bd53190ce59029b280a5bfd  n0sys/adjudicate.py
1bd43e03a57c4b1af7d91d1ac270871303bbb7a15d8179c097f3708d3dd8b001  n0sys/graph.py
877e87ac9a5c6da72e20263164790aa005cfcde12aa0c86c9e6d59083cd34503  n0sys/independent_checks.py
721e85367591f627f3399baa0e4f615a532149b1aaef038628223a31e9a1a22c  n0sys/mutate_phase0.py
d36a36079152d3d4e7cb665801c8ab3319133f4da777929fd6629dcabbd9d594  n0sys/mutate_phase1.py
1c79193e74facdbfee34b0e75ea5a2e9aa6143fd277d26fc8451fb0095331c28  n0sys/run_r4.py
cd7a6912ee0c5dd12f7efabe5e27ea2b70b84ac719dfa77ad094603b8e20585f  n0sys/runner.py
a2f1b022bc7ada7cc80a845f6ff7fa98a6588b776d491e688a9f1a10444bac8b  n0sys/schema.py
016011c0f237dd5f1375bbc6aae3f0ac8ffac26e642a3087f9f784b1c04814ea  n0sys/verge_adapter.py
70e7b47e69060c3b6c6209908bfc003b12c504f8a3e973b0d606603179457c72  n0sys/verify_phase0.py
57978bc754bd2d6e78b0451352982940cf21b1b845e96b1b9c616d15f09cf17e  n0sys/verify_phase1.py
```

## R4 Receipt Hashes

| Tool | Receipt hash |
|---|---|
| verify_phase0.py | ddf4a693c99a6bc0191c0dae2a226586dd8e279740d214822c50f535ebcd7ee8 |
| mutate_phase0.py | 339d3436b2ae66e7aca05f02de34cd15c80c76290588f64197215c4baa7a0d39 |
| verify_phase1.py | 7bcdc68e53569a5ad0fbd4a904167e32e360498114b247e33aec34c449b1a01b |
| mutate_phase1.py | f7fffb3b537148f6f39f31607d57c1e88977d73053910466bfe96ba96a417242 |
| independent_checks.py | 7ac4406558e134bbf4b62b8915c2c7b8f13c7376382a8eeb6fa85a47bef6669c |
| run_r4.py --write | 75530ddb377da4548287fe4bd62bc14346d1733e0f2ec113ec0eb4c5a3e6041d |
| run_r4.py --check | 4fd21b3cf3b08dac42e4d1f714de51d6f5098db33eef5abe1570684dd708a512 |

## Deliverable Files (29 total in n0sys_phase1_work/)

- n0sys/: schema.py, graph.py, adjudicate.py, verge_adapter.py, runner.py,
  __init__.py (Phase 0 core, unchanged); verify_phase0.py, mutate_phase0.py
  (Phase 0 verification, unchanged); verify_phase1.py, mutate_phase1.py,
  independent_checks.py, run_r4.py (Phase 1 additions/extensions)
- fixtures/: F1-F4 JSON (Phase 0, unchanged), F5/F6/F7 JSON (Phase 1 new),
  known_answers.py, __init__.py
- docs/: PHASE0_SCHEMA.md, VERGE_SCHUR_SPEC.md, ISSUE1_EXCERPT.md
- Root: INTERFACE_CONTRACT.md, README.md, PHASE1_REPORT.md,
  R4_RECEIPT.json, SHA256SUMS.txt
