# VIBE-FIX-N0SYS-PHASE1 Receipt
Status: ALL 19 findings resolved. R4 gates pass 3-mode parity.
## P0 (7/7)
- P0-1 F5 weak scores pinned 1/4: verify_phase1.py:1158
- P0-2 F5 duplicate/empty blocked: verify_phase1.py:1158
- P0-3 F6 two-edge premise: verify_phase1.py:1444
- P0-4 Prose gate template-bound (78 lines): run_r4.py:342
- P0-5 All counteredge kinds: adjudicate.py:765-774, verify_phase1.py:757
- P0-6 Rejected/numerical premises blocked: graph.py:292, verify_phase1.py:829
- P0-7 Cert-to-claim binding: adjudicate.py:148, verify_phase1.py:884
## P1 (7/7)
- P1-1 F6 node records pinned: verify_phase1.py:1444
- P1-2 202-tree enumeration: independent_checks.py:985
- P1-3 Uncontested refuter not masked: adjudicate.py:774, verify_phase1.py:796
- P1-4 Conditional supports blocked: graph.py:559, verify_phase1.py:938
- P1-5 Circular ancestry rejected: adjudicate.py:276, verify_phase1.py:1007
- P1-6 No verifier retry, snapshots: adjudicate.py:148, verify_phase1.py:1078
- P1-7 Mutation 41/41 semantic kills, 0 crash-as-kill: mutate_phase1.py
## P2 (5/5)
- P2-1 import independence wording; P2-2 strict tau<1/4; P2-3 object-only payloads: PHASE1_REPORT.md, INTERFACE_CONTRACT.md, schema.py
- P2-4 synthetic vs discovery distinguished: README.md Status; P2-5 scanner Users paths: run_r4.py
## Verification
- run_r4.py --check: 3-mode parity, exit 0, receipt_hash 4fd21b3c...; SHA256SUMS.txt: 27/27 OK, digest 11e61e8e...b4adaa59; R4_RECEIPT.json: f262a874...a8119b52
- mutate_phase0: 79/79 killed; mutate_phase1: 41/41 killed; 0 survivors/crashes; verify_phase0: 65/65; verify_phase1: 41/41; independent_checks: 27/27
- apros gate: 0 failures, exit 0 (15 A8 warnings, advisory); PYCACHE=0; permissions 0644
