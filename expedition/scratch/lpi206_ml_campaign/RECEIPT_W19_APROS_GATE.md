# RECEIPT W19-APROS-GATE — SOP-26 Option A mechanical apros prose gate

Files (SHA-256):
- scripts/verify_apros_gate.py  df3dff86b13b810fd6a9e45c7a13a9647d3eb4389a743383a7af56e0dc80f112
- scripts/test_verify_apros_gate.py  3da29ef1ca16affdfdf133f87f87c4b65e8237bce069465a24bf1fe82d84ac3f
Bare asserts: NONE (AST-verified in both files).

3x R4 self-test (python3 -I -B / -I -O -B / -I -B -W error): rc=0 each,
byte-identical stdout SHA-256 8094a0f26721bbc824121dd600d68aeddca1ee73689fcf1c0997a8d8e90cd39d
(self-test 26/26 PASS, internal digest c57fb32d94830832738d09cd139e28ef2f1f491d56673b09bbb6c19a0aedc67f).

unittest: Ran 32 tests, OK, rc=0 in all 3 flag modes (-I -B, -I -O -B, -I -B -W error).

Live regression Paper 2 v1 (interp_headline_paper, venv python -I -B): rc=1 FAIL CLOSED on all 3;
A1 counts: paper.md 33 (U+2014), paper.tex 33 (latex-dash3 `---`), paper.pdf 33 (U+2014 via pymupdf). Total 99 failures.

source-examples.md with --skip-hygiene: PASS, rc=0, 0 failures, 0 em dashes.

Raw logs: scratch/lpi206_ml_campaign/gate_verify/ (selftest_*.txt, paper2_v1_regression.txt).
