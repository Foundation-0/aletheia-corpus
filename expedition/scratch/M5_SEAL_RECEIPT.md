# M5 SEAL RECEIPT — S254 `aletheia-lean-triage` — 2026-12-01 — ZERO retrain; all P1/P2 already closed on disk (no new code edits; see STAGE_M5_REPORT.md "Blinded audit closure").
P1 config.json SHA-256 vs SHA256SUMS before parse: CLOSED — train_lean_triage.py:232-239; test_23 loader+CLI config-tamper fail-closed (PASS x3).
P2 file-level split disjointness: CLOSED — load_corpus checks track / (track_group,file) / relpath on all split pairs; test_24: 0 overlap, 1,261 files single-split.
P2 max_abs_err scope: CLOSED — legacy field labelled tier-only; live tier 0.006319016 / family 0.007218003 / joint 0.007218003 (both ≤0.05); test_09 bounds both heads.
P2 R5 quarantine self-certification: CLOSED — test_25 independent oracle (0 `:=` in 16,537 goals; tokenizer flags ⊆ 25 quarantined ids, 0 retained; feature replay 0 mismatch); builder frozen.
Tests 3x -I (`-I -B`, `-I -O -B`, `-I -B -W error`): test_build_lean_corpus.py 17/17 OK x3 · test_lean_triage.py 25/25 OK x3.
audit-check --safety-scan: PASS (9 files, 0 findings) · sha256sum -c SHA256SUMS: 5/5 OK · WEIGHTS=0 / ELF=0 in expedition/ (weights only under $HOME/hf-releases/aletheia-micromodels/m5-lean-triage/).
config.json aa5d718bf072b71d73905c2ba5833defad069559d3921cfe8782a8a055022ad7
model_int8.json 695ffb20ad02271c6c84c2d182e87af282f9623cdfb0b8875cf49e63a34695e6
model_fp32.json d947d8dcccc7b80908c0caf0ea3b194b9626938309eebf8c247815e71d08c1c4
corpus c68cfd677ebe0421552be95a25fdf5a78839b9cb5bf67f069f4adeb2411ee0d9 · preds a2d248ab374ce03feea217ad4279d17de411a773af77aef2215fd93784ab3d3e
