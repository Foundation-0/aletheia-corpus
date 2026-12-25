# SLEEP_PAPER_AND_PEEL_RECEIPT (2026-12-25; CPU-only, 0 GPU, 0 push, 0 PR/submission mutations)
1. Branch `feat/sleep-paper-exact-operator-braid` from `origin/main` `065718fc48e6f0ecc0bd0b6cc5bf6a578a65fe69`; worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/quant_sleep_paper_wt`; `siliquant` main checkout untouched on `feat/sq4-e8y-fused-linear`.
2. Cherry-picked `75a949ebbd94f8f63eb52f8e5551fbc115efcd2e` -> `43e565c74593d7db99409862306292378491205e`, `bd9028c44201167144266359ae652beaf49eccd5` -> `134208169f1354cbcc8b9d6d89f72c6a7aa7d0a6`, `da591ea51b9a704089ab5f5ecc2cf83cf537fa64` -> `5676e7762f9e2b34e12df9ac837b49c8e641900f` (HEAD).
3. `git diff --stat origin/main..HEAD`: exactly 9 `sleep_paper/` files, 1986 insertions(+), PDF binary diff intentional, no PDF rebuild.
4. `sha256sum -c SHA256SUMS`: 8/8 OK. `check.sh` 3-mode: `SILIGOEDEL_V33_CHECK_SH_3MODE_PASS=1`, `12/12` selftests x3, `mutants=12/12`.
5. Hygiene audit: **PASS**, 0 hits across 8 text files + `pdftotext` of `PAPER_DRAFT.pdf` (1422 lines); no `/home/<user>` paths, secrets, internal IDs or vendor/model/CLI names.
6. `verify_apros_gate.py --dupes QUANT_SLEEP_PAPER_PR_BODY.md`: **exit 0** (0 failures, 0 warnings).
7. Exact `riemannzeta.fun` gap: `5872578967643/6012138051253 - 1821503/1864813 = 134105615752500/11211513195771260689` = `1.1961419784358968e-05` = `+0.001196141978435897` pp.
8. T1-T4 verdict (A): T1 ruled out (exact rationals, both kernel-verified); **T2 true bedrock** (`.std 3` -> `.mk1 1 2` basis swap; shared `19/27 + 991/3240 t`, `t^2` shift `21675/5777642752`); T3 ruled out as cause, open headroom; **T4 CERTIFIED (N1)**.
9. T1-T4 verdict (B): T1 ruled out (packaging, not verifier); **T2 true bedrock** (`sleep_paper` §3 `R(a)` = Stage 2B `E1` `(Aa^2+B)/(1+a)^2`, `A=7/4` vs `3/4`, `B=5/4`, `a*=5/7` vs `5/3`, matched `1`); T3 open falsifier (pivot floor, quantizer cross term); **T4 CERTIFIED (N1)**.
10. `breakthrough_autopeel_check.py --mark-peeled sprint_dec24_past_value_closure__surprise`: `{"ok": true}`.
11. `epistemic_health_check.py`: `[epistemic-health] HEALTHY (alerts=0, warns=0)`; `K-07..K-15: PASS`, `K-11b: PASS (receipts=51, valid=51)`, `K-15: PASS (unpeeled=0, peeled=42)`, exit 0.
12. Deliverables: `QUANT_SLEEP_PAPER_PR_BODY.md`, `SOP27_WHY_PEEL_PAST_VALUE_CLOSURE.md`, this receipt.
