# ASTRA-14 WEFT PR SHIP RECEIPT

- Live PR: https://github.com/Moissanite-Labs/weft-loom/pull/93 (OPEN, base main)
- Branch: feat/signed-eq-graph-observer-braid
- Commit SHA: bd4488bb9c3b63b944ae6fc593cef08086f5c534
- Study folder: studies/signed-eq-graph-observer-braid/ (30 files, ~1.4 MB diff)
- 3x R4 stdout SHA-256 (byte-identical across -I -B, -I -O -B, -I -B -W error):
  1541320578b3a5aeee87ab84b8b773848d18fd6bed1e70f9bceec630e88b3b3b
- Mutation kills: 65/65 rejected (47 semantic + 18 source), kill_rate 1.0
- Released preregistration seal (de-identified re-issue):
  ade0ed42f65731d6b9fbe64b45adac11a68bff7d15a626a406f0e22a34832dd2
- Fresh-clone verification (clone from origin): sha256sum -c SHA256SUMS OK,
  PREREGISTRATION.sha256 OK, 3x R4 OK, 0 /home/ leaks, 0 forbidden IDs
- apros gate (--dupes --strict): README.md 0/0, REPORT.md 0/0,
  staged PR body 0/0, live PR body (re-fetched via gh pr view) 0/0
- Verdicts shipped: E1 FALSIFIED, E2 PARTIAL, E3 PARTIAL; promotion false
- Stage dir $HOME/.cache/pr_stage/astra14_weft_ship/ deleted after verification
