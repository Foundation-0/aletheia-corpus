# Wave-16 Closure Receipt (`sleep_paper`)

- **Scope:** Folded Wave-16 (`Moissanite-Labs/hone#22`, `Moissanite-Labs/silikernels#35`, `Moissanite-Labs/siliquant#185`) into `§6.13`–`§6.14`, `§7`–`§8`, and Abstract (`apros` register, Law-4 honest verdicts) on top of Waves 12–15 (`#180`–`#184`, `continuum#61`, `transverse-interp#16`, `silikernels#32`–`#34`):
  - **`24 B` Persistent Budget Controller (`hone#22`, `40` Pure-`Init` Lean `4.36.0` certs):** Three signed `Q32.32` registers (`341.33x` smaller & `24.93x` faster than `W=2048` sorted at `6.791 ns/tok = 147.253 M tok/s`); `6/6` tracking wins, `+2.23 pp` rec / `+1.83 pp` prec on `bursty_phase_shift`, with `617` vs `3,638` lag asymmetry documented.
  - **`sm_120a` Dual-Projection Decode (`silikernels#35`, `20` Pure-`Init` Lean `4.36.0` certs, RTX PRO 4500 `154.89 W` avg / `4.2188 Wh`):** Moves `H_16` out of the inner loop (`0` butterflies, `0/0` spills, `762.85 GB/s`, `95.42%` SOL, `2.8418x` faster / `0.3525x J/tok`); fused LM-head + `TubeGuard` (`2.7755x` / `0.3609x J/tok`) lifts 32L 8B linear hybrid decode to `2.2303x` (`0.4642x J/tok`), closing `#184` `bs=1` caveat (`B>=4` Tensor-Core MMA & attention/KV deferred).
  - **`Qwen4-35B-A3B` 6-Arm MoE Stacking (`siliquant#185`, `1x H200`, `$5.99`, `135.549 W` avg / `1.168543 J/tok`):** `Arm 4` `Joint1b x 4/6` wins `39/39` router layers (`22.2630 dB`, `9.3132` PPL, `88.75%` top-1, `47.50%` flip) & `TubeGuard` lifts 64-tok survival `4.69% -> 40.62%` (`+34.22 pp`, Holm `2.35e-11`, `AUROC 0.9423`); full-MoE `USWS-MLP` is `FALSIFIED` via rank-deficient routed Grams (`71.59%` `<512` tok, `9.1120*` mirage, `18.75%` TG10) and `Shared USWS` matches Haar null (`-0.0141` vs `-0.0154`).
- **Deliverables & SHA-256:**
  - `PAPER_DRAFT.tex`: `92902d0948565b4bd7d0d55e16884cb11a2cc2226d4fddcd55712187bb6fe83e`
  - `PAPER_DRAFT.md`: `bf495d3eff632aaba977c17cff46c8060d8a176e395c5125013901db3b21c599`
  - `REFERENCES.bib`: `5843c76890454a76c62580f2fb5f40af4e7b52a9dc4a493880051e17155a0396`
  - `EVIDENCE_LEDGER.md`: `bf99821d7e28b355b27410ff7fc55a1e07e31b96adaff106b2965a946f9f0e1d`
- **Closure Checks (`rg` & Structural):** `85/85` `\cite` keys (`0` missing/unused), `37` labels, `37` refs (`0` missing), `80/80` balanced envs, `0` backticks / `0` prose `---` / `0` `—` in `.tex`, `.tex` abstract `1,837` chars (`<= 1,850`), `SHA256SUMS` `5/5 OK`, `RG_EXIT=1`.
