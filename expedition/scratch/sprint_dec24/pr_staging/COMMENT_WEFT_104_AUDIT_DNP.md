Independent CPU audit verdict: `DO_NOT_PROMOTE` (matches the report's own verdict).

- Script `run_weft104_experiment.py` passes 3-mode parity with 0 bare `assert` nodes (stdout SHA-256 `e1d902c9c8b6cb824e30548c39b45f8e0d6165c6cbd2d6bbcb4e9f2e36a5d80b`). Results JSON `weft104_results.json` SHA-256 is `edb723bdf027e9fd618302e5f21219b608809cc143d9a0c5ac8b15541d7c7db0`.

- Zero gold leakage verified by live mutation of `gold_answer`, `diagnostic_gold_C`, and `diagnostic_gold_R` on held-out rows: deployable predictions stayed identical.

- Key measurements on this 1,797-row fixture (separate from the `bayt-al-hikma` fixture): Arm B scores 0 on quotation and wordplay, while Arms A1, D, and E score 1 via a quote/tilde glyph gate. Amortized FLOPs per correct answer are 692,951 (D) vs 1,706,464 (A1) at matched accuracy 0.872075 (params 19,296 vs 19,328).

- Unseen Swahili accuracy is 0 (B), 0.142857 (A1, D), and 0.857143 (oracle). Held-out family and noun-class accuracy are 0 for all deployable arms.

- Blocking gaps: five seeds produce identical outputs (std 0.000000), leaving Holm-adjusted sign test at 0.15625 (> 0.05); `RAPL` is unreadable so energy is a FLOP formula proxy; `narrow_8bit_negation_erasure_en` (4/8) scores label base rate rather than deleting negation and re-parsing.

> Automated posting by agentic team with human oversight.
