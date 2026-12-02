# M4 Seal Receipt — `aletheia-steelman-lens` (Track S254 / EXP-Q122, 2026-12-01 21:20Z, CPU-only, ZERO retrain, WEIGHTS=0 / ELF=0)
4-model test macro-F1 real(L2/L5) | overall(L2/L5): B0 0.3010/0.3347 | 0.2985/0.4422 · B1 0.7504/0.7863 | 0.7433/0.8096 · B2 0.7570/0.7949 | 0.7414/0.8177 · M4 0.7658/0.8243 | 0.7569/0.8355 · R5 null 0.3138/0.3448 | 0.3130/0.3516 (n_real 551 / n_all 589)
Params B1 24,582 / B2 196,950 / M4 599,560 · INT8 0.6277 MiB · p50/p99 0.2303/0.315 ms · FP32↔INT8 agreement 1.000, max_abs_err 0.008324 · promoted seed 2026 (val mean F1 0.8253)
KG-1 PASS (L2-real 0.7658 ≥ 0.6838 MET; L5-overall 0.8355 < 0.8726 NOT MET — L2 arm only) · KG-2 PASS (≤4 MiB, ≤15 ms, WEIGHTS=0) · KG-3 PASS
Tests 28/28 ×3 -I (`-I -B` / `-I -O -B` / `-I -B -W error`): corpus 14/14 + lens 14/14 · audit-check --safety-scan PASS · SHA256SUMS 3/3 OK
Law-3: real-only L5_SMUGGLING support=1 (overall 20) · abstain coverage 1.000 @ tau 0.5 (no withholding) · verdict B0 clean-slate vs manifest ref real 0.5838/0.7472, overall 0.5787/0.7926 · advisory-only (Tier-0 Lean kernel = sole accept authority)
Corpus-test fix: checks 06/07/09/14 re-anchored to frozen export + manifest + verdict (shared-ledger drift after freeze); no retrain / re-export; corpus SHA 627fc1ee… unchanged
SHA-256 m4_steelman_lens_int8.pt `f0527762d9b74ddcd4216f1c86c106aacb3b32c52d0f42361581df0a50031850`
SHA-256 test_predictions_aligned.jsonl `5d298e8bff496334f7423d05096164ffa9d51f6c259b235809130bca27061fe5` · data/steelman_corpus.jsonl `627fc1ee8f707d43f14c07dee036d2fc6ddd098380826658e81e2a7b21a3429d`
SHA-256 STAGE_M4_VERDICT.json `4d20b076d9f93803dd914adb513b10977d6be0376439483df1bce923a6d5db21` · test_build_steelman_corpus.py `0a5ba5bfe72ded9acad9652276e504f4759b20f879f9939663a1e2bbb422d61c`
SHA-256 STAGE_M4_REPORT.md `20143ffd7df85b31b2f875c5d9035867385646705e961aafabfa042184ad70c4` · steelman_infer.py `eb05fd023dba6f92e2d4d19ca6243019ba32f7a13c41d7893f5800748e72343c`
Export `$HOME/hf-releases/aletheia-micromodels/m4-steelman-lens/` · report+verdict+tests `track-s254-aletheia-micromodels/m4_steelman_lens/` · full detail + caveats in STAGE_M4_REPORT.md
