# W3-A receipt
CPU/offline; four cached models; AST bare asserts: 0. Original (32 prompts, 160 states) has invalid Poisson p-values and is preserved; current rerun uses a different 24-prompt, 96-state battery.
- qwen05: mid radial attn/MLP 0.053561318/0.022206917; mid cos -0.16957495; radial corr -0.16550732; head/sum skew 0.41201232/0.43692278 vs Gaussian 0.49932157; C 0.3 count 52 across 9 tests, max antipodal 0.58123111, min model p 2.7727685e-283.
- smollm2: mid radial attn/MLP 0.066977298/0.086801356; mid cos -0.14295274; radial corr -0.44884667; head/sum skew 0.42393349/0.46217277 vs Gaussian 0.49959796; C 0.3 count 62 across 9 tests, max antipodal 0.89299655, min model p 0.
- qwen15: mid radial attn/MLP 0.097398388/0.028641716; mid cos -0.23400754; radial corr -0.31755837; head/sum skew 0.40762169/0.4499206 vs Gaussian 0.49965105; C 0.3 count 20 across 9 tests, max antipodal 0.69411842, min model p 5.1751577e-143.
- qwen15i: mid radial attn/MLP 0.10420756/0.033773207; mid cos -0.24411033; radial corr -0.34332197; head/sum skew 0.40764492/0.44995919 vs Gaussian 0.4995853; C 0.3 count 20 across 9 tests, max antipodal 0.69340218, min model p 5.1751577e-143.
Both H_Lie and strict H_Geometry: 0/4; cancellation correlates, but RMSNorm/concentration causation is untested. Antipodal 0.9 mutual pairs: 0/36; Poisson p-values rely on idealized null and may underflow.
- Instruct−Base mean Δ radial attn/MLP 0.0044580485/0.0087536647, head/sum skew 1.8249181e-05/4.1940245e-05; symmetric fraction Δ has opposite sign. Quantization: not measured.
- R4: PASS; mode A/B/C canonical identity 100%; timings and debug stripped. Guard used plugin path because root path is absent.
- SHA-256 probe_w3a_cartan_circuits.py: `40d973449b099d204e85146a32f9a6e98e05a38a7bb723b36072b4b205bb79f5`
- SHA-256 w3a_results_original.json: `fa14a47e0b54c2a6597848599ee896ad7914fd08266eeb28ae470a15aea325d5`
- SHA-256 w3a_results.json: `4fe861113a1f373403b36459650b841d22f47ad6056ee545808d1c5944b96eaf`
- SHA-256 w3a_r4_A.json: `afcf4e26d66b64c5ee54fbcde89c8dca7a6f687aae3db27ef940125a2edf9600`
- SHA-256 w3a_r4_B.json: `f535a6f803c2930d17fbdab32b8074c018044af1585f2370b13197d5ab8e235c`
- SHA-256 w3a_r4_C.json: `4fe861113a1f373403b36459650b841d22f47ad6056ee545808d1c5944b96eaf`
- SHA-256 REPORT_W3A_CARTAN_CIRCUITS.md: `3175d685bac73e555569ca4a0066a9e9c6342bab57ad46915c924cb8828f47d0`
- canonical SHA-256 A: `3904bf26a1f05675678cd819154b6fb137148dafb69c80ed1edb927eb318b887`
- Full methods, p-value limits, all involution tests, nulls and sieve: REPORT_W3A_CARTAN_CIRCUITS.md.
