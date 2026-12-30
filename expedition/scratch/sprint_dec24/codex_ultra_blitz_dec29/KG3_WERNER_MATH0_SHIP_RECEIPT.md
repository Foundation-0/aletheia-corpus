# Ship Receipt: $K_G(3)$ Two-Qubit Werner Visibility World Record (`Foundation-0/math0#506`)

- **Live PR:** https://github.com/Foundation-0/math0/pull/506
- **Commit SHA:** `902a96c65341ccf30507c5c91e9a1236154f3d15`
- **Branch:** `feat/grothendieck-kg3-werner-threshold`
- **Directory:** `studies/grothendieck-kg3-werner-threshold/`
- **Headline Bound (`N1` World Record):**
  - Exact-rational two-qubit Werner local-model visibility threshold: $v_c \ge 13839711/20000000 = 0.69198555$ (beats prior record `0.691985276...` by `+2.7395e-7`)
  - Exact-rational real Grothendieck constant $K_G(3)$ upper bound: $K_G(3) \le 20000000/13839711 < 1.445116881414649$ (improves prior record by `5.7211e-7`)
  - Zero-shared-code independent verifier `independent_kg3_recheck.py` certifies $v_c > 0.69198566317002088$ ($K_G(3) < 1.4451166451$) on the same 46-curve certificate.
- **Fresh-Clone Verification (`SHA256SUMS` + Both Verifiers + Mutations):**
  - `sha256sum -c SHA256SUMS`: `100% OK`
  - `verify_kg3_werner.py --jobs 4` (`-I -B` fresh clone): `VERIFIED`
  - `independent_kg3_recheck.py`: `3× R4` byte-identical receipts committed (`independent_recheck_stdout.txt`)
  - `audit_kg3_mutations.py`: `148/148` mutations killed, `0` survivors (`audit_stdout.txt`)
- **`apros 0/0` Gate:** `0` failures / `0` warnings on `README.md`, `REPORT.md`, `PRIOR_ART_KG3.md`, and re-fetched live PR #506 body.
- **Zero-Leak Scan:** `0` `/home/` paths, `0` internal IDs, `0` em dashes.
- **Cleanup:** Both staging directories (`math0_kg3_werner_ship`, `math0_kg3_werner_verify`) and `/tmp/kg3*` deleted cleanly.
