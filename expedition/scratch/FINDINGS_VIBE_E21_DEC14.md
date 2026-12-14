# FINDINGS — `VIBE-E21` Blinded RO Audit of `Foundation-0/spectral-inertia#8`

- **PR / Commit:** `Foundation-0/spectral-inertia#8` (`feat/hollow-involution-mixed-discriminant`, head `27eb1c7280f512fdbd6ee58aac6e6d7068908c3b`, add-only `14` files / `5,512` additions / `0` deletions; live CI `3/3` GREEN: CodeQL c-cpp, python, summary).
- **Verdict:** **`PASS`** (**`0` blockers**, `0` majors, `0` minors, `3` harmless `info` notes).
- **Blinded External Audit (`vibe/mistral-large-4-0`, `vibe 3.2.1`):** `VIBE_RC=0`, `71.2s`, `steps=6`, `541,920` in / `318,464` cached / `5,303` out tok, `56` `read_file` calls (`15/15` snapshot files read completely: all `14` PR files + all `5,596` lines of `PR_8.diff`), `0` bash calls, 100% blinded prompt (`0` leaks) -> returned **`PASS`** (`0` blockers).
- **Offline Mechanical Verification (`<200 MiB` RAM, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`):**
  - **Python R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** PASS, byte-identical to `certificate.json` (`SHA-256: c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370`), `0` bare `assert`s.
  - **Mutations:** `36/36` killed (`16/16` live-path inline + `20/20` single-site source + negative control PASS).
  - **Strict ISO C11 (`-std=c11 -Wall -Wextra -Werror -pedantic`):** `-O3` (`--bench 2000`) & ASan/UBSan (`-fno-sanitize-recover=all`, `0` stderr) both byte-identical to Python & `certificate.json`, `0` `__int128`.
  - **Stage-1 CPU probes (`stage1_cpu_probes.py --json`):** 100% parity with `STUDY.md`/`README.md` (`HI_2eval` `+61.93%..+288.71%`; `blk_comp` `FALSIFIED_DYADIC_SYMMETRY`; `FWHT` bimodal `25%`/`2%`; raw $\log D_2-\sum\beta$ `FALSIFIED` `0/100`; coupled $\log D_2-M$ `PARTIAL` `73/100` null `0.6860`; $\Gamma-M$ `VERIFIED` `100/100`, null `4.44e-15`).
  - **Lean static & hygiene checks (`lake build` skipped due to `1.2 GiB` host RAM):** `0` `sorry`/`admit`/`axiom`/`native_decide`/`Classical`/`unsafe`/`extern`/`Mathlib`; `152` pub + `2` priv theorems matched 1-to-1 against `VerifyAxioms.lean` and `check.sh`; `0` host-path/secret/internal-ID/AI-vendor/`WC_PRIV` leaks; `WEIGHTS=0`.
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/si8_audit` & empty parent removed and verified deleted.
- **Full Report:** `verification/reports/VIBE_E21_SPECTRAL_INERTIA_8_DEC14.md`
