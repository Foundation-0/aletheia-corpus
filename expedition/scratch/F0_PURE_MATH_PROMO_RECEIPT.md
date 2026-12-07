# Receipt: `f0-pure-math-promoter` — Promotion of `844/844 []` Pure-`Init` Lean `4.36.0` Breakthroughs Across `Foundation-0`

- **Date (UTC):** `2026-12-06`
- **Worker:** `f0-pure-math-promoter`
- **Source Package:** `$HOME/Projects/expedition/studies/f0-pure-math-frontier/` (audited in `$HOME/Projects/expedition/verification/reports/AUDIT_F0_PURE_MATH_DEC06.md`)
- **Pre-Promotion `P1-doc` Closure:** Updated `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike1_sum_or_gap/STRIKE1_RECEIPT.md` (`L8-10`, `sha256:30101babd7934657cf05d22b2b391d019bb258bde00cd5cdb8e30424abfcaec2`) so prose scoping matches what `SumOrGap154Tighten.lean` actually certifies (`148 < 154 < 157` arithmetic bounds and explicit construction, separating bibliographic comparison to prior `154` / `157` bounds as external context). Root & per-package `aletheia audit-check --safety-scan --include-host-hygiene` -> `PASS`.
- **Queue Sync:** Updated `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`aletheia audit-check` -> `PASS`).

---

## 1. Promoted PRs & Tracker Updates (`apros` / `SOP-24`, `0` Internal IDs, `0` Leaks)

| Target Repo (`isPrivate=false`) | Branch & HEAD SHA | PR URL | Tracker Comment URL | Lean `4.36.0` & `leanchecker --fresh` | `3x -I` Python Parity (`0 B` err) | `aletheia audit-check` |
|---|---|---|---|---|---|---|
| **`Foundation-0/bayt-al-hikma`** (`$HOME/Projects/bayt-al-hikma`, `Apache-2.0`) | `feat/alkashi-iterative-cert` @ `ca11db07e3deeb458ae9701d0cee86e4a291276d` | https://github.com/Foundation-0/bayt-al-hikma/pull/28 | https://github.com/Foundation-0/bayt-al-hikma/issues/14#issuecomment-7453870862 | `AlKashiIterativeCert`: **`295/295 []`** (`0` warnings, `2/2` `leanchecker --fresh RC=0`) | `test_alkashi_cert.py` (`importlib.util` `-I` fix): `7/7` direct & discover (`3/3` OK); `--check`: `6890b1b8025c655d94d51319e22d42c01b06ba76377320c6a3ce1a2fe543a06d` (`3/3` exact, `base60_*` keys) | **`PASS`** (pkg `--lean-audit` + workflow, `0 .lake/`, `PYCACHE=0`) |
| **`Foundation-0/incentre-lattices`** (`$HOME/Projects/incentre-lattices`, `MIT` / `CC-BY-4.0`) | `feat/incentre-cwc-bridge` @ `e4c6c51c0b4c2097a301e7a72eff3017bf3903f7` | https://github.com/Foundation-0/incentre-lattices/pull/115 | https://github.com/Foundation-0/incentre-lattices/issues/103#issuecomment-7453901550 | `IncentreCWCBridge`: **`243/243 []`** (`0` warnings, `2/2` `leanchecker --fresh RC=0`) | `test_incentre_cwc_bridge.py`: `7/7` direct & discover (`3/3` OK); `--check`: `6a6d53ccacc9582a991b998977fbf3ac7ff9d5c7a78891bbdebba1af87401133` (`3/3` exact) | **`PASS`** (pkg `--lean-audit` + workflow, `0 .lake/`, `PYCACHE=0`) |
| **`Foundation-0/math0`** (`$HOME/Projects/math0`, `Apache-2.0`) | `feat/sum-or-gap-148-q149` @ `bd40c512536afa7247b2d387c27d004f9fe5744e` | https://github.com/Foundation-0/math0/pull/80 | https://github.com/Foundation-0/math0/issues/54#issuecomment-7453912586 | `SumOrGap154Tighten`: **`306/306 []`** (`0` warnings, `2/2` `leanchecker --fresh RC=0`) | `test_sum_or_gap_tighten.py`: `9/9` direct & discover (`3/3` OK); `--check`: `86fa5af3ab20cdfb3617cf54214d2e30240ac069c021bf1134c0d1e44585c4c6` (`3/3` exact) | **`PASS`** (pkg `--lean-audit` + workflow, `0 .lake/`, `PYCACHE=0`) |

- **Combined Lean `4.36.0` Kernel Total:** **`844/844 []`** (`295 + 243 + 306`), `3/3` isolated `lake build` `RC=0` (`0` warnings), `6/6` `leanchecker --fresh RC=0`, `0` `.lake/` directories in any repo, `0` `__pycache__`/`.pyc` artifacts, `0` `/home/` leaks, `0` ELF/weight files.
- **Disjoint Branch Hygiene:** `git merge-tree --write-tree` clean across `origin/main` and all inspected peer PR branches on all 3 repos (`math0#80` cleanly separated from `#79`/`#78`/`#77`/`#76`; `incentre-lattices#115` cleanly passes root `sha256check.py` on `certificates/SHA256SUMS` and `commitment/SHA256SUMS`).

---

## 2. Exact Promoted Artifact SHA-256 Manifest

### A. `Foundation-0/bayt-al-hikma` (`studies/alkashi-iterative-cert/` & workflow)
- `studies/alkashi-iterative-cert/AlKashiIterativeCert.lean`: `af445f28765f76fd429cfc199f1b0b0beebf2c322324e2cb3415dbe1984b259f`
- `studies/alkashi-iterative-cert/VerifyAxioms.lean`: `b7c4e06816ba5bec81a5afcbe8a14577db5787d7ca3fe685724d40a684fc5890`
- `studies/alkashi-iterative-cert/axioms.log`: `d2beb9697a8764ffb7e7c835ada4fcbd064470df22126a7647734f5ec0ea8b66`
- `studies/alkashi-iterative-cert/verify_alkashi_cert.py`: `6f1a849548e01f9e7bdae98b23811881341c2c6de5515891bdbe5e0d14c2258a`
- `studies/alkashi-iterative-cert/test_alkashi_cert.py`: `a20937b4d184bc20c23da2b616350d0cde35f81c323a626c6dbe82ad57fef229`
- `studies/alkashi-iterative-cert/README.md`: `5d1bd451294435eb2655211ec983bee49fd7e0422fd949c43eb0ecab95b76a51`
- `studies/alkashi-iterative-cert/{lakefile.toml,lake-manifest.json,lean-toolchain}`: `1e2dc2e914df` / `bba5bf67ce7c` / `582a63f8f9c5`
- `.github/workflows/verify-alkashi-iterative-cert.yml`: `6fc99f0d748d4d65114acc89db535ec7f36dfedd7124905b3ec4088af930a5f2`

### B. `Foundation-0/incentre-lattices` (`studies/incentre-cwc-bridge/` & workflow)
- `studies/incentre-cwc-bridge/IncentreCWCBridge.lean`: `01202b0fad6a6f0e8e8a1a38263453788375735b787b86c2294ce54b0eb1b40b`
- `studies/incentre-cwc-bridge/VerifyAxioms.lean`: `8a8fc33209b888fd1567bd7555a020963658fdc0db278b0687960c75ac1d04d7`
- `studies/incentre-cwc-bridge/axioms.log`: `cb2b2720ff4456791ced026c7b41e80d166af7e3e9e61c65efb620d10afcd76b`
- `studies/incentre-cwc-bridge/verify_incentre_cwc_bridge.py`: `78d1476890807bdfc29a9b5e0c6437d0fd0b0261ae03440a5aacb22bdb86c0ca`
- `studies/incentre-cwc-bridge/test_incentre_cwc_bridge.py`: `bae673a198a781f064efbca7d88315b5ff157dafa2d9652e3c131d420ee48c24`
- `studies/incentre-cwc-bridge/README.md`: `6e28aec2ee53538c4e014804b0fbe54997de825e57929114516cc17a2d461a78`
- `studies/incentre-cwc-bridge/{lakefile.toml,lake-manifest.json,lean-toolchain}`: `e2f031f3118e` / `bba5bf67ce7c` / `582a63f8f9c5`
- `.github/workflows/verify-incentre-cwc-bridge.yml`: `f56f918e341e14f208ed580ce4d7beedc04e4c3cfc7d54d846c85fa1cd62e981`

### C. `Foundation-0/math0` (`packages/sum-or-gap-148-q149-lean/` & workflow)
- `packages/sum-or-gap-148-q149-lean/SumOrGap154Tighten.lean`: `f3c70aabf16c679c8789a535967a808d3d8740ef9c0c38134e273d1c7f9d9661`
- `packages/sum-or-gap-148-q149-lean/VerifyAxioms.lean`: `a570e52517de255d0a818beb5bcd780ee00f64ed2fea2132729c856815c5fb2b`
- `packages/sum-or-gap-148-q149-lean/axioms.log`: `79d842aab19045fc00111efdbbd44c77911295ab3a78ba07a320301d2703851d`
- `packages/sum-or-gap-148-q149-lean/verify_sum_or_gap_tighten.py`: `275d5125e4a453ed781f2159081a587a2052112ffaf2a045d9f9c5456a2c34f6`
- `packages/sum-or-gap-148-q149-lean/test_sum_or_gap_tighten.py`: `4b46e757500d5377189c4e94dff9e0be5ceb44c15c90138241ec00dff783aa68`
- `packages/sum-or-gap-148-q149-lean/README.md`: `75da66b04c954fa02dcf6d0f8f57e61ab8e7ffd7291e8a34dff4c5bd0ecb2d7f`
- `packages/sum-or-gap-148-q149-lean/LICENSE`: `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`
- `packages/sum-or-gap-148-q149-lean/{lakefile.toml,lake-manifest.json,lean-toolchain}`: `28861ba753fc` / `bba5bf67ce7c` / `582a63f8f9c5`
- `.github/workflows/sum-or-gap-148-q149-ci.yml`: `d4b73272ebb37c82df52208ff47930ab6281817c42541bb85077fdc74de3ed96`
