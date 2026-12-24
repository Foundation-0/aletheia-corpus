# Receipt: Upstream Value PRs to `h1neolzr7f` Permissive Repos (2026-12-12)

- **Authorization & Gates:** PI-greenlit `SOP-23` + `SOP-24` (`apros`) upstream PRs (`MIT` / `Apache-2.0` ONLY, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` internal IDs / `0` host paths / `0` secrets on public PRs).
- **Hygiene:** Both PR diffs, PR bodies, this receipt, and `UPSTREAM_PR_QUEUE.md` pass `aletheia audit-check --safety-scan --include-host-hygiene` (`PASS`, `0/0/0`).

## PR #1: `h1neolzr7f/lean-harness-audit` (`MIT`)
- **Live PR:** https://github.com/h1neolzr7f/lean-harness-audit/pull/1 (`OPEN`, `MERGEABLE`)
- **Branch / SHA:** `ahrazzle:fix/preflight-guillemet-raw-interp-lexer` @ `c606e5c704e1730286ffc3a36a1401356212fdd4` (off `main@1175ee6`)
- **Files (`2`, `+187/-23`):** `lean_audit/preflight.py`, `tests/test_audit.py`
- **Fix:** Unescapes simple ASCII guillemet identifiers `«ident»` with safe boundary spacing while keeping non-ident guillemets (`«/-»`, `«not a sorry»`) masked; adds Lean 4 raw string (`r"..."`, `r#"..."#`) parsing, interpolated-string (`s!"..."`, `m!"..."`) `{...}` brace-depth splice scanning, `--strict-tcb` multi-word guillemet coverage, and `'\''` char-literal escape fix (`j = i + 3`).
- **Verification:** `python3 -W error::ResourceWarning -m unittest discover -s tests -v` (`16/16` OK, normal & `-O`); CLI smoke PASS; live Lean `4.36.0` (`lean --stdin`) confirms **19/19** real bypasses compile (`rc=0`) and are now caught + **4/4** benign fixtures compile (`rc=0`) with `findings=[]`.

## PR #2: `h1neolzr7f/veric-systems` (`Apache-2.0`)
- **Live PR:** https://github.com/h1neolzr7f/veric-systems/pull/1 (`OPEN`, `MERGEABLE`)
- **Branch / SHA:** `ahrazzle:fix/block128-fwht-monarch-dyadic` @ `612606536076a6c6ca9182c1061d704df6bc751c` (off `main@8182504`)
- **Files (`3`, `+194/-25`):** `include/vs_crouting.h`, `lean/CRoutingSQ8Genes.lean`, `tests/test_crouting.c`
- **Fix:** Replaces 2-block `S_64` shift + double `1/sqrtf(128)` with zero-`malloc` lock-free Monarch block-stride permutation `Pi(b*128+j) = j*B+b` (16 KiB stack fast path `<=4096D`, in-place cycle transpose `>4096D`) fused with reverse signs and exact IEEE-754 dyadic `0.0078125f` (`2^-7`), plus 6 zero-sorry Pure-`Init` Lean `4.36.0` theorems (`monarchStride_{lt,left_inv,right_inv,hits_every_block}`, `cyclic64_locality_wall_768`, `two_pass_fwht128_dyadic_scale`).
- **Measured Before -> After (`e_0` 1-sparse spike):**
  - `768D (B=6)`: `2/6 -> 6/6` blocks (`66.7% -> 0.0%` unmixed), `|norm2-1|`: `1.024e-07 -> 0.000e+00`, crest `5.196 -> 3.248`.
  - `1536D (B=12)`: `2/12 -> 12/12` (`83.3% -> 0.0%`), `8.830e-08 -> 0.000e+00`, crest `5.511 -> 2.756`.
  - `3072D (B=24)`: `2/24 -> 24/24` (`91.7% -> 0.0%`), `8.254e-08 -> 0.000e+00`, crest `7.794 -> 2.598`.
  - `6144D (B=48)`: `2/48 -> 48/48` (`95.8% -> 0.0%`), `1.085e-07 -> 0.000e+00`, crest `11.023 -> 1.837`.
- **Verification:** `make lean audit` (`0` sorry/custom axioms, standard axioms only); `make test-portable`, `make test-simd`, `make test-asan` (`-Wall -Wextra -Werror`, `3,479,630` checks, `0` failures); 8T TSan (`1,024` queries, `0` races/`0` mismatches); C++17 (`-Wall -Wextra -Werror`); Python `veric_ann.py` (normal & `-O`) PASS.

## Target 3 Gate & Queue Sync
- `veriroute-sq8-dynamic-ann` & `spectr-gbv-erratum-zerosort` carry `CC BY 4.0` paper licenses (not `MIT`/`Apache-2.0`) — skipped cleanly per `SOP-23`; stopped at Targets 1 & 2 with zero filler PRs.
- Updated `h1neolzr7f/*` rows in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`SUBMITTED`).
