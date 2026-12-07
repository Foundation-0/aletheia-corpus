# `Moissanite-Labs/sili-vertical` Public Live Receipt (`feat/eka1-a3-mla -> main`)

- **Date (UTC):** `2026-12-05` (`21:55:00Z` Issue `#1` comment posted)
- **Public Repository:** `https://github.com/Moissanite-Labs/sili-vertical` (`isPrivate: false`, `code-scanning/default-setup: not-configured`)
- **Merged & Pushed `main` SHA:** `f21959a2385b426ea9b0494322a3df548f5eb599` (fast-forward from `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`)
- **Tree SHA (`main^{tree} == feat/eka1-a3-mla^{tree}`):** `8ffc4247f58a74f38794617a2aaca5216b58fb56` (bit-exact)
- **Remote Parity (`origin/main` == `HEAD` == `main`):** `f21959a2385b426ea9b0494322a3df548f5eb599`
- **Issue `#1` Update Comment:** `https://github.com/Moissanite-Labs/sili-vertical/issues/1#issuecomment-7446141819` (`author: ahrazzle`, `createdAt: 2026-12-05T21:55:00Z`, `apros` external-prose gated)
- **Pre-Push Blinded Audit:** `AUDIT_SILI_EKA1_R3_DEC05.md` (`sha256:7b945b7c2ce10ae7b24e961f1b9be9af12905e3f606a2f35f6624409bbd2c327`, `CLEAR_FOR_PUBLIC_PUSH` `0|0|7`)

---

## 1. Live Public URL & GitHub Checks

| Target | Verification Method | Result |
| :--- | :--- | :--- |
| Repo Root (`https://github.com/Moissanite-Labs/sili-vertical`) | Unauthenticated `curl -sSL -o /dev/null -w` | **`HTTP 200`** |
| Commit (`https://github.com/Moissanite-Labs/sili-vertical/commit/f21959a2385b426ea9b0494322a3df548f5eb599`) | Unauthenticated `curl -sSL -o /dev/null -w` | **`HTTP 200`** |
| README (`https://github.com/Moissanite-Labs/sili-vertical/blob/main/README.md`) | Unauthenticated `curl -sSL -o /dev/null -w` | **`HTTP 200`** |
| Issue `#1` (`https://github.com/Moissanite-Labs/sili-vertical/issues/1`) | Unauthenticated `curl -sSL -o /dev/null -w` | **`HTTP 200`** |
| Issue `#1` Comment (`.../issues/comments/7446141819`) | Unauthenticated `curl` API + `gh issue view 1` | **`HTTP 200`** (`author: ahrazzle`, `2026-12-05T21:55:00Z`) |
| `origin/main` SHA (`gh api .../branches/main` + `git ls-remote`) | GitHub REST API + Git remote | **`f21959a2385b426ea9b0494322a3df548f5eb599`** |
| Repo Visibility & Code Scanning | `gh repo view` + `gh api .../code-scanning/default-setup` | `isPrivate: false`, `not-configured` |

---

## 2. Pre-Push & Post-Merge Verification Summary (`$0.00` Local Offline)

- **Lean `4.36.0` Pure-`Init` (isolated `/tmp` `git archive` of `f21959a2`):** `lake build` `RC=0` (`7` jobs, `0` warnings), `lake env lean VerifyAxioms.lean` **`18/18`** literal `does not depend on any axioms`, `lake env leanchecker --fresh CausalEndocrineGate` `RC=0`, and `lake env leanchecker --fresh VerifyAxioms` `RC=0` (`/tmp` export deleted after verification).
- **C11 ASan + UBSan & CUDA `sm_86` SASS:** `make test-cpu` `RC=0` (`PASS: test_sili_vertical ...`); `make sass-audit` compiled `26/26` `sm_86` kernels at `<= 48` registers (`0 B` stack, `0 B` spill stores/loads, `PASS: sass-audit verified LDL=0 / STL=0 on sm_86`), followed by `make clean` restoring `ELF=0`.
- **Adapter & Runtime Python `-I` Suites (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
  - `tests/test_eka1_adapter.py --upstream-meta-dir ... --verify-c11`: `PASS` (`overall_pass: true`, `coverage_exact: "9910/9910"`, `upstream_meta_exact_parity: true`, `c11_native_loader_verified: true`, `25/25` negative controls) in both `.venvs/aletheia-gpu/bin/python3` and `/usr/bin/python3`; clean `ELF=0` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `PASS` (`9910/9910`, `25/25`).
  - `tests/test_sili_vertical.py`: `PASS` in `.venvs/aletheia-gpu/bin/python3` (`sha256: 42f42381817132aee054d531a15c052c321990eac1cfd970cf1d3812580acc00`, `11` families, `121` v5 negative controls, `100.0%` token parity, `cpu_max_abs_err=8.965e-05`, `lora_e2e_max_abs_err=7.582e-05`) and `/usr/bin/python3` (`sha256: c79d026a0f3bc89cd0e6a4933a8c3452d618b919222236c6fa49070bbc9b80d8`).
  - `v5_hf_packer --plan-hf-jobs --namespace M-Labs --portable-home` (`RC=0`) & `--dry-run-all --namespace M-Labs` (`12` jobs, `dry_run: true`, `budget_cap_usd: "2173/50"`, `RC=0`).
- **Final Repository Hygiene (`$HOME/Projects/expedition/repos/sili-vertical`):**
  - `aletheia audit-check ... --scripts tests/test_eka1_adapter.py --lean-audit --allow-project-import CausalEndocrineGate --safety-scan --include-host-hygiene`: **`PASS`** (`26/26` tracked files scanned, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `r4_scripts_passed=1/1`, `lean_findings_count=0`, `safety_findings_count=0`, `path_findings_count=0`).
  - `dirty=0`, `ELF=0`, `DOT_LAKE=0`, `PYCACHE=0`, `WEIGHTS=0`, `0` internal ID/host-path hits.
