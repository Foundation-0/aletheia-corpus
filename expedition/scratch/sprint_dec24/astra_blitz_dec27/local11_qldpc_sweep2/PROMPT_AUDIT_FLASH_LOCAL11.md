# Blinded Pre-PR Adversarial Verification Audit — 35 Exact-Certified CSS qLDPC Pareto Improvements (`[[230,62,11]]` w=8 `kd^2/n=3751/115` + 34 more)

You are an independent adversarial verifier conducting a blinded pre-PR audit. You must NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local11_qldpc35/` and run all checks there.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/qldpc-35-exact-css-improvements/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` (check exact root module in `lean/lakefile.*`), under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 100% OK on source and copy (`108/108 OK`); 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL11`, `sprint_dec24`, `aletheia`) and 0 model/vendor/CLI names.
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in the temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; `import Init` only; `#print axioms` on all theorems reports standard axioms (or `[]`) only; `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run both independent Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout across all 3 modes (and between oracles), stdlib-only imports, 0 bare `assert`, 0 float literals.
4. **Independent Exact CSS Matrix, Witness & Distance Spot-Check:** Write your own from-scratch verifier (zero code reused) checking ALL 35 codes for:
   - Exact dimensions `(n, r_X, r_Z)`, exact max row weight `<= w`, exact commutation $H_X H_Z^T = 0 \pmod 2$, exact $\mathbb{F}_2$ ranks giving exact $k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$, and exact nontriviality + exact weight $d$ for all 70 logical witnesses!
   - Compile & independently run the C++ exact distance verifier (or your own independent syndrome-driven DFS) on the headline codes including `[[230,62,11]]`, `[[246,82,8]]`, `[[142,18,13]]`, `[[90,30,7]]`, `[[186,12,13]]`, `[[164,10,13]]` AND reconcile every entry of `results/audit.txt` against `FINDINGS.md`!
   - Mandatory tamper-rejection test (flipping 1 bit in `H_X` or a witness breaks commutation/syndrome cleanly).
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm every theorem name cited in README/FINDINGS/REPORT exists in Lean, every `kd^2/n` exact fraction (`3751/115`, `64/3`, `1521/71`, `49/3`, `338/31`, `845/82`, etc.) matches exact `Fraction` arithmetic, board dominance (including direct sums and prior entries) holds honestly, and scope boundaries (Lean algebra/rank/witness vs C++/Python exact distance minimality) are stated cleanly.
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `REPORT.md` (all must exit 0 with 0 failures and 0 warnings).
7. **Target PR Repo Readiness:** Verify clean permissions, exact file count (`108` listed + `SHA256SUMS` = `109` files total), and no collision in `Foundation-0/math0` under `studies/qldpc-35-exact-css-improvements/`.

Re-verify source `SHA256SUMS` untouched, remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local11_qldpc35/` completely after completing all checks, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` or `**VERDICT: FAIL (...)**` to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2/AUDIT_FLASH_LOCAL11_VERDICT.md`
