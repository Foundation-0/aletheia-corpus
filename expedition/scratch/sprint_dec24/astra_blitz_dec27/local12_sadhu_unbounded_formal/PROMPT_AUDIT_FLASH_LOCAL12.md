# Blinded Pre-PR Adversarial Verification Audit — Unbounded Quadratic Zarankiewicz Defect, Witt `S(5,6,12)` Gaps & 215/216 Grid Classification

You are an independent adversarial verifier conducting a blinded pre-PR audit. You must NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local12_sadhu_defect/` and run all checks there.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/zarankiewicz-quadratic-defect-classification/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Defect` (or exact root module from `lean/lakefile.*`), under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 100% OK on source and copy (`35/35 OK`); 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL12`, `sprint_dec24`, `aletheia`) and 0 model/vendor/CLI names.
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in the temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; `import Init` only; `#print axioms` on ALL named theorems reports standard axioms (or `[]`) only; `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Defect` exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run both independent Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout across all 3 modes (and between oracles), stdlib-only imports, 0 bare `assert`, 0 float literals.
4. **Independent Mathematical & Witness Spot-Check:** Write your own from-scratch verifier (zero code reused) checking:
   - Exact `z(10, 25; 3, 2) = 100` witness & exclusion;
   - Exact infinite family `z(10, 64+36j; 3, 6+3j) = 311+180j` at `j = 0, 1, 2`;
   - Exact `grid.tsv` tally (215/216 settled: 202 exact, 13 failures, 1 open);
   - Exact Witt `S(5,6,12)` design (132 hexads, every 5-subset covered once) & stated minimum gap bounds;
   - Mandatory tamper-rejection test (altering 1 witness entry fails verification).
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm EVERY theorem cited as Lean-proved exists in `lean/`, and confirm the scope boundary is stated honestly: written proofs for the sharp $\Delta/m^2 \to 2/105$ (explicitly citing Keevash's decomposition theorem as external input) and stronger Witt minimum gaps `11, 13, 15, 17`, vs Lean-proved original quadratic & Witt bounds, exact families, and `z(10,25;3,2)=100`.
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `REPORT.md` (all must exit 0 with 0 failures and 0 warnings).
7. **Target PR Repo Readiness:** Verify clean permissions, exact file count (`35` listed + `SHA256SUMS` = `36` files total), and no collision in `Foundation-0/math0` under `studies/zarankiewicz-quadratic-defect-classification/`.

Re-verify source `SHA256SUMS` untouched, remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local12_sadhu_defect/` completely after completing all checks, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` or `**VERDICT: FAIL (...)**` to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/AUDIT_FLASH_LOCAL12_VERDICT.md`
