# Independent Local Verification & PR-Sealing of Cloud #2 (`Sadhu 2026/2027 Conjecture 9.1` Disproof + Exact Infinite Zarankiewicz Family $z(10, 61+36j; 3, 6+3j) = 301 + 180j$)

## Role & Strict Law-3 / Law-4 Mandate
Do NOT trust the Cloud output prose on faith! Your job is to **independently extract, compile, kernel-check, zero-shared-code verify, hypothesis-audit, and package** the complete deliverable from:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/CLOUD2_OPEN_CONJECTURE_OUT.md`
into a PR-ready directory at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud2_sadhu_conj91_disproof/deliverable/`

Run CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). Never mutate `CLOUD2_OPEN_CONJECTURE_OUT.md`.

## Mandatory Steps (Fail Closed on ANY Mismatch!)
1. **Extract Exact Code:** Read `CLOUD2_OPEN_CONJECTURE_OUT.md` completely and extract:
   - The Lean 4.37.1 source file(s) into `deliverable/lean/` (with minimal `lakefile.toml` / `lean-toolchain` `leanprover/lean4:v4.37.1`).
   - The Python verification script(s) into `deliverable/python/`.
2. **Local `Lean 4.37.1` Fresh Build + `$HOME/.local/bin/leanchecker --fresh`:**
   - Build in a temp SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud2_sadhu/` (`lake build --wfail`).
   - Check EVERY import (`import Init` ONLY — 0 Mathlib, 0 external packages), check `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`!
   - Run `#print axioms` on EVERY named theorem and record exact theorem count & axioms list.
   - Run `$HOME/.local/bin/leanchecker --fresh` — MUST exit `RC=0`!
3. **Dual Zero-Shared-Code Exact Python Verification (R4 Parity):**
   - Run the extracted Python verifier in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), check AST for 0 bare `assert`s and 0 floats/true-divisions (fix any bare `assert` cleanly if needed, documenting the exact fix!).
   - Write a **SECOND completely independent zero-shared-code Python oracle** (`deliverable/python/independent_oracle.py`) verifying from scratch:
     - $j=0$: exact $10 \times 61$ matrix has exact $301$ ones, every 3-subset of $\{0..9\}$ appears in at most $5$ columns (so NO $K_{3,6}$!),
     - $j=1, 2, 3$: exact $10 \times 97$ ($481$ ones, max triple multiplicity $\le 8$), $10 \times 133$ ($661$ ones, max triple multiplicity $\le 11$), $10 \times 169$ ($841$ ones, max triple multiplicity $\le 14$),
     - Independent exact verification of the 302 exclusion / upper bound argument AND exact arithmetic check of Sadhu's Conjecture 9.1 parameters ($m=10, s=3, t=6, \lambda=5, T=150, c=89 \equiv 2 \pmod 3, 1 \le 89 \le 3\cdot 150/5 = 90$, $\operatorname{Rom}(10, 61) - 1 = 302$!).
4. **Adversarial Hypothesis Audit (Anti-Loophole Check!):**
   - Explicitly audit EVERY hypothesis of Sadhu's Theorem A, Theorem B, and Conjecture 9.1 (`arXiv:2608.07607v2`) as quoted in `CLOUD2_OPEN_CONJECTURE_OUT.md`: confirm whether $(m=10, s=3, t=6, c=89)$ satisfies ALL hypotheses (including existence of a $3$-$(10, 4, 5)$ design, $1 \le c \le sT/(s+2)$, $c \equiv (s+1)/2 \pmod s$, etc.)! Flag any subtle caveat honestly!
5. **PR-Ready Packaging (`apros` Gate + `SHA256SUMS`):**
   - Write clean `deliverable/README.md`, `deliverable/FINDINGS.md`, `deliverable/REPORT.md` (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: read it first! Run `verify_apros_gate.py <file> --dupes --strict` -> MUST be `0/0` on all 3 docs! Zero internal IDs, zero `/home/` paths, zero em-dashes, zero model/vendor/CLI names!).
   - Generate `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` is `100% OK`, with 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud2_sadhu/`.
6. **Write Final Verification Receipt:**
   Write a concise verdict receipt to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud2_sadhu_conj91_disproof/LOCAL_VERIFY_CLOUD2_RECEIPT.md`
   including `VERDICT: PASS` or `VERDICT: FAIL`, exact theorem count & `leanchecker --fresh RC=0`, exact dual-oracle receipts, hypothesis audit verdict, `apros 0/0` receipt, and `SHA256SUMS` manifest hash!
