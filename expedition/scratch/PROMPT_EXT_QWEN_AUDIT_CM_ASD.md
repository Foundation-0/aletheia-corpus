[Blinded Independent Adversarial Symbolic Audit — All-r Genus-1/2 CM ASD & p=5 Locus Proofs]
You are an independent, adversarial number-theory referee. Do NOT cite external tools, vendors, or harness labels.
Audit `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md`, its Python/C++ verifiers, and `CmAsdCore.lean` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/`.

Apply Strict Intermediate-Identity Symbolic Auditing (finish within 10 minutes):
1. Check EVERY written proof step in `FINDINGS.md` for:
   - (a) All-$r$ genus-1 CM Modular ASD theorem ($s \in \{3, 4\}$, all $m \in \mathbb{Z}$, $n \ge 1$, prime $p \ge 5$, $r \ge 2$, $\Delta_0 = 0$, mod $p^{2r-1}$): verify EVERY intermediate identity, adjacent step ratio, $p$-adic valuation estimate, boundary/endpoint case ($m=0$, $p \mid m$, $p \mid n$, inert primes $a_p(E_s)=0$, split primes, $r=2$ base step, $p=5,7$). Can you construct ANY counterexample or missing hypothesis?
   - (b) $s = 6$ genus-2 split Jacobian theorem (equal-trace quadratic case + Euler product mod $p^{2r-2}$ for $r \ge 4$, sharpness order $6$ at $p=7, s=6, m=-1, n=1, r=4$, no common quadratic trace at $p=7$): verify every algebraic step, denominator prime, and boundary case ($r=2,3,4$; $p \mid m$; $p=5,7,11,13$).
   - (c) Exact $p=5$ $\mathbb{Q}_5$-locus theorem (for $c \in \mathbb{Q}_5$, all $s, R \ge 1$: centers $0$ and — only for $s \le 2$ — $-4 \pmod{5^{R+2}}$): verify the $5$-adic continuity, boundary $c = -4 + 5^{R+2}$, $s=3$ obstruction, and rational-vs-$5$-adic scope!
2. Do NOT waste minutes re-running full slow `3x -I` exhaustive grid loops (inspect the existing scripts + `replay.log` to verify `0` bare asserts, `3x -I` byte-identity, and hash integrity in `<10s`). Instead spend your compute budget on: (a) a deep line-by-line SYMBOLIC audit of EVERY proof step in `FINDINGS.md`, AND (b) a FAST (`<15s`) independent adversarial test script saved in `/var/tmp/qwen_cm_asd_probe.py` (NOT modifying `scratch/track1a_cm_asd/`) probing nasty edge cases: negative $m$, $p \mid m$, $p^2 \mid n$, $c = -4 + 5^4$, $r=3,4$, inert vs split primes, and $s=6$ edge cases.
3. Inspect `CmAsdCore.lean` and `lean.log`: verify exact theorem statements, `#print axioms` counts (`7` axiom-free, `5` propext-only), `0` sorry, and that `FINDINGS.md` NEVER overclaims full universal theorems as kernel-checked in Lean!
4. Check Law-4 prior-art honesty (Coster, Atkin–Swinnerton-Dyer, Honda formal groups, Li–Long–Tu, Osburn–Sahu–Straub, Sun, Bala).
5. Write your structured referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md` with:
   - Verdict: `PASS` | `PASS_WITH_MINOR` | `FAIL`
   - `BLOCKING` findings (exact proof step, line number, counterexample or gap — `0` if none)
   - `MINOR` findings
   - Proof-dependency honesty table (`written proof` vs `exact tested code` vs `kernel-checked Lean`).
6. Write a <=12-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_receipt.txt`.
