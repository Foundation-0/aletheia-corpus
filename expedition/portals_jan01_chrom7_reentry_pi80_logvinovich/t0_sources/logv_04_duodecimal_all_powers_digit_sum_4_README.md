# 04 — Complete Unconditional Refutation of Duodecimal (Base-12) Digit Sum 4 for All Perfect Powers ($k \ge 3$ to Infinity)

**Author:** Victor Logvinovich ([ORCID: 0009-0007-2040-6955](https://orcid.org/0009-0007-2040-6955), `lomakez@icloud.com`)  
**Preprint DOI:** [10.13140/RG.2.2.21915.30249](https://doi.org/10.13140/RG.2.2.21915.30249)  
**Companion to:** Problem 03 ([DOI: 10.13140/RG.2.2.14313.12641](https://doi.org/10.13140/RG.2.2.14313.12641), base-10 complete closure)  
**Verifier:** `duodecimal_all_powers_digit_sum4_verifier.py` (`v1.0.1-B12-ALL-POWERS-ZERO-RNG-DEC60`) + clean-room `independent_auditor_p04_B12.c`  
**Clean-Room C11 Audit:** **PASSED 100%** — ALL `934 / 934` primes in `[7, 7351]`, `0` gaps, `0` survivors (`16,358.69s` = 4h 32m 39s on 4 CPU threads; log archived in `clean_room_audit_log_B12_934.txt`)  
**Certificate SHA-256:** `a87405852c0fb0e3aad983f1facfaa9860152eb1fcf9f4042205b706e602df4a`  
**934-Prime Witness CSV SHA-256:** `e3d4139b8655ded6a2669581e9ddc3e642117bbd8bce26cdd7653a390208cf38`  
**Clean-Room Audit Log SHA-256:** `c507f315c275b767ce744df3201e05220ab74a5c1e9f9e8d73a0bc8d474175dd`

---

## Main Theorem Proven (Level-A, 100% Unconditional for All $k \ge 3$)

For **every integer $k \ge 3$**:

1. The exponential Diophantine equation $n^k = 12^a + 12^b + 12^c + 12^d$ has **no solutions** with $n \in \mathbb{Z}$ and $(a, b, c, d) \in \mathbb{Z}_{\ge 0}^4$.
2. Every integer $n \ge 0$ (and every $n \in \mathbb{Z}$ when $k$ is even) satisfies $s_{12}(n^k) \neq 4$.

The bound $k \ge 3$ is sharp, since $2^2 = 4_{12}$, $13^2 = 121_{12}$, $42^2 = 1030_{12}$, $145^2 = 10201_{12}$, and Hardy–Ramanujan $1729^2 = 1002001_{12}$ all have base-12 digit sum 4.

---

## Four-Pillar Proof Architecture

- **Pillar I (Universal $(v_2, v_3)$ Reduction & Mod-11 Dichotomy):** Writing $|n|^k = 12^d S$, the invariant $k \mid (v_2(S) - 2 v_3(S))$ simultaneously kills **all three** $c = 0$ degenerate branches ($S = 4$, $12^a + 12^b + 2$, and $12^a + 3$, with invariants $2, 1, -2$) for every $k \ge 3$, leaving only $a \ge b \ge c \ge 1$ with $\gcd(y, 12) = 1$. Modulo 11 ($12 \equiv 1 \pmod{11}$) eliminates all $5 \mid k$, and $12^c \mid (y - 1)$ refutes Branch 4 ($3 \cdot 12^a + 1$) for all primes $q \ge 7$.
- **Pillar II (Small Non-Trivial Base Exponents $k \in \lbrace 3, 4 \rbrace$):** Two strictly irredundant 5-prime coverings audited directly in pure Python (6,344 ordered cells -> 0 survivors):
  - $k = 3$ on $(\mathbb{Z}/18\mathbb{Z})^3$ (5,832 cells): $\lbrace 19, 37, 157, 1801, 80749 \rbrace$.
  - $k = 4$ on $(\mathbb{Z}/8\mathbb{Z})^3$ (512 cells, all primes $< 250$): $\lbrace 5, 13, 29, 89, 233 \rbrace$ (symmetric drop-one count = 12 for every prime).
- **Pillar III (60-Digit Independence-Free Analytical Ceiling $K_0(12) = 7367$ for All Primes $q \ge 7369$):** Because $4 \mid 12$, Bugeaud (2002, *Compositio Math.* 132, Thm. 2) applies with $g = 1$ even at $c = 1$ and unconditional $C = 66.8$ (**zero multiplicative-independence case analysis needed**). Paired with verbatim Laurent (2008, *Acta Arith.* 133, Cor. 2, Table 1) and verified to 60-digit stdlib `decimal` precision, at $q = 7369$ we obtain $\text{SUM} = 0.999614744616 < 1$ (and $0.995274959944 < 1$ for $c \ge 2$), strictly decreasing for all $q \ge 7369$.
- **Pillar IV (Complete Finite 3D Torus Registry for All 934 Primes $7 \le q \le 7351$):** Archived in `witnesses_B12_7_7351.csv` (934 / 934 primes, 0 gaps, 0 duplicates, **4,749 distinct Lucas-certified primes**, maximum prime $p = 5248816753$, including three single-prime knockouts: $q = 47$ via $659$, $q = 353$ via $4943$, and $q = 3061$ via $477517$). Independently audited 100% (`934 / 934`, `0` gaps, `0` survivors, `16,358.69s`) by `independent_auditor_p04_B12.c`.

---

## Files in This Folder

- `duodecimal_all_powers_digit_sum4_proof.pdf` — Complete English manuscript (8 pages, `pdflatex`, 0 warnings, 0 overfull hboxes).
- `duodecimal_all_powers_digit_sum4_proof.tex` — Publication-ready LaTeX source.
- `duodecimal_all_powers_digit_sum4_verifier.py` — Standalone pure-Python 60-digit verifier (`v1.0.1`, 16/16 self-tests incl. all 4,749 Lucas certificates, strict irredundancy for $k \in \lbrace 3, 4 \rbrace$, 60-digit analytical bounds + switch points up to $10^{12}$, direct verification of all 3 single-prime knockouts + 8 spot-audits, and 4/4 forged-certificate rejections).
- `proof_certificate_duodecimal_all_powers_s4.json` — Deterministic machine-verifiable JSON certificate with SHA-256 hash.
- `witnesses_B12_7_7351.csv` — Complete 934-row finite torus witness registry covering every prime $7 \le q \le 7351$.
- `clean_room_audit_log_B12_934.txt` — Verbatim 100% clean-room C11 audit log (`934 / 934` primes, `0` gaps, `0` survivors, `16,358.69s` on 4 threads).
- `torus_prover_B12_v1.c` — Primary 4-thread L2-bitset C11 prover (closes 933 / 934 primes in 13,749.1s).
- `torus_B12_finish_6791.c` — Dedicated 4-thread inline 3-prime C11 finisher (closes the final prime $q = 6791$ in 1,257.5s with 4 primes).
- `independent_auditor_p04_B12.c` — **Zero-shared-code** 4-thread clean-room C11 auditor performing exact trial primality, Lucas certification, step-by-step $\mathrm{ord}_p(12)$, and Lagrange-complete Euler verification across all 934 / 934 primes.

---

## Quick Verification Commands

```bash
# 1. Pure Python 3 (60-digit stdlib Decimal) verification of Pillars I-IV + all 4,749 Lucas certs (~11s)
python3 duodecimal_all_powers_digit_sum4_verifier.py --prove
python3 duodecimal_all_powers_digit_sum4_verifier.py --self-test
python3 duodecimal_all_powers_digit_sum4_verifier.py --verify-cert proof_certificate_duodecimal_all_powers_s4.json

# 2. Full zero-shared-code 934/934 0-survivor clean-room C11 audit (4 threads)
clang -O3 -std=c11 -pthread independent_auditor_p04_B12.c -o independent_auditor_p04_B12
./independent_auditor_p04_B12 witnesses_B12_7_7351.csv 7 7351 4
```
