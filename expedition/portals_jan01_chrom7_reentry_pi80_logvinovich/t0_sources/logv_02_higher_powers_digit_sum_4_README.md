# 02 — Unconditional Refutation of Base-10 Digit Sum 4 for Higher Powers ($3 \le k \le 18$) and Galois Classification Over $\mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$

**Author:** Victor Logvinovich ([ORCID: 0009-0007-2040-6955](https://orcid.org/0009-0007-2040-6955), `lomakez@icloud.com`)  
**Preprint:** [ResearchGate Publication](https://www.researchgate.net/publication/420012982_Unconditional_Refutation_of_Base-10_Digit_Sum_4_for_Higher_Powers_Irredundant_3D_Torus_Coverings_for_All_3_k_18_and_Complete_Galois_Classification_Over_Q2_3_5)  
**Builds on Problem 01:** [DOI: 10.13140/RG.2.2.15610.73922](https://doi.org/10.13140/RG.2.2.15610.73922)  
**Engine:** `higher_powers_digit_sum4_prover.py` (`v1.0.0-STANDALONE-ZERO-RNG`) + clean-room `independent_auditor.py`  
**Certificate SHA-256:** `7243aabe807849941b9b41ff4e8ef41a32957085542f1d994b17894fe9f54ee1`

---

## Main Theorems Proven (Level-A, 100% Unconditional)

- **Theorem 1 (Exact Modulo-9 Dichotomy):** For every integer $k \ge 1$, $4 \in \lbrace r^k \bmod 9 : r \in \mathbb{Z} \rbrace$ if and only if $3 \nmid k$. Thus $3 \mid k$ (density $1/3$) is trivial modulo 9, whereas all $k$ with $3 \nmid k$ (density $2/3$, including $k = 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, \dots$) pass modulo 9.
- **Theorem 2 (Six Irredundant 3D Torus Coverings):** For every $k \in \lbrace 4, 5, 7, 11, 13, 17 \rbrace$, the exponential Diophantine equations $n^k = 10^a + 10^b + 10^c + 1$ and $n^k = 10^a + 10^b + 10^c + 10^d$ have **no solutions** with $n \in \mathbb{Z}$ and non-negative integer exponents:
  - **$k = 4$, $M = 24$ (13,824 ordered cells):** $P_4 = \lbrace 13, 73, 101, 137, 99990001 \rbrace$
  - **$k = 5$, $M = 5$ (125 ordered cells / 35 unordered — hand-checkable!):** $P_5 = \lbrace 41, 271 \rbrace$
  - **$k = 7$, $M = 42$ (74,088 ordered cells):** $P_7 = \lbrace 43, 127, 239, 1933, 4649 \rbrace$
  - **$k = 11$, $M = 22$ (10,648 ordered cells):** $P_{11} = \lbrace 23, 21649, 513239 \rbrace$
  - **$k = 13$, $M = 26$ (17,576 ordered cells):** $P_{13} = \lbrace 53, 79, 859 \rbrace$
  - **$k = 17$, $M = 34$ (39,304 ordered cells):** $P_{17} = \lbrace 4013, 2071723, 5363222357 \rbrace$
- **Corollary 1:** For every integer $k$ divisible by any element of $\lbrace 3, 4, 5, 7, 11, 13, 17 \rbrace$ — including **all $3 \le k \le 18$** (sharp at $k = 2$: $2^2 = 4$, $101^2 = 10201$):
  1. $n^k \neq 10^a + 10^b + 10^c + 10^d$ for all $n \in \mathbb{Z}$ and $(a, b, c, d) \in \mathbb{Z}_{\ge 0}^4$;
  2. $s_{10}(n^k) \neq 4$ for all $n \ge 0$ (and all $n \in \mathbb{Z}$ when $k$ is even).
  This closes **404,200 / 680,680 (59.3818%)** of all mod-9-surviving exponents (**72.9212%** overall). First open exponent: $k = 19$.
- **Theorem 3 (Galois Classification Over $K = \mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$):** The **only** elements $\alpha \in K$ with $\alpha^4 = 10^a + 10^b + 10^c + 10^e$ are $\alpha = \pm 10^r \sqrt{2}$ ($\alpha^4 = 4 \cdot 10^{4r}$) and $\alpha = \pm 2 \cdot 10^r \sqrt{5}$ ($\alpha^4 = 4 \cdot 10^{4r+2}$) for $r \ge 0$.

---

## Files in This Folder

- `higher_powers_digit_sum4_proof.pdf` — Complete English manuscript (7 pages, 0 LaTeX warnings, 0 overfull hboxes, citing Problem 01 via DOI `10.13140/RG.2.2.15610.73922`).
- `higher_powers_digit_sum4_proof.tex` — Publication-ready LaTeX source (`pdflatex`).
- `higher_powers_digit_sum4_prover.py` — Primary standalone Python 3 prover (`v1.0.0`, 16/16 self-tests incl. full-field `--verify-cert` and 4/4 forged-certificate rejection).
- `independent_auditor.py` — Minimal clean-room Python 3 auditor sharing **zero code** with the prover; checks direct $\lbrace x^k \bmod p \rbrace$ images for all 17 primes $p \le 25000$, all 21 Lucas certificates, all 155,565 ordered cells, all 21 irredundancy drops, and exact field-by-field JSON match.
- `proof_certificate_higher_powers_s4.json` — Deterministic machine-verifiable JSON certificate with SHA-256 hash.

---

## Quick Verification (Pure Python 3, Zero External Packages)

```bash
# 1. Run primary prover across all 6 coverings + Theorems 1 & 3 (~2.7s)
python3 higher_powers_digit_sum4_prover.py --prove

# 2. Run all 16/16 self-tests (incl. brute-force n<=5000, k=3..18, and 4/4 forged-cert rejection)
python3 higher_powers_digit_sum4_prover.py --self-test

# 3. Complete field-by-field verification of the saved JSON proof certificate (~2.7s)
python3 higher_powers_digit_sum4_prover.py --verify-cert proof_certificate_higher_powers_s4.json

# 4. Run the clean-room independent auditor (ZERO shared code with the prover, ~3.2s)
python3 independent_auditor.py proof_certificate_higher_powers_s4.json
```
