# Solved Number Theory Problems

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](./LICENSE)
[![Python 3 Stdlib](https://img.shields.io/badge/Python-3.8%2B%20(Zero%20Deps)-3776AB.svg)](https://www.python.org/)
[![C11 Pthreads](https://img.shields.io/badge/C11-Zero%20External%20Libs-00599C.svg)](#independent-verification)
[![Verification: Zero-RNG](https://img.shields.io/badge/Verification-Deterministic%20%7C%20Zero--RNG-006666.svg)](#verification-standards--epistemic-policy)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--2040--6955-A6CE39.svg)](https://orcid.org/0009-0007-2040-6955)

**Author:** Victor Logvinovich ([ORCID: 0009-0007-2040-6955](https://orcid.org/0009-0007-2040-6955) · `lomakez@icloud.com`)  
**Repository:** Open-science archive of **Level-A unconditional, finite, machine-verified proofs** in elementary, analytic, and algebraic number theory.

Every problem in this repository is resolved by reducing an infinite Diophantine or arithmetic question to an exact finite obstruction on a modular torus $(\mathbb{Z}/M\mathbb{Z})^d$ (combined, when needed, with explicit linear forms in two logarithms), paired with deterministic primality certificates (exact trial division + Lucas primitive-root witnesses), a publication-ready LaTeX/PDF manuscript, a tamper-tested SHA-256 JSON certificate, and **separate zero-dependency codebases sharing zero code** (a primary prover and a clean-room auditor).

---

## Registry of Verified Problems

| # | Problem & Main Result | Torus / Analytic / Algebraic Method | Preprint & Audit | Artifacts & SHA-256 |
|:-:|:---|:---|:---|:---|
| **01** | **No fourth power has decimal digit sum 4**<br>$n^4 \neq 10^a + 10^b + 10^c + 10^d$ ($n \in \mathbb{Z}$) and $s_{10}(n^4) \neq 4$ | Unique minimal 5-prime cover on $(\mathbb{Z}/24\mathbb{Z})^3$ (13,824 ordered cells) + secondary 9-prime cover on $(\mathbb{Z}/72\mathbb{Z})^3$ (all $p < 10^5$) | **Level-A (v1.0.2)**<br>[DOI: 10.13140/RG.2.2.15610.73922](https://doi.org/10.13140/RG.2.2.15610.73922) | [`01_fourth_power_digit_sum_4/`](./01_fourth_power_digit_sum_4/)<br>`bcbbe7cbc6b6f8ae...` |
| **02** | **Higher powers with decimal digit sum 4 ($3 \le k \le 18$)**<br>$s_{10}(n^k) \neq 4$ for all $3 \le k \le 18$ (59.38% of mod-9-surviving $k$, 72.92% overall) + full classification of $\alpha^4$ over $\mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$ | Exact mod-9 dichotomy ($3 \nmid k$) + 6 irredundant 3D torus covers for $k \in \lbrace 4, 5, 7, 11, 13, 17 \rbrace$ (21 Lucas-certified primes, 155,565 ordered cells) + Galois descent | **Level-A (v1.0.0)**<br>[DOI: 10.13140/RG.2.2.25047.92322](https://doi.org/10.13140/RG.2.2.25047.92322) | [`02_higher_powers_digit_sum_4/`](./02_higher_powers_digit_sum_4/)<br>`7243aabe80784994...` |
| **03** | **Base-10 complete closure for ALL $k \ge 3$ to infinity**<br>$n^k \neq 10^a + 10^b + 10^c + 10^d$ ($n \in \mathbb{Z}$) and $s_{10}(n^k) \neq 4$ ($n \ge 0$) for **every integer $k \ge 3$** (sharp at $k = 2$) | Verbatim Laurent (2008) + Bugeaud (2002) ceiling $K_0(10) = 7725$ (all 7 branches closed for $q \ge 7727$) + complete 3D torus registry for all 973 primes $19 \le q \le 7723$ (4,945 distinct Lucas-certified primes) | **Level-A (v1.0.2)**<br>[DOI: 10.13140/RG.2.2.14313.12641](https://doi.org/10.13140/RG.2.2.14313.12641)<br>Clean-room audited 973/973 (`17,458.92s`, 0 gaps, 0 survivors) | [`03_all_powers_digit_sum_4/`](./03_all_powers_digit_sum_4/)<br>Cert: `d515013cccc7f29f...`<br>CSV: `6e142b8fd29ca46f...` |
| **04** | **Base-12 (duodecimal) complete closure for ALL $k \ge 3$ to infinity**<br>$n^k \neq 12^a + 12^b + 12^c + 12^d$ ($n \in \mathbb{Z}$) and $s_{12}(n^k) \neq 4$ ($n \ge 0$) for **every integer $k \ge 3$** (sharp at $k = 2$: $1729^2 = 1002001_{12}$) | Exact $(v_2, v_3)$ elimination of all $c = 0$ branches + mod 11 ($5 \mid k$) + irredundant 5-prime covers for $k \in \lbrace 3, 4 \rbrace$ + 60-digit independence-free ceiling $K_0(12) = 7367$ ($g = 1, C = 66.8$) + complete 934-prime registry $7 \le q \le 7351$ (4,749 distinct Lucas primes) | **Level-A (v1.0.1 FINAL)**<br>[DOI: 10.13140/RG.2.2.21915.30249](https://doi.org/10.13140/RG.2.2.21915.30249)<br>Clean-room audited 934/934 (`16,358.69s`, 0 gaps, 0 survivors) | [`04_duodecimal_all_powers_digit_sum_4/`](./04_duodecimal_all_powers_digit_sum_4/)<br>Cert: `a87405852c0fb0e3...`<br>CSV: `e3d4139b8655ded6...` |

---

## Independent Verification

No external `pip` packages or third-party C libraries are required. Clone the repository and run both the primary verifiers and the zero-shared-code clean-room auditors:

```bash
git clone [https://github.com/Dr-Logvinovich/solved-number-theory-problems.git](https://github.com/Dr-Logvinovich/solved-number-theory-problems.git)
cd solved-number-theory-problems

# Problem 01: s_10(n^4) != 4  (15/15 self-tests + 7/7 clean-room audit, ~1s)
python3 01_fourth_power_digit_sum_4/fourth_power_digit_sum4_prover.py --self-test
python3 01_fourth_power_digit_sum_4/fourth_power_digit_sum4_prover.py --verify-cert 01_fourth_power_digit_sum_4/proof_certificate_M24_P5.json
python3 01_fourth_power_digit_sum_4/independent_auditor.py 01_fourth_power_digit_sum_4/proof_certificate_M24_P5.json

# Problem 02: s_10(n^k) != 4 (3 <= k <= 18) & Q(sqrt(2), sqrt(3), sqrt(5))  (16/16 self-tests + 6/6 clean-room audit, ~5s)
python3 02_higher_powers_digit_sum_4/higher_powers_digit_sum4_prover.py --self-test
python3 02_higher_powers_digit_sum_4/higher_powers_digit_sum4_prover.py --verify-cert 02_higher_powers_digit_sum_4/proof_certificate_higher_powers_s4.json
python3 02_higher_powers_digit_sum_4/independent_auditor.py 02_higher_powers_digit_sum_4/proof_certificate_higher_powers_s4.json

# Problem 03: BASE-10 COMPLETE CLOSURE s_10(n^k) != 4 FOR ALL k >= 3 TO INFINITY
cd 03_all_powers_digit_sum_4
python3 all_powers_digit_sum4_verifier.py --self-test
python3 all_powers_digit_sum4_verifier.py --verify-cert proof_certificate_all_powers_s4.json
clang -O3 -std=c11 -pthread independent_auditor_p03_v3.c -o independent_auditor_p03_v3
./independent_auditor_p03_v3 witnesses_19_7723_FINAL_973.csv 19 7723 4

# Problem 04: BASE-12 (DUODECIMAL) COMPLETE CLOSURE s_12(n^k) != 4 FOR ALL k >= 3 TO INFINITY
cd ../04_duodecimal_all_powers_digit_sum_4
python3 duodecimal_all_powers_digit_sum4_verifier.py --self-test
python3 duodecimal_all_powers_digit_sum4_verifier.py --verify-cert proof_certificate_duodecimal_all_powers_s4.json
clang -O3 -std=c11 -pthread independent_auditor_p04_B12.c -o independent_auditor_p04_B12
./independent_auditor_p04_B12 witnesses_B12_7_7351.csv 7 7351 4
```

---

## Repository Layout

```text
solved-number-theory-problems/
├── LICENSE
├── README.md
├── 01_fourth_power_digit_sum_4/
│   ├── README.md
│   ├── fourth_power_digit_sum4_proof.pdf          # 7-page manuscript (pdflatex, 0 warnings)
│   ├── fourth_power_digit_sum4_proof.tex          # LaTeX source
│   ├── fourth_power_digit_sum4_prover.py          # Primary prover v1.0.2 (15/15 self-tests)
│   ├── independent_auditor.py                     # Clean-room auditor (zero shared code)
│   └── proof_certificate_M24_P5.json              # Deterministic SHA-256 certificate
├── 02_higher_powers_digit_sum_4/
│   ├── README.md
│   ├── higher_powers_digit_sum4_proof.pdf         # 7-page manuscript (pdflatex, 0 warnings)
│   ├── higher_powers_digit_sum4_proof.tex         # LaTeX source
│   ├── higher_powers_digit_sum4_prover.py         # Primary prover v1.0.0 (16/16 self-tests)
│   ├── independent_auditor.py                     # Clean-room auditor (zero shared code)
│   └── proof_certificate_higher_powers_s4.json    # Deterministic SHA-256 certificate
├── 03_all_powers_digit_sum_4/
│   ├── README.md
│   ├── all_powers_digit_sum4_proof.pdf            # 8-page manuscript (pdflatex, 0 warnings)
│   ├── all_powers_digit_sum4_proof.tex            # LaTeX source
│   ├── all_powers_digit_sum4_verifier.py          # Pure-Python verifier v1.0.0 (15/15 self-tests)
│   ├── proof_certificate_all_powers_s4.json       # Deterministic SHA-256 certificate
│   ├── witnesses_19_7723_FINAL_973.csv            # Complete 973-prime registry (4,945 distinct primes)
│   ├── clean_room_audit_log_973.txt               # Verbatim 100% clean-room audit log (17,458.92s)
│   ├── torus_inf_sieve_v1_1.c                     # Stage-1 progressive 3D torus C11 prover
│   ├── torus_finisher_v2.c                        # Stage-2 4-thread inline 2-prime C11 prover
│   ├── torus_ultra_finisher_v3.c                  # Stage-3 L2-bitset parallel C11 prover (final 10)
│   ├── merge_witnesses.py                         # Deterministic CSV merger & coverage checker
│   └── independent_auditor_p03_v3.c               # Clean-room C11 auditor (zero shared code)
└── 04_duodecimal_all_powers_digit_sum_4/
    ├── README.md
    ├── duodecimal_all_powers_digit_sum4_proof.pdf # 8-page manuscript (pdflatex, 0 warnings)
    ├── duodecimal_all_powers_digit_sum4_proof.tex # LaTeX source
    ├── duodecimal_all_powers_digit_sum4_verifier.py # Pure-Python 60-digit verifier v1.0.1 (16/16 self-tests)
    ├── proof_certificate_duodecimal_all_powers_s4.json # Deterministic SHA-256 certificate
    ├── witnesses_B12_7_7351.csv                   # Complete 934-prime registry (4,749 distinct primes)
    ├── clean_room_audit_log_B12_934.txt           # Verbatim 100% clean-room audit log (16,358.69s)
    ├── torus_prover_B12_v1.c                      # Primary 4-thread L2-bitset C11 prover (933/934)
    ├── torus_B12_finish_6791.c                    # Dedicated inline 3-prime C11 finisher (q = 6791)
    └── independent_auditor_p04_B12.c              # Clean-room C11 auditor (zero shared code)
```

---

## Verification Standards & Epistemic Policy

1. **Exact Finite Arithmetic Only:** Zero probabilistic primality tests (no Miller–Rabin shortcuts), zero heuristics, zero fitted parameters, and zero random number generators. Every covering prime is certified deterministically by both exact trial division up to $\lfloor \sqrt{p} \rfloor$ and a complete Lucas primitive-root certificate.
2. **Strict Treatment of Zero Residues:** Whenever an algebraic expression vanishes modulo $p$, the cell is treated strictly as *alive* (since $0 = 0^k \pmod p$) and is never discarded.
3. **Dual-Codebase Clean-Room Audits:** Every problem ships with a separate clean-room auditor (`independent_auditor.py` / `independent_auditor_p03_v3.c` / `independent_auditor_p04_B12.c`) sharing zero code or imports with the primary prover, cross-checking explicit power-residue sets $\lbrace x^k \bmod p \rbrace$, Lagrange-complete Euler roots, step-by-step multiplicative orders, torus enumerations, and every JSON field.
4. **Full Field-by-Field Tamper-Tested Certificates:** Every `--verify-cert` mode recomputes all mathematical sections from scratch (with 60-digit stdlib `decimal` precision for analytic bounds in Problem 04) and is self-tested against re-hashed forged certificates.
5. **Anti-Overclaim Discipline:** Trivial congruences (such as $3 \mid k$ modulo 9 or $5 \mid k$ modulo 11) are separated explicitly from non-trivial torus obstructions; analytical bounds use verbatim published constants (Laurent 2008, Bugeaud 2002) with explicit monotonicity proofs; and mathematical validity is never conflated with unverified historical priority.

---

## Citation

```bibtex
@misc{logvinovich2026fourth,
  author = {Logvinovich, Victor},
  title  = {Unconditional Proof That No Perfect Fourth Power Has Base-10 Digit Sum Equal to 4: A Minimal 5-Prime Covering on the 3D Modular Torus (Z/24Z)^3},
  year   = {2026},
  month  = {December},
  doi    = {10.13140/RG.2.2.15610.73922},
  url    = {[https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/01_fourth_power_digit_sum_4](https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/01_fourth_power_digit_sum_4)}
}

@misc{logvinovich2026higher,
  author = {Logvinovich, Victor},
  title  = {Unconditional Refutation of Base-10 Digit Sum 4 for Higher Powers: Irredundant 3D Torus Coverings for All 3 <= k <= 18 and Complete Galois Classification Over Q(sqrt(2), sqrt(3), sqrt(5))},
  year   = {2026},
  month  = {December},
  doi    = {10.13140/RG.2.2.25047.92322},
  url    = {[https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/02_higher_powers_digit_sum_4](https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/02_higher_powers_digit_sum_4)}
}

@misc{logvinovich2026allpowers,
  author = {Logvinovich, Victor},
  title  = {No Perfect Power n^k (k >= 3) Has Base-10 Digit Sum Equal to 4: Explicit Linear Forms in Two Logarithms Combined with Complete 3D Modular Torus Coverings for All Primes q <= 7,723},
  year   = {2026},
  month  = {December},
  doi    = {10.13140/RG.2.2.14313.12641},
  url    = {[https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/03_all_powers_digit_sum_4](https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/03_all_powers_digit_sum_4)}
}

@misc{logvinovich2026duodecimal,
  author = {Logvinovich, Victor},
  title  = {No Perfect Power n^k (k >= 3) Has Duodecimal (Base-12) Digit Sum Equal to 4: Independence-Free Linear Forms in Two Logarithms and Complete 3D Modular Torus Coverings for All Primes q <= 7,351},
  year   = {2026},
  month  = {December},
  doi    = {10.13140/RG.2.2.21915.30249},
  url    = {[https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/04_duodecimal_all_powers_digit_sum_4](https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/04_duodecimal_all_powers_digit_sum_4)}
}
```
