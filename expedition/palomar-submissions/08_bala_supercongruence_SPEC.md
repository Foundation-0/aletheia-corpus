# Palomar Submission #8 Readiness Spec — Bala Supercongruence Global Classification

**Status:** `PREP / PRE-FORMALIZATION` (`2026-12-15`, Law-4 Honest Gate — **NOT yet ready for live Palomar form submission**)

## 1. Target Result (`N2` Candidate — `B3` Breakthrough)
- **Statement (Theorem B):** Fix an integer $s \ge 1$ and $c \in \mathbb{Q}$. The universal supercongruence
  $$v_{m,s}(n p^r; c) - v_{m,s}(n p^{r-1}; c) \equiv 0 \pmod{p^{3r}}$$
  holds for all $m \in \mathbb{Z}$, all primes $p \ge 5$, and all integers $n, r \ge 1$ **if and only if** $c = 0$ or $(c = -4 \text{ and } s \in \{1, 2\})$.
- **Canonical Repository & Active Draft PR:** `Foundation-0/math0` (`PR #113`, branch `feat/bala-supercongruence-classification`, commit `7abe6f24cfbb44cb6778928817284315aa5b5c29`; AlphaXiv v2 manuscript + `verify_genus1_asd_s34.py` syncing now).
- **Target Palomar Branch (once formalized):** `Foundation-0/math0` @ `palomar/bala-supercongruence` (preserving original `math0` commit provenance per PI directive).

## 2. Current Verification State (Strict Law-4 Boundary)
- **Written Proof:** Complete `iff` proof repaired through directed symbolic audit (`FINDINGS.md`, `paper.tex` v2).
- **Independent Exact Arithmetic:** `2,430` exact grid cases + `405/405` step-1 & step-2 checks + negative controls (`c = -27/4` at $p=5$; $p=5$ exact base-class law mod $5^{R+2}$); `3x -I` byte-identical, `0` bare asserts.
- **Current Lean `v4.36.0` Scope (HONEST GAP):** `BalaSupercongruence.lean` (`150L`, Pure-`Init`, `0` sorry, `0` warnings, `14` `#print axioms` theorem checks, `[]` axioms, `leanchecker --fresh RC=0`) formalizes the **algebraic & finite core** (`generatingFunction`, `blockCorrection`, `secondTower`, etc.), **NOT yet** the full universally quantified `∀ m n p r` classification theorem.

## 3. Exact Missing Lean Nodes Required Before Minting Live Palomar Form Sheet #8
Per Palomar Registry requirements (end-to-end kernel-checked theorem in `Challenge.lean` with zero sorry, `con-ron` + `nanoda_bin` CI GREEN, and blinded EU audit PASS), the following nodes (documented in `FINDINGS.md` L205–220 & `ASTRA_SELF_METAREFLECTION.md`) must be formalized in Lean `4.36.0` before generating `08_bala_supercongruence.md`:
1. **General Reflected Identity:** Formalize the polynomial/formal-series identity $S(1-y)^2 - 4z = (1-yS)^2 - 4zSy^2$ ($S=1+4z$) and coefficient extraction for all $m \in \mathbb{Z}, n \ge 1$.
2. **Exact $p$-Adic Valuation & Nested Half-Block Lemmas:** Formalize $\sum_{j=1}^{(p-1)/2} j^{-2} \equiv 0 \pmod{p^a}$ lifting and Jacobsthal ratio valuation $R(x+y) = R(x)R(y)\frac{J(2x,2y)}{J(x,y)^2}$ for all primes $p \ge 5$ and $r \ge 1$.
3. **Necessity Obstruction Lemmas:** Formalize first-digit carry obstruction $q_k = \lfloor sk/p \rfloor$, Bertrand's postulate ($s \ge 5$) witness prime existence, and rational perturbation valuation drop ($c \notin \{0,-4\}$).
4. **Packaging & Preflight:** Add `Challenge.lean`, `lakefile.toml`, `.github/workflows/palomar-preflight.yml`, confirm `leanchecker --fresh RC=0` + Palomar Preflight CI GREEN + blinded EU `vibe` audit PASS, then emit the trimmed 1-paragraph form sheet `08_bala_supercongruence.md`.

## 4. Planned Companion Formalization (`#9` Candidate)
- If `gpt-6.3-astra` settles the all-$r$ genus-1 CM Modular ASD theorem for $s \in \{3, 4\}$ ($\Delta_r - p a_p(E_s)\Delta_{r-1} + p^3\Delta_{r-2} \equiv 0 \pmod{p^{2r-1}}$ — currently `192/192` exact-verified, $r=2$ proved), prepare companion spec `09_bala_cm_asd_genus1_SPEC.md`.
