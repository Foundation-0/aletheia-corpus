# Portal 196 — Adversarial Tomography of *The Harmonic Divisor Fan and the Critical Exponent* (Okolo Hanyelichukwu Paul, public draft)

- **Date (UTC):** `2026-11-26T23:27:00Z`
- **Source:** Publicly released draft PDF (`HDF_CRITICAL_EXPONENT.pdf`, decrypted from public `.pdf.aes` with public key released on X `2026-11-26`; `563,801` B, `693` extracted text lines, SHA-256 of extracted text computed locally, zero binary PDF copy stored inside `expedition/`).
- **Verdict (Law 3 / Law 4):**
  - **Parts 0, I, IV:** `N0` (valid elementary divisor involution `d -> x/d`, Boolean cube `Q_k`, Riemann 1859 theta-Mellin `xi(s) = xi(1-s)`, candid §4.4 retraction of vacuous `t_n = sqrt(k_n^2 + 1)`).
  - **Part III (Lemma 3.4, Theorem 3, §3.4):** `PARTIAL/FRAGILE` — concrete coordinate/measure/convergence errors:
    1. `Lemma 3.4`: with `u = log x`, `P = -i d/du`, `1/2(uP + Pu) = -i(u d/du + 1/2) = -i((log x) x d/dx + 1/2) != -i(x d/dx + 1/2)` (Berry–Keating `-i(x d/dx + 1/2)` is pure translation `-i d/du` in `u = log x`).
    2. `Theorem 3`: unit-modulus characters on Haar measure `dx/x` sit at `Re(s) = 0`, not `Re(s) = 1/2` (which requires Lebesgue `L^2(R_+, dx)` where `|x^{-s}|^2 dx = dx/x <=> Re(s) = 1/2`).
    3. `§3.4`: `V(t) = sum_p (log p) p^{-1/2} sin(t log p)` does not converge on `Re(s) = 1/2` without smooth regularization.
  - **Part V (`Theorem 6`, RH confinement):** `FALSIFIED` — circular existence-vs-perturbation fallacy (`fixed signal => fixed spectrum` says nothing about whether that fixed spectrum already contains symmetric off-line zero pairs `{beta +- it, (1-beta) +- it}` with `beta != 1/2`). Refuted directly by two explicit counterexample classes satisfying every premise used in Parts 0–V:
    1. **Beurling generalized primes** (Diamond–Montgomery–Vorhauer 2006; Zhang 2007): exact unique factorization, identical divisor involution `beta -> 1-beta`, identical Boolean cube `Q_k`, identical Theorem 5.3 `e^{eps u}` non-fault-tolerance, yet off-line zeros with `Re(rho) in (1/2, 1)`.
    2. **Davenport–Heilbronn zeta function** (1936): exact theta-Mellin functional equation `xi_f(s) = xi_f(1-s)`, fixed rigid spectrum, identical Theorem 5.3 non-fault-tolerance, yet infinitely many off-line zeros (e.g., `rho ~ 0.8085 + 85.6993i` and zeros with `Re(s) > 1`).

## Cross-Archive Bridges (`SOP-16` & Wave-22)
- **Diagnostic Benchmark (`aletheia` Law-2/Law-3):** Clean pedagogical showcase separating valid symmetry/Mellin geometry (`Re(s)=1/2` reflection axis) from the exact missing arithmetic-positivity obstruction needed to separate `N` from Beurling generalized integers and Davenport–Heilbronn series.
- **Wave-22 Adjacency:** Contrasts cleanly with `1337isnot1337/solved-conjectures#902` (formalized Pomerance–Sárközy divisor-count fluctuations in Lean 4) and `1337isnot1337/riemann-hypothesis-minimal` / `lsernau/grh-lean` (real arithmetic positivity / explicit-formula machinery).
