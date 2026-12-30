# Frontier Pure-Math Ping-Pong Strike 4 (`[FIBER-SPLIT]`): Open Butson Hadamard Nonexistence & Constructions (`BH(15, 12)`, `BH(17, 12)` & Adjacent Open Cells)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike04_butson_bh15_17`

## Mathematical Objective (Pure Algebraic Combinatorics & Cyclotomic Number Theory)
Read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c12_hadamard_maxdet_conference/CLOUD_C12_REPORT.md` (which certified a computer-assisted nonexistence proof for $BH(19, 15)$ via cyclotomic-norm $p$-adic valuations and modular parity constraints, plus a strictly improved max-det bound).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/NEON_RECURSIVE_WHYPEEL_BEDROCK.md` (specifically the `[FIBER-SPLIT]` / `D1` Optimal Ghost Fiber analysis of $BH(19, 15)$ and the `OPUS-1` specification for Aalto's open Butson table cells `BH(15, 12)` and `BH(17, 12)`!).

**Your Mission:**
1. **Audit Prior Art Honestly First (Law 4 — default `N0`)**:
   - Check the exact live status of Aalto's Butson Hadamard table (Lampio–Östergård–Szöllősi, Egan–Flannery, Compton–Craigen–de Launey, Winterhof, Szöllősi, and recent 2024–2026 updates) for $BH(n, q)$ around $(15, 12)$, $(17, 12)$, $(19, 12)$, $(15, 14)$, $(17, 14)$, $(19, 14)$, $(21, 10)$, $(21, 12)$, $(21, 15)$, and any adjacent open prime-or-composite-order cells! Record exact citations so we NEVER re-prove a known cell as `N1`.
2. **Apply `[FIBER-SPLIT]` Cyclotomic-Norm $p$-adic Valuation + Vanishing-Sum / Gram-Determinant / Ideal-Factorization Obstructions**:
   - Port and sharpen `C12`'s exact cyclotomic-norm $p$-adic valuation + modular parity sieve (and check Lam–Leung vanishing sums of roots of unity, Turyn/Winterhof/de Launey algebraic-integer norm obstructions, and exact integer Gram-matrix residue obstructions) on **`BH(15, 12)`**, **`BH(17, 12)`**, and adjacent genuinely OPEN cells in Aalto's table!
   - If a cell is NONEXISTENT, prove a **complete, zero-gap, exact integer/cyclotomic nonexistence theorem** (or exact computer-assisted exhaustion certificate with 100% reproducible integer arithmetic and zero skipped cases!).
   - If a cell actually EXISTS (don't bias toward nonexistence — Law 2 steelman!), construct and verify an exact explicit $BH(n, q)$ matrix over $\mathbb{Z}[\zeta_q]$!
3. **Zero-Shared-Code Dual Implementation + Pure-`Init` Lean 4.37.1 Formalization**:
   - Write TWO independent exact `int`-only Python verifiers (`verify_butson_exact_a.py` and `verify_butson_exact_b.py`, zero floats, zero bare asserts) with comprehensive adversarial mutations (`>= 200` mutations, 100% rejected), passing 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, saved to `R4.txt`).
   - Write a pure-`Init` Lean 4.37.1 formalization (`ButsonCyclotomicObstructions.lean`, `import Init` ONLY, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) proving the exact cyclotomic-norm valuation / Gram-determinant / parity obstruction theorem(s) and verify under:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh ButsonCyclotomicObstructions'`
4. Write `OPUS_STRIKE04_REPORT.md` with exact prior-art audit, honest `N0`/`N1` verdict per cell, mutation counts, Lean theorem count, and `SHA256SUMS`.
