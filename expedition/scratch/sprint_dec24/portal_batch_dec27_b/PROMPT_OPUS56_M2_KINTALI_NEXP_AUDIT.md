# MATH FRONTIER M2 — Adversarial Line-by-Line Audit of Kintali `NEXP ⊈ TC⁰_nu` (`hexagon:2612.08020v1`) & Exact Extraction of `Lem 4.1–4.3` + `Lem 5.1` + `scaled-kannan.pdf`

You are an independent frontier complexity-theory and combinatorics auditor (`claude-opus-5-6 --thinking xhigh`). Steelman first (Law 2), never dismiss an AI-assisted complexity proof on prejudice, AND verify every single load-bearing inequality, quantifier, visibility condition, and complexity bound ruthlessly (Laws 3 & 4)!

## Working Directory & Raw T0 Source
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_b/m2_audit`
- Raw harvested T0 source (`NEXP.tex`, `NEXP.pdf`, `scaled-kannan.pdf`, `EXCAVATION_BRIEF.md`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_b/`
- Cap any multiprocessing to `<= 4` workers and do NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`).

## Mandatory Audit & Extraction Objectives
1. **Line-by-Line Audit of the Four Make-or-Break Seams in `../raw_t0/` (`NEXP.tex`):**
   - **Seam 1 (`Lem 2.1` & `Lem 2.2`):** Audit the $\mathbb{F}_2$ bilinear-map $j$-section induction indexing, determinant shift $P(Z+\mu)$, and linear-code minimum distance / degree-reduction bound. Test numerically on concrete small $(j, N, d)$ matrices in Python (`audit_seams_1_2.py`)!
   - **Seam 2 (`§3.2`):** Audit the visibility condition $y_i = v_\tau \cdot C$ in the constant-height NOF XOR transcript and track the **exact transcript length / parameter growth across all $L_*$ merges**! Does the exponent stay $o(\sqrt{n})$ or blow up?
   - **Seam 3 (`§3.3`):** Audit the projected teams $\theta(c)_\beta = l$ and the $2^{J_0 m^{1/10}}$ blowup vs the claimed $2^{n - \lfloor\sqrt{n}\rfloor} \cdot \operatorname{poly}(n)$ deterministic exact `#SAT` runtime in Theorem 6.1! Check every single parameter coupling $(n, m, J_0, \varepsilon, M_0)$!
   - **Seam 4 (`Lem 5.1`, `§6`, `Lem 9.1–9.2`):** Audit fixed-tape sort, $K=1$ variable-$S_\lambda$ Möbius inversion / recursive $C_1 \ne C_2$ correction, Beneš trace check, AND **explicit computability / runtime of $H(k)$ in `Lem 9.1` and $B_n$ in `Lem 9.2`** (this is a notorious failure point in Williams-style `#SAT -> NEXP` proofs!).
   - If you find a fatal bug in ANY seam: construct an **explicit, executable minimal counterexample** (`file:line` in `NEXP.tex` + Python script demonstrating exact violation) AND test whether the bug is **prototype friction (repairable)** or a **structural obstruction** (Law 2)!
2. **Independent Exact Verification & Generalization of the Solid Combinatorial Core:**
   - Independently prove & exhaustively verify (`verify_matching_and_conv.py`, zero bare `assert`s):
     - **`Lem 4.1–4.3`:** Colored matching complex $K(j, N)$ filling parity identity (connecting directly to disjoint-matching parity sign reversal!).
     - **`Lem 5.1`:** Word-pairing / admissible-selector / ranked subset convolution over $\mathbb{Z}/M_0\mathbb{Z}$ with recursive $C_1 \ne C_2$ correction (verify exact algebraic identity on non-trivial parameter grids!).
     - **`scaled-kannan.pdf`:** Independently verify every single constant and inequality in the 3-page `n >= 256` circuit lower-bound theorem (`P=NP => ∃L ∈ DTIME(n^{O(log n)})` needing circuit size $> 2^{\lceil \log n \rceil^2}$) and write exact Lean 4 theorem signatures in `THEOREM_AND_LEAN_BLUEPRINT.md` for Astra R2 formalization!

## Deliverable (`deliverable/`)
- `deliverable/audit_seams_1_2.py`, `deliverable/audit_seams_3_4.py`, `deliverable/verify_matching_and_conv.py`, `deliverable/run_all.py` (zero bare `assert`s; passes `python3 -I -B`, `-I -O -B`, `-I -B -W error` in `<= 60s`).
- `deliverable/AUDIT_REPORT.md` (forensic `file:line` verdict on every seam: `VERIFIED` / `REPAIRABLE_GAP` / `FATAL_OBSTRUCTION`, plus exact minimal counterexample if found) and `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`; write crisp `deliverable/FINDINGS.md` (`<= 42` lines, zero internal IDs, zero em-dashes, zero `/home/` paths) passing `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
- Generate `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
