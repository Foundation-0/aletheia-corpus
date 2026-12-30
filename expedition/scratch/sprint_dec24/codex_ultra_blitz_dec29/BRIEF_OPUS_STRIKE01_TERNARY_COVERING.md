# Frontier Pure-Math Ping-Pong Strike 1: Ternary & Mixed Covering Code Lower Bounds via Mod-3 Hamming-Weight Residue Duals

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike01_ternary_covering_mod3`

## Mathematical Objective (Pure Combinatorics & Exact Integer Linear Programming)
Two prior studies produced complementary exact linear-programming obstructions:
1. Mod-3 Hamming-weight residue cuts (`../cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md`) produced 7 strict ternary linear-code upper-bound improvements over Grassl (`codetables.de`) and MinT via exact integer Farkas certificates.
2. Subspace & covering-code integer linear programs (`../door69_subspace_covering_wave2/DOOR69_SUBSPACE_COVERING_WAVE2_REPORT.md`) improved 3 binary/quaternary covering bounds ($K_2(27,2)$, $K_4(8,1)$, $K_4(10,1)$) and 2 infinite subspace-code families, while leaving ternary covering codes $K_3(n, R)$ ($n \in 6..18$, $R \in \{1, 2, 3\}$) untouched.
3. A partial mixed-covering study (`../door78_coding_theory_covering_wave2/`) began formulating multiple-coverage boundary inequalities for mixed covering codes such as $K(7, 7, 2)$.

**Your Mission:**
1. **Audit live prior-art baselines first** (Keri's covering code tables, Östergård, Lobstein, Brouwer, Habsieger, Krivelevich–Sudakov–Vu) for ternary covering codes $K_3(n, R)$ ($n \in [6, 18]$, $R \in \{1, 2, 3\}$) and small mixed covering codes $K_3^{b} K_2^{a}(R)$. Record the exact best known published lower and upper bounds with explicit citations before claiming any improvement (`N0` by default until verified!).
2. **Design & solve exact integer/rational LP duals** combining:
   - Exact ternary Krawtchouk / Delsarte covering inequalities,
   - Mod-3 Hamming-weight / parity-class residue cuts and integrality tightening (rounding/Gomory-Chvátal cuts + sphere-covering excess counting + multiple-coverage boundary inequalities),
   - Exact rational/integer Farkas dual multipliers (`fractions.Fraction` / `int`, ZERO floating-point claims!).
3. **Target**: Certify as many genuinely NEW (`N1`) strict lower-bound improvements on $K_3(n, R)$ and/or mixed covering codes $K(n_1, n_2, R)$ as mathematically possible, PLUS prove at least one **parameterized infinite-family exact covering/subspace obstruction theorem** if a clean algebraic pattern emerges!
4. **Zero-Shared-Code Independent Verification + Pure-`Init` Lean 4.37.1 Formalization**:
   - Write an exact standalone integer-only Python verifier (`verify_ternary_covering_exact.py`) using ONLY `int` / `fractions.Fraction`, with adversarial mutation tests (perturb dual multipliers, weaken RHS by 1, drop constraints, test non-covering codes) confirming 100% mutation rejection.
   - Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and save `R4.txt` confirming byte-identical SHA-256 outputs.
   - Write a pure-`Init` Lean 4.37.1 formalization (`TernaryCoveringBounds.lean`, `import Init` ONLY, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) proving the exact Farkas duality soundness theorem + key concrete/infinite-family bounds! Compile and kernel-check under:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh TernaryCoveringBounds'`
5. Write `OPUS_STRIKE01_REPORT.md` with exact tables, prior-art comparison, honest `N0`/`N1` tags, mutation counts, Lean theorem count, and `SHA256SUMS`.
