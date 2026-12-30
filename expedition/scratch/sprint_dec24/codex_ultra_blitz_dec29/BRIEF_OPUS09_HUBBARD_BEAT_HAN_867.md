ALETHEIA-SCOPE: pure-lean

# Frontier Condensed-Matter Physics Strike: Beating the `-0.867` Infinite-Lattice 2D Doped Hubbard Lower Bound ($U=8, n=7/8$) via Symmetry-Reduced Exact-Rational Fermionic SOS + Pure-`Init` Lean 4.37.1

## Mission
Establish a **world-record exact-rational, machine-checked lower bound on the ground-state energy per site $e(U=8, n=7/8)$ of the infinite 2D square-lattice repulsive Hubbard model** ($t=1, U=8$, doping $n = 7/8 = 0.875$, i.e. $1/8$ hole doping — the flagship cuprate strong-correlation benchmark), **strictly surpassing Han's published floating-point $K=7$ bootstrap bound of `-0.867`** (and our own prior certified bound of `-5521/6250 = -0.88336` in `../opus07_hubbard_doped_patch_sdp/`).

## Reference Prior Work (READ-ONLY — DO NOT MODIFY!)
Read the prior exact-rational infinite-lattice fermionic SOS package (read-only!) in:
- `../opus07_hubbard_doped_patch_sdp/OPUS07_HUBBARD_DOPED_REPORT.md`
- `../opus07_hubbard_doped_patch_sdp/search/` and verifier scripts there.

Do **NOT** edit, create, or delete any file inside `../opus07_hubbard_doped_patch_sdp/` — another process is currently packaging it. Write ALL new code, certificates, Lean proofs, and reports strictly inside your own working directory:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867`

## Key Mathematical & Algorithmic Strategy (Why `-0.88336` Stopped Short and How to Break `-0.867`)
In the prior run (`-5521/6250 = -0.88336`), the gap to Han's `-0.867` was only `0.01636` per site, and the report explicitly identified why:
1. Larger fermionic operator bases (**full three-site strings, $2 \times 2$ plaquette strings, distance-$\sqrt{5}$ hops, and five-letter fermionic strings on three/four sites**) were left unexplored purely due to runtime without full symmetry block-diagonalization.
2. Pair and long-range particle-hole operators added `< 0.001` once range-2 strings were included, and redundant equations of motion added `0.000000000`.
3. **Symmetry Exploitation (THE KEY LEVER):** The infinite 2D square-lattice Hubbard Hamiltonian at fixed $n = 7/8$ is invariant under:
   - Lattice translations $\mathbb{Z}^2$ (already enforced via translation-invariant operator averages $\langle O \rangle$),
   - Point group $D_4$ (8 elements: rotations + reflections of the square lattice),
   - Spin-flip $\mathbb{Z}_2$ ($\uparrow \leftrightarrow \downarrow$) and $SU(2)$ spin conservation ($S_z$-sector decomposition + singlet/triplet pairing),
   - Hermitian conjugation ($\dagger$, real-symmetric Gram blocks).
   Decomposing the Gram matrices into $D_4 \times \mathbb{Z}_2^{\text{spin}} \times S_z$ irreducible representations reduces PSD block dimensions by **4× to 16×** (turning $O(m^3)$ SDP solves 50×–1000× faster!), letting you include **full $2\times 2$ plaquette + 3-site 5-letter + range-$\sqrt{5}$ fermionic operator strings** well within CPU RAM!
4. **Even Deeper Physics Check (SOP-27 Why-Peel):**
   - Remember that the infinite-lattice variational energy at $U=8, n=7/8$ (AFQMC / DMRG / iPEPS consensus) is around `-0.74` to `-0.76`, while Han's floating-point $K=7$ bootstrap is `-0.867`. There is **> 0.10 per site of genuine physical headroom** above `-0.867`!
   - Also check whether **exact $SU(2)$ total-spin Casimir constraints** ($\langle [S^+, O] \rangle = 0$ / $\langle S^- S^+ O \rangle$ symmetries), **positivity of anticommutator/commutator moment blocks** ($\langle A^\dagger A \rangle \ge 0$ AND $\langle A A^\dagger \rangle \ge 0$), or **chemical-potential / particle-number-squared variance positivity** ($\langle (\hat{n}_B - \bar{n}_B)^2 \rangle \ge 0$ or exact finite-patch $N$-representability / 2-RDM $P, Q, G, T_1, T_2$ conditions embedded translation-invariantly on $2\times 2$ and $2\times 3$ / 5-site cross clusters!) yield an even larger jump!
   - Wait: **CRITICAL RIGOR CHECK (Law 3):** Every single constraint included in the SOS dual MUST be **strictly mathematically valid for EVERY translation-invariant state on the infinite 2D square lattice at density $n = 7/8$** (no finite-size assumptions, no unproved symmetry-breaking assumptions, no sign assumptions!). For example, translation-invariant states CAN spontaneously break $D_4$ or spin symmetry in a pure state, EXCEPT that averaging any state over the finite group $D_4 \times \mathbb{Z}_2^{\text{spin}}$ preserves its energy per site and density $n = 7/8$ while producing a $D_4 \times \mathbb{Z}_2^{\text{spin}}$-invariant state! State and prove this convex-averaging invariance lemma cleanly in your report and Lean module!

## CRITICAL HOST & LEAN SAFETY RULES (MUST OBEY)
1. **CPU ONLY:** `CUDA_VISIBLE_DEVICES=""` is set. Use `$HOME/.venvs/aletheia-gpu/bin/python3` ONLY for CPU `numpy`/`scipy`/`clarabel`/`scs`/`cvxpy` numerical SDP solving during certificate search. Keep peak RAM `< 6 GiB` (check `free -h` before large solves).
2. **NEVER run `leanchecker --help` or `leanchecker --version`!** Lean 4.37.1 hangs and leaks 10–16 GiB RAM on `--help`/`--version`. Always run `timeout 300 $HOME/.local/bin/leanchecker --fresh <ModuleName>` directly!
3. **Host Guard (`K-06`):** Before running `lake build` or `leanchecker --fresh`, verify `MemAvailable >= 12 GiB` and serialize with `flock "$HOME/.cache/aletheia-pools/lean.lock"`.

## Deliverables (All inside `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867`)
1. **Symmetry-Reduced Infinite-Lattice SDP Search (`search/`):**
   - Document the exact operator hierarchy tried (e.g., Tier 0 = prior `-0.88336` reproduction, Tier 1 = $D_4$-reduced 3-site 3-letter + full $2\times 2$ plaquette, Tier 2 = 5-letter 3-site + plaquette + $T_1/T_2$ / $2\times 2$ 2-RDM, etc.), exact block dimensions, solve times, and floating-point dual bounds at each tier.
   - Aim to **strictly beat `-0.867`** (and push as close to `-0.84` / `-0.82` as exact rational certification cleanly supports!). If an unexpected ceiling appears, diagnose it honestly (Law 3/4 + SOP-25) rather than exaggerating.
2. **Zero-Float Exact Rational Certificate & Standalone Independent Verifier (`verify_hubbard_exact.py`):**
   - Project the floating-point dual SDP solution to exact `fractions.Fraction` / integer rational $L D L^\top$ (or Cholesky-free rational Gram factors $Q = L D L^\top$ with strictly positive rational pivots $D_i > 0$ — ZERO floats!) plus exact rational operator-algebra multiplication table verification directly from canonical anticommutation relations $\{c_{i\sigma}, c^\dagger_{j\tau}\} = \delta_{ij}\delta_{\sigma\tau}$!
   - `verify_hubbard_exact.py` MUST be **100% Python stdlib only** (`int`, `fractions.Fraction`, `json`, `hashlib`), ZERO floats, ZERO bare `assert`s (explicit `require()` raising `RuntimeError`), plus an **adversarial mutation test** (mutating pivots/coefficients/algebra terms and confirming every mutation is rejected) and **small exact-diagonalization sanity checks** (e.g., $2\times 2$, 6-site, 8-site clusters confirm exact ground-state energy $\ge$ our bound!).
   - Pass **3× R4 parity**: `python3 -I -B verify_hubbard_exact.py`, `python3 -I -O -B verify_hubbard_exact.py`, `python3 -I -B -W error verify_hubbard_exact.py` with byte-identical deterministic SHA-256!
3. **Pure-`Init` Lean 4.37.1 Formal Proof (`lean/`):**
   - Pinned `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml`, pure `import Init` (zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`).
   - Formally prove:
     (a) the abstract algebraic SOS lower-bound theorem (including the $D_4 \times \mathbb{Z}_2$ convex-averaging energy invariance theorem and translation-invariant state positivity), AND
     (b) the exact rational $L D L^\top$ positivity & operator-identity certificate for the new certified rational bound `e(U=8, n=7/8) >= -p/q` (strictly stronger than `-5521/6250`, targeting `> -0.867`!) — either full exact certificate checked in kernel OR if the full SOS has very many blocks, keep block sizes crisp via $D_4 \times \mathbb{Z}_2$ reduction so the ENTIRE certificate checks cleanly in `lake build` + `timeout 300 $HOME/.local/bin/leanchecker --fresh` (`RC=0`, standard axioms only via `#print axioms`)!
4. **Honest Report (`OPUS09_HUBBARD_BEAT_HAN_REPORT.md`):**
   - Clear hierarchy table comparing: prior `physics0#28` (`-1.0725`), `3×3` floating-point cluster SOS (`-0.966536`), `OPUS-7` (`-0.88336`), Han's floating-point `K=7` bootstrap (`-0.867`), exact small-cluster checks, and your new exact-rational + Lean-certified infinite-lattice bound `e >= -p/q`.
   - Include exact SHA-256 of `verify_hubbard_exact.py` 3× R4 output, `lake build` + `leanchecker --fresh` receipts, `#print axioms` output, `SHA256SUMS`, and honest Law-4 novelty & scope accounting (`N0`/`N1`, exact assumptions).
   - Do **NOT** push to GitHub yourself (a dedicated shipper will handle `apros` and PR staging after auditing your outputs).
