You are working in a pure-mathematics Lean 4.37.1 formalization and exact-certificate workspace.

MISSION (`OPUS56_V42` — Exact Finite Group Theory, Sylow's Three Theorems, Simplicity of $A_5$, Non-Simplicity Obstructions Below Order 60, Burnside Orbit-Counting, and Exact Certificate Kernel):
Build a self-contained, `Init`-only Lean 4.37.1 + zero-dependency stdlib Python study in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/deliverable/`
designed to ship cleanly into `Foundation-0/math0` under `studies/finite-groups-sylow-a5-burnside/`.

STRICT ENGINEERING & VERIFICATION REQUIREMENTS:
1. Toolchain & Axioms:
   - Lean toolchain strictly `leanprover/lean4:v4.37.1` (`Init`-only, ZERO Mathlib, ZERO external Lean dependencies).
   - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `unsafe`, ZERO `implemented_by`, ZERO `extern`.
   - Use ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound` at most; keep constructive/decidable proofs axiom-free wherever natural).
   - Must pass BOTH `lake build --wfail` (0 warnings!) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v FiniteGroupsSylow` (exit code 0).
   - Include an `AxiomAudit.lean` (or `PrintAxioms.lean`) and receipt verifying exact public theorem count, axiom-free count, and `0` forbidden axioms.
   - IMPORTANT: DELETE `.lake/` completely before computing `SHA256SUMS`, so the deliverable contains ZERO `.lake/` artifacts while `lake build --wfail` reproduces cleanly from source.

2. Mathematical Scope — Five Unified Pure-Math Pillars (General Finite-Group Theorems, NO Size Caps Unless Stated, PLUS Exact Minimal Obstructions!):
   - **Pillar 1 — Finite Groups, Subgroups, Lagrange, Normal Subgroups, Quotients, Isomorphism Theorems & Cayley:**
     * Formalize general finite `FinGroup` (on finite types or explicit `Fin n` / list-finiteness structure with clean decidable equality) together with `Subgroup`, `NormalSubgroup`, `GroupHom`, `Kernel`, `Image`, `QuotientGroup`, and `Center Z(G)`.
     * Prove **Lagrange's Theorem** (`|H| * [G : H] = |G|` for ANY subgroup `H ≤ G` of ANY finite group `G`), element order divides `|G|` (`g^|G| = 1`), and groups of prime order `p` are cyclic (`G ≃ Z/pZ`).
     * Prove the **First Isomorphism Theorem** (`G / ker(φ) ≃ im(φ)`), **Correspondence Theorem** (bijection between subgroups containing `N` and subgroups of `G/N`, preserving normality and index), **Cayley's Embedding Theorem** (every finite group embeds into `Sym(G)`), and **Index-2 Normality** (every subgroup of index 2 is normal).
   - **Pillar 2 — Group Actions, Orbit-Stabilizer, Class Equation, $p$-Groups, Cauchy & Sylow's Three Theorems:**
     * Formalize general finite `GroupAction G X`, orbits, stabilizers, and fixed points `Fix(g)`.
     * Prove the **Orbit-Stabilizer Theorem** (`|Orb(x)| * |Stab(x)| = |G|`) and the **Class Equation** (`|G| = |Z(G)| + ∑ [G : C_G(x_i)]` over non-central conjugacy classes).
     * Prove **Burnside's Orbit-Counting Lemma** (`|X / G| * |G| = ∑_{g ∈ G} |Fix(g)|` in exact integer form!) AND apply it to prove exact **Pólya/Burnside Necklace Counting** for cyclic `C_n` and dihedral `D_n` actions on `k`-colorings (verified symbolically for general `n, k` on prime `p` -> Fermat's Little Theorem `(k^p - k) ≡ 0 mod p` as a one-line Burnside corollary!, plus exact closed-form table for `n = 1..12`!).
     * Prove **$p$-Group Non-Trivial Center** (every nontrivial finite `p`-group has `|Z(G)| > 1`, hence `p | |Z(G)|`, and every group of order `p^2` is abelian!).
     * Prove **Cauchy's Theorem** (if prime `p | |G|`, then `G` has an element of order `p` — e.g. via McKay's clean cyclic-shift action on `{(g_1,...,g_p) | g_1...g_p = 1}`!).
     * Prove **ALL THREE SYLOW THEOREMS** for EVERY finite group `G` and EVERY prime `p` (e.g., Wielandt's clean action on `p^k`-element subsets for Sylow I, and conjugation/left-multiplication action on `Syl_p(G)` for Sylow II & III — NO order cap!!):
       1. **Sylow I (Existence):** If `p^a | |G|`, `G` has a subgroup of order `p^a` (in particular a Sylow `p`-subgroup of order `p^v` where `p^v ‖ |G|`).
       2. **Sylow II (Conjugacy & Containment):** Every `p`-subgroup is contained in some Sylow `p`-subgroup, and all Sylow `p`-subgroups are conjugate.
       3. **Sylow III (Counting & Uniqueness):** `n_p | m` (where `|G| = p^v m`, `p ∤ m`), `n_p ≡ 1 (mod p)`, AND `n_p = 1` iff the Sylow `p`-subgroup is normal (`P ◁ G`).
   - **Pillar 3 — Simplicity of $A_5$ AND Exact Non-Simplicity Obstruction Theorem for EVERY Composite Order $n < 60$:**
     * Construct `S_n` and `A_n` (`Fin n` permutations, exact sign homomorphism `sgn : S_n → Bool`, `A_n = ker(sgn)`, `|S_n| = n!`, `|A_n| = n!/2` for `n ≥ 2`).
     * Prove **Simplicity of $A_5$** (`|A_5| = 60`): compute exact conjugacy-class sizes of `A_5` (`1, 15, 20, 12, 12`) in Lean and prove NO proper nontrivial subset containing `1` sums to a divisor of `60` — therefore `A_5` has NO proper nontrivial normal subgroup! (Also prove `A_5` is generated by 3-cycles, AND prove `A_4` is NOT simple because `V_4 ◁ A_4` of order `4` AND `A_4` has NO subgroup of order `6` — the classic converse-of-Lagrange minimal counterexample!!).
     * Prove the **Minimal Non-Abelian Simple Order Theorem**: for EVERY composite integer `n` with `2 ≤ n < 60` (`n` not prime), NO finite group `G` of order `n` is simple! Prove this systematically via general Sylow/counting/action lemmas (`p^k` for `k ≥ 2`; `pq` with `p < q`; `p^2 q`; `p^k q` via Sylow III; `p q r` via element counting; `|G| = 24, 36, 48` via the `G → S_{[G:P]}` coset-action homomorphism kernel theorem — if `|G| ∤ [G:H]!`, `H` contains a nontrivial normal core!; plus `|G| = 30, 40, 42, 56` by Sylow counting). Check EVERY composite `n ∈ [4..59]` cleanly with ZERO gaps!
     * Prove the **Converse-of-Lagrange Minimal Obstruction**: `12` is the LEAST order of a group failing the converse of Lagrange (`A_4` has order `12`, `6 | 12`, no subgroup of order `6`; while every group of order `< 12` has subgroups of EVERY divisor order — wait: check if every group of order `< 12` is abelian or `S_3`/`D_4`/`Q_8`/`D_5`, ALL of which satisfy converse of Lagrange! Prove that exact minimality!).
   - **Pillar 4 — Solvability / Derived Series & Minimal Non-Solvable / Non-Abelian Obstructions:**
     * Formalize commutator `[a, b] = a b a^{-1} b^{-1}`, derived subgroup `G'`, and solvability (abelian tower / derived series reaches `{1}`).
     * Prove every abelian group is solvable, every finite `p`-group is solvable, every group of order `< 60` is solvable (or derive directly from Pillar 3 via strong induction on `|G|`: if `G` has a proper nontrivial normal subgroup `N`, both `N` and `G/N` have strictly smaller order `< 60` -> by induction both are solvable -> extension of solvable by solvable is solvable! That gives **EVERY group of order `< 60` is solvable** in ~15 lines from Pillar 3!!), AND prove `A_5` is NOT solvable (`A_5' = A_5`), pinning **`60` as the exact minimal non-solvable finite group order**!!
     * Prove `S_3` (`|S_3| = 6`) is the minimal non-abelian group (every group of order `≤ 5` is abelian), and `Q_8` vs `D_4` (`|G| = 8`) are non-isomorphic non-abelian groups of order `8` (distinguished by exact element-order spectrum: `Q_8` has one element of order `2` and six of order `4`, while `D_4` has five of order `2` and two of order `4`!).
   - **Pillar 5 — Verified Exact Certificate Kernel + `>= 1,000` Lean Kernel == Python Exact Fault-Code Parity:**
     * Build a verified Lean certificate checker `check : CertPkg → CheckResult` with an explicit typed `FaultCode` enum covering ALL five pillars (group-table axiom/Lagrange/quotient certificates, Burnside orbit-counting & necklace certificates, Sylow `p`-subgroup + conjugator + `n_p` certificates, normal-subgroup non-simplicity certificates for composite orders `< 60`, `A_5` conjugacy-class simplicity & `A_4` order-6-absence certificates, `Q_8` vs `D_4` order-spectrum separation certificates) with a proved soundness theorem `check_sound : check pkg = .ok → Valid pkg`!
     * Build a standalone stdlib-only Python implementation `verify_independent.py` (ZERO third-party packages, ZERO bare `assert`s — use explicit `if not cond: raise ValueError(...)`, ZERO shadowed nested loop variables for CodeQL cleanliness) that:
       1. Independently verifies all stored exact certificates + checks Lean kernel == Python parity INCLUDING exact fault code on **at least `1,000` test cases** (stored valid/invalid witnesses + deterministic seeded random mutants hitting EVERY `FaultCode` variant!).
       2. Runs byte-identical across ALL 3 Python invocation modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
       3. Includes negative-control Lean refusals (`>= 6` false Lean claims refused) and Python tampered-package rejections (`>= 6` tampered certificates rejected with exact expected fault codes).
     * If you discover ANY subtlety or inaccuracy in any prompt claim above, DO NOT weaken silently — catch it, prove the exact mathematical truth, and document the correction clearly in the report!

3. External Writing Gate (`apros` MANDATORY):
   - BEFORE writing `deliverable/README.md` or `deliverable/FINDINGS.md`, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Write crisp, clear, direct technical prose in Raz's voice: ZERO em dashes (`—`), ZERO stock intros, ZERO internal IDs (`OPUS56_V42`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO model/agent names, ZERO `.log` files in `SHA256SUMS` (use `.txt`/`.json`).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on BOTH `deliverable/README.md` and `deliverable/FINDINGS.md` and achieve `0` errors / `0` warnings!

4. Deliverable Manifest & Final Report:
   - Delete `.lake/` completely before computing `SHA256SUMS` inside `deliverable/` (`sha256sum` sorted relative paths, verified via `sha256sum -c SHA256SUMS`).
   - Write a concise, exact summary report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/OPUS56_V42_REPORT.md`
     covering: total public Lean theorems, axiom-free count, forbidden axiom count (`0`), `lake build --wfail` & `leanchecker --fresh` timings/exit codes, exact theorems proved across Pillars 1–5 (specifically confirming Sylow I/II/III, Burnside, `A_5` simplicity, EVERY composite `< 60` non-simple & solvable, `A_4` minimal Lagrange-converse obstruction at order `12`, `S_3` minimal non-abelian at `6`, `Q_8` vs `D_4` separation), any brief corrections caught, Lean==Python mutant parity count & fault-code coverage, 3-mode Python SHA-256 parity, `SHA256SUMS` count, and `apros` gate results.
