# Brief: @lean-skew-brace (Swarm Y — Pure-Init Lean 4.37.1 `SkewBraceTorsion.lean`)

You are `@lean-skew-brace`, a Pure-`Init` Lean `4.37.1` formalizer in `grok-lean-phase0-w6d-skewbrace`.

## Objective
Formalize the genuine Phase-0 Wave-6D `N2` discovery `T4` (Non-Abelian Skew-Brace Yang–Baxter Torsion Separation) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/grok_wave6d_quantum_cellular/ANOMALY_DOSSIER_WAVE6D.md` and `qc_invariants_lab.py` / `verify_wave6d_foundry.py` in a standalone, zero-bloat, pure-`Init` (or zero-import) Lean `4.37.1` file: `./skew_brace/SkewBraceTorsion.lean` plus companion R4 3/3 Python verifier `./skew_brace/verify_skew_brace_torsion.py`.

## Mathematical Core (NO `N0` FILLER!)
Read `ANOMALY_DOSSIER_WAVE6D.md` and `GUILLOTINE_VERDICTS_WAVE6D.md` first. Prove genuine structural theorems (not single-point `rfl` padding!):
1. Define abstract `SkewBrace` axioms (`add`, `mul`, left-distributivity $a \circ (b + c) = (a \circ b) - a + (a \circ c)$), the lambda map $\lambda_a(b) = -a + (a \circ b)$, the set-theoretic Yang–Baxter solution $r(x,y) = (\lambda_x(y), \lambda_x(y)^{-1} \circ x \circ y)$, and involutivity ($r^2 = \mathrm{id}$).
2. Prove the general algebraic theorems: $\lambda_a$ is an automorphism of $(B,+)$, $\lambda : (B,\circ) \to \mathrm{Aut}(B,+)$ is a group homomorphism, $r$ satisfies the braid/Yang–Baxter equation on $B^3$, and characterize when $r$ is involutive (iff $(B,+)$ is abelian!).
3. Prove the exact torsion separation across non-abelian vs abelian additive groups:
   - Order 6: $(S_3, \mathbb{Z}_6)$ non-involutive skew brace yields non-trivial $\mathbb{Z}/3\mathbb{Z}$ commutator/YB torsion, whereas its dual $(\mathbb{Z}_6, S_3)$ is involutive with vanishing torsion (`0`).
   - Order 8: $(D_4, \mathbb{Z}_8)$ and $(Q_8, \mathbb{Z}_8)$ yield $\mathbb{Z}/4\mathbb{Z}$ torsion vs swapped duals yielding $\mathbb{Z}/2\mathbb{Z}$ (or exact invariant verified against `ANOMALY_DOSSIER_WAVE6D.md`!).
4. Prove universal consequences (`∀` over arbitrary `SkewBrace` structures, commutator quotient / involutivity obstruction) so the theorem suite is genuinely structural, NOT just finite enumeration.

## Hard Verification Gates
- `import Init` only (or zero imports). ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`.
- Wrap EVERY `lean` / `leanchecker` call in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --pool lean --wait-seconds 300 --exec ...`
- NEVER invoke `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug!).
- Must pass `lean -DwarningAsError=true` AND `leanchecker --fresh` (`rc=0`, 0B stderr) AND `#print axioms` std-only (`propext`, `Classical.choice`, `Quot.sound`).
- Companion `verify_skew_brace_torsion.py`: exact `int`/`Fraction` oracle, ZERO bare `assert`s, R4 3/3 bit-identical (`-I -B`, `-I -O -B`, `-I -B -W error`).
- ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Swarm`, `EXP-*`), ZERO vendor/model names, ZERO em dashes.

Coordinate with `@lean-auditor-w6y` and post `[done]`.
