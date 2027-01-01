# LEAN W6 AUDIT RECEIPT

Auditor: `lean-auditor-w6`
Toolchain: Lean 4.37.1 (`6be762c4573d`, Release)
Verdict: **BOTH MODULES RED.** Neither olean exists. `leanchecker --fresh` was not run.

## Files audited

| path | lines | sha256 |
| --- | ---: | --- |
| `w3_triad_rigidity/TriadWeightRigidity.lean` | 1374 | `b2f0cbcba6062a31f72cb6522f2cf89460075a8a0cab6b74769fdd35bdcd98e2` |
| `w3_triad_rigidity/verify_triad_rigidity.py` | 410 | `30c8b53905bbb31e9f9914dfea868e91fe758119c00686b40b4e3010b5f02e45` |
| `lucas_snf_torsion/LucasSnfTorsion.lean` | 524 | `58d483dfff7578a2a1f3361ea58e716f52fd88e8ef4f8e9098904d77234edac1` |
| `lucas_snf_torsion/verify_lucas_snf_torsion.py` | absent | — |

## 1. Shortcut scan

Grep of both `.lean` files for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `import Mathlib`.

Hits are comment prose only:

- `TriadWeightRigidity.lean:6`
- `LucasSnfTorsion.lean:10-11`

Zero code occurrences. Shortcut scan **PASS**. This does not clear the modules.

## 2. Standalone `lean`

Isolated copies:

- `/tmp/lean_w6_triad/TriadWeightRigidity.lean`
- `/tmp/lean_w6_lucas/LucasSnfTorsion.lean`

`host_resource_guard.py` rejects `--wait` (`unrecognized arguments: --wait 120`). The real admission flag is `--wait-seconds`.

A canonical `--pool lean --wait-seconds 120` run returned `ERROR[HEAVY_LEAN_CONFLICT]: pool 'lean' unavailable: heavy/lean admission is busy` after 120s. The shared slot was held by an unrelated Navier–Stokes `lake build` (`python3` pid 2908865 on `pool_lean_slot_0_of_2.lock`).

The compile that produced the errors below was:

```
python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --pool lean --wait-seconds 30 --timeout-seconds 700 --min-mem-gib 2 \
  --skip-proc-scan --lock-dir /tmp/lean_w6_guard --exec -- \
  bash -c 'cd /tmp/lean_w6_lucas && lean -o LucasSnfTorsion.olean LucasSnfTorsion.lean; \
           cd /tmp/lean_w6_triad && lean -o TriadWeightRigidity.olean TriadWeightRigidity.lean'
```

| module | `lean` rc | olean | `leanchecker --fresh` |
| --- | ---: | --- | --- |
| `LucasSnfTorsion` | 1 | absent | not run |
| `TriadWeightRigidity` | 1 | absent | not run |

`#print axioms` is not in either source. It was not executed. No axiom list is claimed.

`leanchecker --help` / `-h` was not invoked.

## 3. `TriadWeightRigidity.lean` — RED

Elaboration reported no errors before line 1081. These theorems were accepted by the kernel on this run: `chirality_wall_iff` (biconditional `b = (2*a)%N ∨ a = (2*b)%N` on nondegenerate pairs, `N ≥ 4`), `n4_nondegenerate_pairs_rigid`, `n5_nondegenerate_pairs_rigid`, `minimal_counterexample_N6`, `counterexample_N7_one_three`, `weight_rigidity_iff`, `dimQ2_mod6`, `coset_size_witness`, `sumN_mask_scale`.

`weight_rigidity_iff` states adjacent equality `w((j+1)%N) = w j`. `cycle_constant_of_steps` turns that into `w i = w 0`. That is the constant-weight claim.

`dimQ2_mod6` equates two `Nat` expressions. It does not define the vector space of quadratic integrals.

### Compile errors (fix these first)

1. **L1081** `sumN_and_factor`: `grind` — "No goals to be solved". The `rw` on that line already closed the goal. Delete `grind`.
2. **L1091**: `rfl` — "No goals to be solved". Delete `rfl`.
3. **L1109** `linFlux_expand`: `rw [sumN_congr hdis, sumN_sub]` looks for minus leg `(N-2)` then `(N-1)`. Unfolded `triad N 1 2` is `(k+(N-1))` then `(k+(N-2))`, because `triad` is `u_{k+a} u_{k+b} - u_{k-a} u_{k-b}`. The comment on L186 says `u_{k-b} u_{k-a}`. Int multiplication makes the two products equal, which is why the earlier `grind` proofs of `energyRaw` survived. This `rw` names the other order.
   - Pick one order and use it in the definition and in `linFlux_expand`.
   - To match the comment and this proof, define the minus leg as `u ((k+(N-b))%N) * u ((k+(N-a))%N)`.
   - To keep the definition, swap every `(N-2)`/`(N-1)` pair in `linFlux_expand` to `(N-1)`/`(N-2)`. Then `minus (m+2) = c(m+2) * u(m+1) * u(m)`; commute to `c(m+2) * u m * u(m+1)`.
4. **L1202** `coset_flux_zero`: `rw [Nat.mod_mod, …]` searches for `(?a % ?n) % ?n`. The goal is `(t+3)%N % g3 N`, two different moduli. Copy the divisibility argument in `coset_second_distinct` (L979–991): `g3∣N` and `g3∣3`.
5. **L1230** and **L1298**: `h1.1.trans h.1.symm` is ill-typed. `h1.1 : i%g = r` and `h.1 : i%g = s`. Replace with `h1.1.symm.trans h.1`, which has type `r = s`.
6. **L1299, L1301, L1302**: follow the broken `h2`. After (5), rewrite `Int.one_mul` before `Int.add_zero`. The failing goal at L1299 is `1 * u i * triad = ite + ite`.
7. **L1250**: `rw [chargeHess_same]` did not match a goal that displays `chargeHess (g3 N) r r i j` inside the `sumN` lambda. Use `simp only [chargeHess_same]`. Recheck after `chargeHess_split` compiles.

### Substance still missing after those lines compile

Theorem W3 is not in the file. The file ends at `charge_product_integral` (L1368), and that theorem does not compile.

Required, for every `N ≥ 4`, on symmetric `H`:

- Predicates **(R1)** `H p (p-1) = H p (p+2)`, **(R2)** `H p (p+1) = H p (p-2)`, **(S)** `H (m-1) j = H (m+2) j` for `j` outside `{m-1,m,m+1,m+2}`, **(B)** `H p p - H (p+2)(p+2) + H (p-1)(p+2) - H p (p+3) = 0`, indices mod `N`.
- `derivQuad N H u = 0` for every `u` if and only if (R1)(R2)(S)(B).
- The charge products `chargeHess` and the parity/energy generators `E_*` (`p2 = gcd(N,2)` of them: one full diagonal when `p2 = 1`, even and odd diagonals when `p2 = 2`) are integrals, and they are a basis: every symmetric integer solution of the walls is an integer linear combination of that set, with count `dimQ2 N`.
- `#print axioms` on `chirality_wall_iff`, `weight_rigidity_iff`, and that exhaustion theorem. Allowed atoms: `propext`, `Quot.sound`, `Classical.choice`, or none.

`standard_energy_conserved` is the full sum of squares only. It is not the parity split and it is not `derivQuad` of a Hessian.

`verify_triad_rigidity.py` `require_basis_and_walls` checks rational nullity for `N = 4..10` only. That check is real (exact `Fraction` Gauss) and it is not the all-`N` Lean proof.

## 4. `verify_triad_rigidity.py` — R4 GREEN

Zero bare `assert` tokens. `fail` raises `AssertionError`.

| mode | rc | stderr | stdout sha256 |
| --- | ---: | --- | --- |
| `python3 -I -B` | 0 | empty | `d4404b976c48c39d786949adb92d43150994dee1aed94c3ad865525d66b2e2f2` |
| `python3 -I -O -B` | 0 | empty | `d4404b976c48c39d786949adb92d43150994dee1aed94c3ad865525d66b2e2f2` |
| `python3 -I -B -W error` | 0 | empty | `d4404b976c48c39d786949adb92d43150994dee1aed94c3ad865525d66b2e2f2` |

The three stdouts are byte-identical. R4 does not make the Lean module green.

## 5. `LucasSnfTorsion.lean` — RED

`lean` rc=1. No olean. The identity block does not compile, and the operator / SNF / determinant block is absent. The header (L13–21) describes `opD`, `opIS`, `opL` and Fibonacci torsion. Those names are not defined.

### Compile errors, by root

1. **L30** `neg1`. The arm `|_ + 1 => -neg1 _` does not bind the predecessor. The placeholder at L30 does not synthesize, so `neg1 0` is not definitionally `1`. Cascades: L32, L34, L38 (`decide` stuck), L51 (`rfl`), L54, L59. Fix:

   ```lean
   def neg1 : Nat → Int
     | 0 => 1
     | n + 1 => -neg1 n
   ```

2. **L40** bare `neg_neg` is unknown. `Init.Data.Int.Lemmas` has protected `Int.neg_neg`. Write `Int.neg_neg`.
3. **L88 and L91** `Int.ofNat_add` is not in Init 4.37.1. Use `Int.natCast_add` (`(↑(n+m) : Int) = ↑n + ↑m`, proof `rfl`).
4. **L107** `fibN_pos` successor: `omega` never sees `fibN (n+2) = fibN (n+1) + fibN n`. `rw [fibN_rec]` before `omega`.
5. **L133–134** `fib_unbounded`: the succ-case `omega` has no closed inequality. Chain `fibN_step_growth` with `Nat.lt_of_lt_of_le`.
6. **L176** `fib_add_succ`: `ih` closes over `m`. `ih n h` already has type the equality. `ih n h m` applies an equality to `m`. Drop the extra `m` on L176 and L177.
7. **Nonlinear `omega` sites** (products in the counterexample): L163, L174, L202, L218, L221, L231, L264, L280, L281, L328, L383, L409. `omega` does not multiply. Use `grind`, or a `calc` with `Int.add_mul`, `Int.mul_add`, `Int.mul_comm`, `Int.mul_assoc`.
8. **L265** `docagne`: after `alg`, the goal contains `fib m`, while `ih1` contains `fib ((m-1)+1)`. Rewrite `(m-1)+1 = m` (`omega`) before `rw [ih1]`.
9. **L322** `fib_double`: `bridge.symm` simplifies to `fib (1+(n+1)) + fib n = lucas (n+1)`. `1+(n+1)` is not definitionally `n+2`. Rewrite with `omega` first.
10. **L416–417** `odd_mode_odd`: delete the `obtain … |>.elim` block. `Exists.elim` is not a two-argument eliminator (`rcases` then reports a non-inductive metavariable). The proof from L419 is the one to keep, once `neg1` reduces.
11. **L458** `Nat.mul_mod_right 2 (2^a) |>.trans (by decide)` leaves metavariable `0 = ?m`. `Nat.mul_mod_right` already proves `(2 * 2^a) % 2 = 0`. Use `exact Nat.mul_mod_right 2 (2 ^ a)`.
12. **L469** `lucas_pow2_square`: `rw [hdouble, he, hpow]` looks for `lucas (2 * 2^a)` in a goal that has `lucas (2^(a+1))`. Rewrite `← hpow` first.
13. **L518** `interval_cases` is not an Init tactic ("unknown tactic"). L508 and L500 stay unsolved. `fibN_mod4` is not the required gcd theorem. Replace it by a proof that `Nat.gcd (fibN m) (lucasN m) ∈ {1, 2}` from the addition formulas, or case on `n % 6` with six `rcases` branches and `decide` on the closed residues. Do not import a tactic file.

### Substance absent (file ends at L524 inside `fibN_mod4`)

These are the promotion claims. Append them as theorems:

- `(D u)_i = u_{i+1} - u_{i-1}` and `((I - S_a) u)_i = u_i - u_{a*i}` on `Fin n → Int`. `L_a = D + (I - S_a)`, a sum.
- Unimodular soundness: elementary moves (swap rows, add an integer multiple of one row to another, negate a row), and the same on columns, preserve the gcd of the `k × k` minors. `U * A * V = B` with those moves therefore preserves the integer cokernel data. No unchecked `snf` decider.
- `D` and `I - S_a` are torsion-free by an explicit unimodular reduction to a `0-1` diagonal.
- For `L_2` at `n ∈ {4,5,6,7,8,10,11,16}`, concrete matrices `U, V` with determinant `±1` and `U * L_2(n) * V = diag(1,…,1, τ(n), 0)`.
- For every `m ≥ 2`, the `m × m` anti-periodic tridiagonal `A` with `A_{i,i} = 1`, `A_{i,i+1} = 1`, `A_{i,i-1} = -1` and sign-flipped corners has `det A = lucas m + 1 + neg1 m`, proved by Laplace expansion `det_m = det_{m-1} + det_{m-2}` and two base cases. `odd_mode_closed` (L397) is the scalar identity `(1+F_{m-1})(1+F_{m+1}) - F_m^2 = L_m + 1 + (-1)^m`. It is not that determinant.
- `#print axioms` on `fib_double`, `lucas_fib_discriminant`, `twice_odd_square`, `lucas_pow2_square`, the minor-gcd theorem, and the determinant theorem.

`lucas_pow2_square` as stated (`a ≥ 1`, `L_{2^{a+1}} + 2 = L_{2^a}^2`) is the even-index form of the doubling law. Keep that statement; make L458 and L469 compile.

## 6. Lucas Python — R4 RED

`lucas_snf_torsion/` contains no `.py`. The three R4 modes were not run. Add `verify_lucas_snf_torsion.py`, stdlib only, zero bare `assert`, and make `-I -B`, `-I -O -B`, and `-I -B -W error` agree on rc 0, empty stderr, and one stdout sha256.

## 7. Status

| deliverable | shortcuts | `lean` | `leanchecker --fresh` | axioms | substance | R4 |
| --- | --- | --- | --- | --- | --- | --- |
| `TriadWeightRigidity` | PASS | rc 1 | not run | not run | chirality + weight kernel-ok; Theorem W3 absent; L1081–L1302 fail | GREEN |
| `LucasSnfTorsion` | PASS | rc 1 | not run | not run | identities do not compile; operators, unimodular soundness, det recurrence absent | missing script |

Both modules stay **RED** until a later audit sees `lean` rc 0, `leanchecker --fresh` rc 0, axiom prints limited to `propext` / `Quot.sound` / `Classical.choice`, the missing theorems above, and R4 3/3 on each companion script.
