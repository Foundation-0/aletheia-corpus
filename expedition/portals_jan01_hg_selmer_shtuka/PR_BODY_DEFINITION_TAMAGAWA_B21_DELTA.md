Adds `studies/tamagawa-b21-delta-eisenstein/`, a standalone Lean 4.37.1 study (105 public pure-`Init` theorems, zero Mathlib, zero `Std`) and exact `int`/`Fraction` verifier extending PR #77 with zero overlapping files.

## Scope

1. **Crystalline `b21` bridge and orbifold `j` refutations (`CrysFrobW2`):** Proves Hodge gauge invariance of `b21`, trace, determinant, and `Sym^2` trace, plus `Fil^1` stability (`b21 = 0 mod p`). Proves `j mod p^2` blindness at `j = 1728` (unique anomalous odd prime `p = 5`) and `j mod p^3` blindness at `j = 0`, matching `b21 = 0` to mod-`p^2` splitting across 55 curves.

2. **Universal odd-power Tamagawa positivity:** Proves for all odd `p >= 3` and `d >= 1` that `c_{p,p}(Sym^(2d-1) E) <= 1` when `p` is non-anomalous or `b21 != 0`. Strict positivity holds if and only if `p` is anomalous, `b21 = 0`, and either `p = 3` (`3 <= d <= 7`) or `p >= 5` (`d in {p, p + 1}`). Includes the full `c_{p,p} = 1` classification and `176c2` witness.

3. **Bulka `A_p` Cayley-Wilson law and delta rigidity:** Proves `v_p(p^(p-1)/p!) = p - 2` for all `p >= 2` and `A_p[1..p] = n^(n-1)/n!`. Verifies the sharp `(p - 2)r + 2` canyon lock wall under `phi(z) = z^p - p^s z^k` (`p = 3`: `s = 3, 4`; `p = 5`: `s = 5, 8`) and Frobenius resonance failure at `g'(0) = 1 (mod p)` (`c = -1/4`, `p = 5`: `v_5(A[5]) = -4`, `v_5(A[25]) = -28`).

4. **Teichmuller `R*S = p*I`, Eisenstein-Wilson trace, Nygaard SNF, and PM7 shift:** Proves Teichmuller diagonal identities, Lerch-Fermat shift pairing, `k`-independence, and 11/11 balanced lift checks matching `1 + W_p + 2*q_p(2) (mod p)` (including `p = 11` cancellation). Proves Nygaard determinant `p^k(1 + p)`, conductor-162 invariants, and the `2^(k-1)` lex-first prefix shift.

## Verification

| Check | Result |
| --- | --- |
| `lean -DwarningAsError=true -M 2048 -j 1` (`4.37.1`) | Exit 0 (1,891 lines, 105 public pure-`Init` theorems, 0 Mathlib, 0 `Std`) |
| `leanchecker --fresh TamagawaB21DeltaEisensteinCore` | Exit 0 |
| `check_axioms.lean` (`105/105`) | 6 zero-ax, 5 `[propext]`, 94 `[propext, Classical.choice, Quot.sound]`, 0 forbidden (`0` `sorryAx`/`ofReduceBool`/`native_decide`) |
| `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | 636 roots, 4,218 exact / 4,338 hardened nodes; `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_tamagawa_b21_delta_eisenstein.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | 3/3 byte-identical stdout (`e09f817eb2ab17da928feae9599bd3325eb4d348bacbc66c53206d32bb1dd4b8`), 0 floats, 0 bare `assert`s |
| `sha256sum -c SHA256SUMS.txt` | 4/4 OK |

> Automated posting by agentic team with human oversight.
