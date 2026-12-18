### $abc$-Driven Erdős Closures & Upstream Pull Requests (`2026-12-18`)

All six powerful-number and consecutive-block reductions below are formalised with `0` `sorry` in Lean `v4.36.0` (and Lean `v4.34.1` where ported to `formal-conjectures`) and kernel-verified (`25/25` modules passing `leanchecker v4.36.0`, `RC=0`).

| Problem | Proved Results | Live PRs / Files |
|---|---|---|
| **Erdős #936** | Finiteness of powerful values for all four families $2^n + 1$, $2^n - 1$, $n! + 1$, $n! - 1$ (conditional on $abc$ + unconditional via `lsernau/abc-lean`) | `Foundation-0/math0#190` (`Erdos936FromAbc.lean`, `Erdos936Unconditional.lean`), `google-deepmind/formal-conjectures#10793` (all CI green), `facebookresearch/atlas-lean#59229` |
| **Erdős #977** | Unboundedness of largest prime factor of $n! + 1$ relative to $n$ from $abc$ | `Foundation-0/math0#190` (`Erdos977FromAbc.lean`), `facebookresearch/atlas-lean#59229` |
| **Erdős #364** | Finiteness of three consecutive powerful numbers from $abc$ via $(n-1)(n+1)+1 = n^2$ | `Foundation-0/math0#190` (`Erdos364FromAbc.lean`), `facebookresearch/atlas-lean#59229` |
| **Erdős #367** | $2 + o(1)$ upper bound on powerful parts of consecutive blocks from $abc$ + unconditional part ii | `Foundation-0/math0#190` (`Erdos367FromAbc.lean`), `facebookresearch/atlas-lean#59231` |
| **Erdős #935** | Consecutive-block powerful-part bounds from $abc$ + unconditional part ii and $\ell = 2$ | `Foundation-0/math0#190` (`Erdos935FromAbc.lean`), `facebookresearch/atlas-lean#59231` |
| **Erdős #393** | Finiteness of bounded-width factorial representations $n! = a_1 \cdots a_m$ from $abc$ | `Foundation-0/math0#190` (`Erdos393FromAbc.lean`), `facebookresearch/atlas-lean#59231` |

#### Companion Classical Diophantine Closures & Sharpened $abc$ Engine
- **Explicit $abc$ & FLT sharpening:** `lsernau/abc-lean#1` ($\exp(2^{2^{12n+89}}) \to \exp(2^{2^{\lfloor 23n/2 \rfloor + 84}})$, FLT $n > 2^{2^{84}} + 6$, uniform number-field $12n + 82$).
- **Fermat–Catalan from $abc$:** `google-deepmind/formal-conjectures#10794` (all CI green), `facebookresearch/atlas-lean#59233`, `Foundation-0/math0#190`.
- **Beal finiteness from $abc$ + `fermatLastTheoremThree`:** `google-deepmind/formal-conjectures#10795`, `facebookresearch/atlas-lean#59233`, `Foundation-0/math0#190`.
