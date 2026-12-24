## Summary

Adds the pure-`Init` Lean 4.36.0 formalisation and float-free rational oracle for the Lorentzian causal-reconstruction saturation theorem under `studies/lorentzian-causal-reconstruction/`.

For finite calibrated Minkowski configurations in $\mathbb{R}^{1+d}$ with known spatial coordinates $p_i$, known positive absolute times $h_i > 0$, unknown time-orientation bits $s_i \in \{0, 1\}$, and one trusted reference bit $s_r = 1$, measuring a mixed multigraph $G = R \cup M$ of directed causal comparisons and squared intervals together with $k$ independently corruptible copies of the target interval $M_{uv}$ yields the sharp separation law:

$$\Delta(k) = \min\{A + k,\; B\}.$$

Here $A$ is the ordinary binary $u$–$v$ min-cut of $G$ (with $x_r = 0$) and $B$ is the anchored three-colour cut ($c_r = 0$, $\{c_u, c_v\} = \{+, -\}$) weighting directed edges by $[c_i \ne c_j]$ and interval edges by $[[c_i \ne 0] \ne [c_j \ne 0]]$. Additional target intervals push single-endpoint flips linearly to $A + k$ while leaving simultaneous sign reversal on $(u, v)$ invisible, locking separation at $B$. Combined with the exact error-and-erasure channel criterion $H_G(s, t) \le a + b + z$, recovery under $e$ substitutions and $z$ erasures is feasible for finite $k$ if and only if $B > 2e + z$, with exact minimum redundancy $k_{\min} = \max\{0,\; 2e + z + 1 - A\}$. At any fixed orientation $s$, the distance to the nearest conflicting configuration still reduces via $2[x_i \lor x_j] = [x_i \ne x_j] + x_i + x_j$ to at most two ordinary binary min-cuts, whereas under a trusted opposite-sign target promise comparison-only graphs already realise arbitrary three-terminal multiway cuts in $1+1$ dimensions.

## Files

* `studies/lorentzian-causal-reconstruction/LorentzianCausalReconstruction.lean` — pure-`Init` Lean 4.36.0 formalisation (130 declarations, 16 public theorems covering geometric normalisation, exact error-and-erasure channel, pointwise weighted-cut reduction, uniform saturation, and minimum redundancy).
* `studies/lorentzian-causal-reconstruction/verify_causal_reconstruction.py` — float-free `Fraction`/`int` oracle verifying 2,187 measurement graphs across $1+1$, $1+2$, and $1+3$ dimensions (139,968 ordered pairs, 10,935 $k$-checks, 448 channel checks), the plateau $(3,4,5,6,6,6)$, and 12 explicit negative controls.
* `studies/lorentzian-causal-reconstruction/README.md`, `lean-toolchain`, `lakefile.toml`, `.gitignore`, `SHA256SUMS`.

## Verification

* **Lean 4.36.0 (`-DwarningAsError=true`):** compiles cleanly with zero Mathlib dependencies, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
* **Standalone kernel check:** `leanchecker -v LorentzianCausalReconstruction` and `leanchecker --fresh -v LorentzianCausalReconstruction` pass (all 130 declarations replayed cleanly).
* **Axiom audit (`#print axioms`):** every public theorem depends at most on `[propext, Quot.sound]` (zero `Classical.choice`).
* **Python exact oracle:** 0 AST `Assert` nodes; identical exit-0 output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, with all 12 negative controls rejected.
* **Scope note:** Lean's `Causal.cone` uses integer linear distances $d$ (covering rational $d_{ij}$ after denominator clearing), while the Python oracle directly checks squared inequalities $(\tau_i - \tau_j)^2 \ge D_{ij}$ over $\mathbb{Q}$ (including irrational $\sqrt{D_{ij}}$). Publication priority relative to neighbouring distance-geometry, pairwise-cut, and function-correcting-code literature remains unconfirmed.
