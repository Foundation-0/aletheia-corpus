# Staged Public Tracker Draft — `Foundation-0/incentre-lattices#103` (`IncentreCWCBridge.lean`)

> **HOLD / PRIVACY GATE:** Do NOT post to public `Foundation-0/incentre-lattices#103` until `studies/f0-pure-math-frontier/strike3_incentre_cwc/` clears independent blinded audit (`0 P0 | 0 P1`).

---

## Draft Comment for `Foundation-0/incentre-lattices#103` (Post-Blinded-Audit Only)

Bridging `SilverPolytope`'s ordered ring $\mathbb{Z}[\sqrt{2}]$ directly to constant-weight spherical codes $A(24, 8, 6)$ in a standalone Pure-`Init` Lean 4.36.0 module (`IncentreCWCBridge.lean`, `243/243` public theorems, literal empty axiom footprint `[]`, `leanchecker --fresh` passing, zero Mathlib):

- **Exact $\mathbb{Z}[\sqrt{2}]$ shell transfer and packing clearance:** proves constructive 2-adic irrationality of $\sqrt{2}$, ring ordering, and norm-shell scaling for binary and signed constant-weight vectors in $\mathbb{Z}[\sqrt{2}]^n$. For $A(24, 8, 6)$ embedded at the incentre radius scale $r = \sqrt{2} - 1$, codewords lie on squared norm shell $6(3 - 2\sqrt{2}) = 18 - 12\sqrt{2}$ with minimum squared Euclidean separation $8(3 - 2\sqrt{2}) = 24 - 16\sqrt{2}$ (values in $\{8, 10, 12\}$ binary and $\{8, 10, 12, 14, 16, 24\}$ even-sign, not uniform $8$), so balls of radius equal to the truncated-cube edge $c = 2 - \sqrt{2}$ satisfy exact non-overlap clearance $4 c^2 = 8 r^2 \le d^2_{\mathbb{Z}[\sqrt{2}]}$.
- **Sharp single-coordinate obstruction and unique cyclic degree-23 closure:** proves that any valid $(23, 8, 5)$ link has size at most $23$, attains $23$ via the cyclic difference packing $\{0, 1, 3, 8, 14\} \pmod{23}$ (unique up to $\mathrm{AGL}(1, 23)$, giving a local $d_0 = 18$ link realization that explains why per-coordinate degree counting alone stalls at $23 + 69 = 92$), and closes that unique cyclic link via a 19-orbit integer triple-duality certificate (`D = 1000`, `23 * 2608 = 59984 < 60000`), proving $|C_0| \le 59$ and hence $|C| \le 82 \le 88$. Extending $|C_0| \le 65$ across non-cyclic $(23, 8, 5)$ packings of size $23$ remains the open barrier to unconditional $A(24, 8, 6) \le 88$.
