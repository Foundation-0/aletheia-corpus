### Prior-art correction & scope update

Before submitting upstream, a full prior-art check turned up an earlier Lean proof of the full Axenovich–Clemen rainbow cliques conjecture (all $q \ge 4$) by **Kenta Kitamura (`KitaKen1`)**, published on **2026-09-15**:

- Repo: `https://github.com/KitaKen1/erdos-811-lean` (`08db498`, Lean/Mathlib 4.27.0, AI-assisted)
- Tracked on `erdosproblems.com` thread 811 (`#post-9045`), `google-deepmind/formal-conjectures#956`, and `plasma-ai/erdos` (`wiki/problems/ramsey_theory/E0811/claims/2026_09_15_kitamura.md`, currently marked claimed / unreviewed).

Accordingly, the priority phrasing in the original PR description ("closes every remaining case", "first written proof covering $q = 6, 7$", "first balanced 10-colouring of $K_{21}$") is retracted. What this PR honestly contributes is a **second, independent Lean 4.36.0 formalization** via a different construction (two-layer cyclic sum colouring + trig-free polynomial SOS Fourier obstruction + Pure-`Init` kernel MRV certificates for $K_4, K_5, K_8, K_9$, 143 Lean results, zero `sorry`), which also serves as an independent check on Kitamura's claim.
