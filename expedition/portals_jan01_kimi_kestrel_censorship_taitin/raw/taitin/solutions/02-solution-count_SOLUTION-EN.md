# Solution 02 — The number of solutions, computed from the weights

**Ali Sheikh — co-authored Humanity**

## The solution

Subset-sum, weights uniform 1..W, n≥24, W∈{50,200,1000}, centre and planted targets: the count S is given by the conditional Edgeworth formula below, median error about one part in ten thousand.

## The bridge

μ=Σxᵢ/2, σ²=Σxᵢ²/4, z=(t−μ)/σ, γ₂=−2Σxᵢ⁴/(Σxᵢ²)², and S ≈ 2ⁿ/(σ√(2π))·exp(−z²/2)·(1+γ₂/24·(z⁴−6z²+3)). The bridge is the local limit theorem with weights fixed per case — conditioning on the case, not averaging over cases, is what makes the constant exact. The door law S≈2ⁿ/(W√n) and effort ceiling nW are its coarse form.

## Check it

Median S/S_pred within 0.00015 of 1 at n≥24 for all three W, centre and planted. At the door (W of order 2ⁿ/√n) the count is ~10, and that region is Solution 03.

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
