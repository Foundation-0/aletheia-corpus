# Solution 06 — Information if cheap, deferral if dear — with capacity

**Ali Sheikh — co-authored Humanity**

## The solution

In the river allocation problem (10–40 houses, deterministic grid of 10,368 scenarios), the rule 'buy information if k≤H/4−L, else defer', with H houses, k the information price and L capacity, serves mean 0.876768 against blind 0.807, always-defer 0.867 and the vector ceiling 0.881403.

## The bridge

The guarantee is an acceptance condition, not the ranking number; ranking is by the full outcome vector. The second number that closes the gap is capacity L, not the premium d: d closed 0.54% of the gap, L closed 29.1%, and oracle ceilings declared in advance — (H,k) 1.5%, (k,L) 29.8%, (H,k,L) 38.5% — show the remainder is threshold shape.

## Check it

Zero guarantee violations; the rule beats the best single habit and the switch point moves with H as declared. δ 0.123232 beside censored_fraction 0.095486.

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
