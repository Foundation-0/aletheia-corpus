# Solution 03 — The distribution of the count at the door

**Ali Sheikh — co-authored Humanity**

## The solution

Subset-sum at the door, W=c·2ⁿ/√n, c∈{0.03,0.1,0.3}, n∈{20,24,28,32}, planted key: S=1+X with X Poisson of mean λ, λ from Solution 02. Total mean 1+λ; the key's share is exactly 1.

## The bridge

Where the normal form stops, the count itself becomes the random object: one planted solution plus a Poisson number of others. The bridge is Solution 02's λ carried into the small-count regime.

## Check it

Pooled n≥24: KS 0.0145, 0.0267, 0.0200 against bound 0.055; P(S=1) within 0.0068; dispersion 0.9109–1.0511 around the Poisson value 1. The alternative λ−1 fails on the same numbers (KS up to 0.1747). Exact meet-in-the-middle counting, 500 cases per cell.

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
