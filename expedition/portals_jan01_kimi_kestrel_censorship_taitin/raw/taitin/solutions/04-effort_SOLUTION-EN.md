# Solution 04 — Search effort, computed before running

**Ali Sheikh — co-authored Humanity**

## The solution

Subset-sum DP effort — distinct sums visited up to the target — is predicted from the weights: expected effort = Σ(1−exp(−λ(s))) over sums s up to the target, λ(s) from Solution 02.

## The bridge

Each sum s is visited with probability 1−exp(−λ(s)): occupancy. The same λ that counts solutions prices the search that finds them; saturation e/(T+1) crosses 0.4 between c=0.1 (0.557) and c=1 (0.285), so the effort transition sits at the door.

## Check it

360 cases: median effort/expected per cell 0.9959–1.0036, pooled 1.0004. At c≥3 effort sits on the 2^(n−1) scale of distinct possible sums.

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
