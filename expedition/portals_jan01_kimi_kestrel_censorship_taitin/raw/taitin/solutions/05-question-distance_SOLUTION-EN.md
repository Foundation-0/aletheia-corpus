# Solution 05 — How far a second question is from the first

**Ali Sheikh — co-authored Humanity**

## The solution

Failure rows of one question convert to answers of a second at a rate set by the second question's distance from the exact inverse: conversion 1.000, 0.921, 0.443, 0.007 at distances d0–d3 (subset-sum archive, n∈{12,16,20}, W∈{50,500}).

## The bridge

Distance is counted in conditions the record does not entail. At d2 the rate is predicted by the joint probability P(size≤k and contains the first element), not by multiplying the two probabilities — the two conditions speak about the same size, so independence is the error.

## Check it

Joint prediction error 0.000403 against the product's +0.018625 on the same run; conversion falls with distance in every cell. δ at d2 is 0.556823 beside censored_fraction 0.664014.

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
