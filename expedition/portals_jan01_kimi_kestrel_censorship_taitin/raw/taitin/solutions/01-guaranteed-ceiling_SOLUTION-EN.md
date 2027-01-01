# Solution 01 — A guaranteed ceiling before counting

**Ali Sheikh — co-authored Humanity**

## The solution

For subset-sum with weights w and any target t, S(t) ≤ 2ⁿ·I(w), where I(w)=∫∏|cos(πθwᵢ)|dθ over θ∈[-1/2,1/2]. The bound holds for every target and is computed from the weights alone, with no subset enumerated.

## The bridge

Fourier: S(t)/2ⁿ is a Fourier coefficient of a function whose modulus integrates to I(w); a coefficient never exceeds the integral of the modulus. The counting question is bridged to harmonic analysis, where the guarantee is a theorem in exact arithmetic.

## Check it

0 breaks in 1,380 rows (276 cases, random W∈{10,100,1000} and 11 adversarial families); median ceiling/actual 1.186 at centre+planted targets, 1.022 at the centre outside the geometric family. The nearer moments ceiling broke 167 times — closeness is not a guarantee. Code and results in `verification/`.

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
