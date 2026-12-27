# Round 2 Lean proofs and independent checks
Lean and Mathlib v4.33.1. The build passed with warnings treated as errors. [Exact axiom output](lean4/AXIOM_AUDIT.txt) covers all 17 public theorems.
Each `#print axioms` returned `[propext, Classical.choice, Quot.sound]` except `BinaryCertificate.checks`, which returned `[propext, Quot.sound]`.
## Continuants in Mathoverflow487169
Let c be integral, N>0, a₀=0, a₁=1, aᵢ₊₁=ci aᵢ+aᵢ₋₁ for i≥1 modulo N. Let A,E be the least positive periods of aᵢ,a₂ᵢ. Put L=N/gcd(N,|c|), D=4 for even c and 8 otherwise.
- `integer_slope` gives E=L/2 if D divides L and L otherwise. A=L if L is even and D divides L, or if L is odd and (a_L,a_{L+1})=(0,1). Otherwise A=2L.
- For c=1, `mathoverflow_487169` gives A∈{N,2N}. `even_period` gives E=N/2 if 8 divides N and N otherwise. `mathoverflow_487169.variants.even_indices` gives E=N for odd N.
- For c=1 and 8 dividing N, `full_period_of_eight_dvd` gives period N of aᵢ and `even_indices_dvd_half_of_eight_dvd` gives period N/2 of a₂ᵢ.
## FranelValuations
Write Fₙ(r)=Σₖ₌₀ⁿ C(n,k)ʳ, Bᵢ=(−1)ⁱ C(n,i). Indices and exponents are natural numbers.
- `F_one` gives Fₙ(1)=2ⁿ. `alt_prefix` gives Σᵢ₌₀ᵏ Bᵢ=(−1)ᵏ C(n−1,k) for k<n. `alt_full` gives Σᵢ₌₀ⁿ Bᵢ=0 for n>0.
- `alt_tail` gives Σᵢ₌ₖⁿ Bᵢ=(−1)ᵏ C(n−1,k−1) for 1≤k≤n.
- `odd_prime` gives νₚ(Fₙ(r))=q+νₚ(r−1) for odd prime p, q≥1, n=p^q−1 and even r≥2.
- For n=2^q−1, 2≤q≤20, `binary_difference` gives ν₂(|Fₙ(2u+1)−Fₙ(2v+1)|)=3q−2+ν₂(|u−v|) for u≠v.
- For the same widths and m≥1, `binary_resonance` gives ν₂(Fₙ(2^m+1))=min(n,3q+m−3), except at m=2^q+2−3q where it is n+2.
- `binary_stable` gives ν₂(Fₙ(2^m+1))=n for every q≥2, n=2^q−1 and m≥n−1. The full transition above q=20 remains open here.
- `BinaryCertificate.checks` verifies the packed half-row digits dⱼ for 5≤q≤20. With H=2^(3q−2), 2d₁≡H mod 8H, 2d₂≡12H mod 16H and 8H·2^⌊log₂j⌋ divides 2dⱼ for 3≤j≤22. FranelValuations proves 2dⱼ≡Σₖ C(n,k)(C(n,k)²−1)ʲ mod 2^68.
## PolygonalScreening
For Pⱼ(x)=x+(j−2)x(x−1)/2, consider sums Pₘ(z)+Pⱼ(x)+Pₖ(y), z integral, x,y nonnegative integers. A test set U⊆[0,B] must force representation of [0,B] whenever all of U is represented, for each fixed 3≤j≤k without cutoff.
- `optimum_5` gives min |U|=40 for (m,B)=(5,923). `optimum_7` gives 25 for (7,1722). Disjoint gaps certify both lower bounds. Universality remains open.
## Round 2 Python oracles
- `ROUND2_ORACLE_OK` covered 7,652 slope/modulus pairs, 539,618 reflection steps, 2,112 defects, 249 odd-prime cases, 1,680 binary differences, 36 jump cases, 8 moment rows (q=5…12) and 3 boundary rows (q=2…4).
- The two polygonal screens checked 7,348 and 13,740 pairs, with 67 and 52 survivors and gap unions of sizes 61 and 72.
- `ROUND2_LAVER_OK` covered widths 1…6, 299,592 triples per law, 90 maximal masks, 83 cover partitions, 56 intervals and 225 larger cover cases. These are finite Python checks only.
Both programs produced identical bytes across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, with empty stderr.
## Reproduction from deliverable/
The included cache is reusable locally. On a clean copy set MATHLIB_PACKAGES to a matching prebuilt .lake/packages directory. Lake 5.0 uses LEAN_NUM_THREADS here and rejects -j.
```bash
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=4
bash round2/parity.sh
bash lean4/verify.sh
sha256sum -c SHA256SUMS
```
The verifier checks dependencies without rebuilding, runs `lake --wfail build`, compares `lake env lean --stdin < PrintAxioms.in` with the audit and runs `lake env "$HOME/.local/bin/leanchecker" --fresh "$module"` for every module.
