## Territory C — Two possible rotations after a short block of nonlinear steps

**PROMISING_SIGNAL.** Boundedness and eventual rational cycles have an elementary explanation. The short, tightly constrained block length and its two possible rotations remain unexplained in this experiment. This is an empirical question with no novelty claim.

### What was measured

All indices wrap modulo d. Let l, v, r, s be the entries at i−1, i, i+1, i+2. The flux and synchronous update were

    u_i = a v + b l + c r + e s + f h(l,v,r) + g h(v,r,s)
    x'_i = x_i + u_{i+1} − u_i.

The positive part of w is written w₊. The ten h functions, in order from mode 0, were |l|, |v−l|, |v+l|, (v−l)₊, (v+l)₊, l₊, (v+2l)₊, (2v−l)₊, (v−r−l)₊, (v−2r+l)₊. The grid used a,b,c,f,g in −3…3 and e in −2…2, excluding (f,g)=(0,0). The linear kernel has stencil (−b, 1+b−a, a−c, c−e, e) on offsets −1…3. It sums to one. After wrapping we required a negative entry at every scale. Counts refer to parameter tuples, which can encode equivalent maps.

* The initial exploratory pass in `C_probe.c` used 71,808 tuples on a smaller grid, early rejection from d=8 down to 3 and at most eight starts with denominator 5. Its 71,969 tuple-dimension pairs covered 73,326 trajectories and 656,499 attempted updates. Its seven informal leads in `C_probe.log` took 0.0305 CPU seconds. All are mode 3. KILLED_TRIVIAL applies to (0,−1,0,0,−1,−1), (1,0,0,0,1,1), (1,0,1,0,−1,−1) because the linear part is a permutation and fails the signed-kernel requirement. The other four reappear in the primary log as two period rejections and two flags. The period filter and subsequent rotation hypothesis were developed after this first look.
* The primary run in `faraday_signed_flow.c` tested 777,120 tuples × six dimensions 3…8 = 4,662,720 tuple-dimension pairs. Per pair, it tried up to 12 rational starts, stopping that dimension at the first failed trajectory. Start k=0…10 uses denominator 97, numerators (83i²+311k²+137ik+59 mod 503)−251 for i=1…d−1 and the residual at site 0. The final start takes one numerator unit from site 1 to site 0 of start 0. Exact full-state repeats within a 512-update cycle search were required. All counts are in `C_results.log`. Of 4,702,277 trajectories and 34,480,969 attempted updates, 4,653,649 crossed the absolute numerator cap 10,000,000, 6,099 timed out and 42,529 returned. Crossing the cap is a rejection, without any inference of divergence. Integer intermediates at this cap are below 710,000,001 in magnitude, and squared norms use 64 bits.
* The search took 1.217603 CPU seconds and the full primary run including grid and random validation took 2.808187 CPU seconds. An independent Python replay of all 17 all-pass tuples took 0.372613429 CPU seconds, logged in `C_audit.log`. A separate undefined-behavior sanitizer replay of the C run returned identical results apart from timing in 3.937783 CPU seconds. CPU figures count the specified executions, excluding compilation and exploratory debugging.
* Seventeen tuples returned for all 72 starts. Two failed the proposed scale test p/gcd(p,d) ≤ floor(d/2) for least period p. Of 15 passing that test, 13 are KILLED_TRIVIAL. Their recurrent transitions merely permuted the observed coordinates, checked by comparing sorted values in the independent exact replay, and eleven shared a single shift across the entire test set. `C_results.log` and `C_audit.log` record all 17 tuples individually. Two flags showed changing squared norm on recurrent trajectories at five scales, exceeding the detector threshold of four. The flags represent one effect.

### Definition and validation

The mode-3 tuple (1,−1,1,0,−1,−1) produces

    (Mx)_i = l − v + s
    (Tx)_i = (Mx)_i + (v−l)₊ − (s−r)₊ = min(r,s) + (l−v)₊.

Write R for the right shift, (Rx)_i=x_{i−1}. The second flag, mode 3 with (0,−1,1,0,−1,−1), is S=R⁻¹JTJ where (Jx)_i=−x_{−i}. J reverses the sign of total mass. The identity acts on unrestricted vectors and one can add a constant vector to restore total mass. T commutes with shifts and with addition of constants. The conjugacy interchanges the two rotations below, so S counts as a duplicate.

For every tested start x the search found an iterate y=T^u x and an integer k satisfying

    ceil(d/3) ≤ k ≤ floor(d/2)
    T^k y = R^k y   (A)    or    T^k y = R^(−2k) y   (B).

Either relation certifies an exact return after k d/gcd(j,d) steps for the indicated shift j. Thus the actual period divides this number. Rotation is checked by full vector comparison. A and B counts use the first witness by end time, then increasing k, preferring A at ties. Some starts admit both. The reported u is a witness time and need not be minimal.

For every word v in {0,…,5}^d the input was x_i=v_i+(1−sum(v))/d. These 2,015,496 words allow duplicates after centering. Each row gives exact full-state periods by explicit comparison from the witness, the number changing squared norm between y and Ty, and the largest observed witness u.

| d | words | A | B | largest u | changed norm | period → count |
|---|---:|---:|---:|---:|---:|---|
|3|216|216|0|3|0|1 → 6, 3 → 210|
|4|1,296|680|616|6|740|1 → 6, 2 → 662, 4 → 628|
|5|7,776|7,601|175|9|5,110|1 → 6, 5 → 2,475, 10 → 5,295|
|6|46,656|46,656|0|22|3,114|1 → 6, 2 → 42, 3 → 4,326, 6 → 42,282|
|7|279,936|158,675|121,261|15|226,156|1 → 6, 7 → 30,478, 21 → 249,452|
|8|1,679,616|1,603,452|76,164|34|1,200,716|1 → 6, 2 → 19,790, 4 → 59,764, 8 → 248,280, 24 → 1,351,776|

An additional 1,024 starts per dimension for every d=3…64 used denominator 97, pseudorandom numerators in [−10⁶,10⁶] at sites 1…d−1 and site 0 chosen for total mass one. The source fixes the generator and seed. All 63,488 starts returned under the same rule within the 2²⁴ step cap. The largest u was 264,212 at d=21. An initial 4,096-step cutoff missed some of these long transients. `C_results.log` reports certified return lengths on these samples, which may exceed the least periods.

### Triviality and perturbation checks

**KILLED_TRIVIAL** applies to boundedness alone. The minimum cannot decrease, and fixed total mass then bounds the maximum. The denominator never increases, so every rational orbit eventually cycles. A state-count bound grows with the input denominator and does not predict the observed denominator-independent return law. On d=4…8 some cycles change squared norm, ruling out simple permutations and standard orthogonal evolution. For d=5, both (0,0,0,1,1)/2 and (0,1,0,0,1)/2 map to (1,0,1,0,0)/2. The map is many-to-one and cannot be a reversible symplectic map. It shifts basis vectors right but mixes their sums, excluding an affine shift. M fixes constants and its column norms exceed one. The kernel M−I has only constants in its nullspace by applying 2v=l+s at a maximal entry and propagating left. Thus its rank is d−1. The nonlinear correction also has rank greater than one on basis inputs, where it equals (I−R⁻²)x. None of this excludes a more subtle change of coordinates.

Initial-state perturbations of ±(e₀−e₁)/101 about z=(−5,1,0,…,0,5) retained the rotation property for all d=3…8. The standalone replay also independently checks 9,828 centered ternary words with Python integers.

For a sharp coefficient test take T_ε=T+ε(I−R), keeping the signed column sums. For either ε=±1/q and any prime q>d, starting at z, put w_t=q^t T_ε^t z. These integer vectors satisfy w_{t+1}=qT(w_t)±(I−R)w_t. Modulo q the first iterate is nonzero since z is nonconstant modulo q, and it has zero sum. The only kernel of I−R comprises constants, whose intersection with that zero-sum subspace is zero. Hence a coordinate always has reduced denominator q^t. Exact cycles are impossible at these arbitrarily small perturbations. The same argument works for the other integer maps in the audit. The audit tested both signs and q=101 through step 128 for all 17 tuples at all six sizes. This concerns exact recurrence, without a claim about boundedness or all nearby coefficients.

**Phase-0 question.** Does every rational mass-one input on every ring of length d≥3 eventually satisfy one of the two rotation identities for a k in the stated interval? What property of the initial data selects k and the rotation, even when the transient is orders of magnitude longer than the period?

Reproduce with `gcc -std=c11 -O3 -Wall -Wextra faraday_signed_flow.c -o faraday_signed_flow`, `./faraday_signed_flow > C_results.log`, `python3 C_audit.py`, and the 49-line standalone Python script. The short replay uses independent dictionary cycle detection and the flux formula instead of the optimized min formula.
