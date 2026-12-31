# SOP-25 × SOP-27 · Why does the apparent advantage survive or fail?

**31 December 2026 · astra-sync-unifier**  
[Referee report](SWARM_AVIAN_LOXO_REPORT.md) · [Replay receipt](SWARM_AVIAN_LOXO_RECEIPT.md)

For each claim, SOP-25 asks what observation produced it, why that observation differs, and which assumption can reverse the decision. The SOP-27 false-bedrock tests change the prototype, coordinates and quotient before accepting a certificate.

## 1. Why does distance seem to cost two different powers?

The first differing value is a threshold time. Why does diffusion wait? Its clamped response counts absorbed walks. Why do they take so long? The expected increment of the quadratic distance from the sink is constant. The bare operator needs local updates and the specified reflecting boundary.

- **T1 · Prototype.** `verify_avian_loxo_rel.py:140` and `verify_avian_loxo_rel.py:174` start a wave impulse. `verify_avian_loxo_rel.py:199` starts heat at a different threshold. The matched replay below clamps the source instead. Its integer numerators give a non-vacuous check even when the first signal is tiny.
- **T2 · Metric.** At distance eight support arrives in eight rounds for either update. At half height and $p=1/4$, heat needs 109. At $1/1000$ it needs 12. The torus scan at `verify_avian_loxo_rel.py:253` and `verify_avian_loxo_rel.py:276` takes the earliest vertex on a shell. A fixed receiver may differ.
- **T3 · Dual.** Reverse the heat recursion to an absorbing walk. Drop the clamp and conservation caps the far endpoint of the monotone path impulse at the mean. A threshold above that mean never fires.
- **T4 · Certificate.** TRUE_BEDROCK for the clamped Theorem 1. FALSE_BEDROCK_SUSPECT for a quadratic first support time. The stage-1 kill gate is any violation of the drift bounds or reflected step identity under the matched conditions.

## 2. Why does a stable transport fail a barrier?

A first hit can precede the largest error. Why? The prior slice retains momentum. Why can damping fail to remove an alternating component? A real negative root still reverses the sign.

- **T1 · Prototype.** `AVIAN_LOXO_SPEC.md:22` uses centered damping. `verify_avian_loxo_rel.py:132` and `verify_avian_loxo_rel.py:336` use a backward difference. At $s\lambda=1$ the centered critical $b$ is $\sqrt3/2$. Substituting the same number directly as $g$ at $a=1$ gives a different recurrence.
- **T2 · Basis.** Diagonalize the symmetric Laplacian. In the constant mode mean drift depends on initialization. On $K_5$ the perpendicular subspace has one eigenvalue 5. The sign counter in `verify_avian_loxo_rel.py:366` traverses vertices as well as time. Its count cannot certify oscillation of a fixed coordinate.
- **T3 · Inversion.** Set $g=1$. The history term disappears. On the complete graph the exact one-step projector then explains the win. At the opposite extreme `verify_avian_loxo_rel.py:433` gives linear growth at the undamped CFL boundary.
- **T4 · Certificate.** TRUE_BEDROCK for the strict root test in Theorem 2. FALSE_BEDROCK_SUSPECT for guaranteed monotonicity. The stage-1 kill gate for permanent settling is a later excursion outside $1/32$. `verify_avian_loxo_rel.py:839` checks through round 120. The two-error bound in §2 closes that higher-order residual for the $16/3$ crossover.

## 3. Why is order visible, and why can it disappear again?

Changing the order changes the product. Why can the observation stay identical? The readout may identify two products. Why can a perfect order witness fail at a receiver? Summation keeps the symmetric component and discards the difference.

- **T1 · Prototype.** `verify_avian_loxo_rel.py:547` checks final planar products. `verify_avian_loxo_rel.py:588` counts 23 distinct three-dimensional products from 24 permutations. Thus even this noncommuting alphabet has a collision. `verify_avian_loxo_rel.py:641` tests quaternions with a different rotation angle.
- **T2 · Gauge.** On a triangle choose arbitrary frames and take their relative maps. Every loop telescopes. Varying the base frame merely conjugates the holonomy. The separate `verify_avian_loxo_rel_v2.py` B6 checks a nontrivial triangle and same-axis control.
- **T3 · Quotient.** The central sign disappears under the rotation representation. In the diamond, keeping only the sum discards the antisymmetric channel. A bypass is to preserve separate routes. Changing the two weights to $w_1,w_2$ makes the cancelling example deliver $(w_1-w_2)Pv$ after removing the step factor.
- **T4 · Certificate.** TRUE_BEDROCK for Theorem 3's terminal collision and Theorem 4's invariant subspace. FALSE_BEDROCK_SUSPECT for order recovery from every merged observation. A stage-1 kill gate for the latter theorem is a nonzero sink from a source impulse in the specified symmetric diamond. The identity $W^2z=2z$ excludes this for every power.

## 4. Why does speculation change the winning window?

A wider window saves repeated fill rounds. Why can this lose? A charged rejection can exceed all saved rounds. Why does graph diameter alone fail to decide? It does not specify the validation schedule.

- **T1 · Prototype.** `verify_avian_loxo_rel.py:700` forwards a bit by maximum. `verify_avian_loxo_rel.py:729` contracts the range of an impulse. The outputs already differ on two vertices.
- **T2 · Metric.** `verify_avian_loxo_rel.py:781` charges by chunk. `verify_avian_loxo_rel.py:850` charges by settling and excess. The second metric switches at $16/3$ for one pair. It carries no units of rejected tokens without a calibrated conversion.
- **T3 · Inversion.** Solve for admissible retry cost at fixed width using `verify_avian_loxo_rel.py:793`. The strict upper bound is $(k-q)(D-1)/\lceil q/M\rceil$. Removing the periodic rule permits any failure count $m$ and replaces the retry term by $Rm$. Removing a delay bound defeats a worst-case time guarantee.
- **T4 · Certificate.** TRUE_BEDROCK for the schedule in Theorem 5. FALSE_BEDROCK_SUSPECT for a model-independent throughput gain. The stage-1 kill gate is disagreement of the explicit chunk sum with the ceiling formula, including a final short chunk and the tie at $R=115$.

## Gestalt and recursive self-peel

**Q1 · Universal attractor.** Which state should survive? A clamped scalar channel targets one. A free mean-preserving channel targets the initial average. A connection admits only parallel vectors fixed by all loops. Two noncommuting rotations in $SO(3)$ cannot fix the same nonzero vector because its stabilizer is planar. In that case no nonzero consensus section exists.

**Q2 · Erasure boundary.** What information crosses the interface? Arrival records one time, settling constrains an entire tail, and a loop tests two routes before merging. Projecting to a single time or sum loses information needed by the next decision.

**Q3 · Dual collision.** Can the argument be reversed? On an equal-weight diamond, a zero vector sum forces maximal difference for nonzero equal-length inputs. Zero difference forces maximal sum. A single scalar projection can be zero for two identical perpendicular vectors, so the inverse implication requires observing the full vector. This constraint-drop test limits the cross-domain transfer.

**Law 3 trust boundary.** `verify_avian_loxo_rel.py:57` checks tokens, `verify_avian_loxo_rel.py:908` dispatches hand-rolled tests and rejects recorded failures. These checks cannot establish that a metric is appropriate. The primary is v1. The v2 counts overlap it. The following independent replay uses integer scaling for both heat steps and enumerates all 24 determinant-one signed coordinate permutations for both orders on each of 26 nonzero ternary vectors. Its 4,025 path checks and 14,976 identities include 1,344 zero fronts. The census measures this finite set only.

## Independent replay

Extract the block between the Python fences, retaining the final newline. Run with `PYCACHE=0` and each Python flag set in the receipt. Expected output ends with `zero fronts 1344 total checks 19001`.

```python
from itertools import permutations, product

checks = 0
def check(ok):
    global checks
    if not ok:
        raise ValueError(checks + 1)
    checks += 1

for d in range(1, 17):
    old = u = [1] + [0]*d
    for n in range(2*d + 1):
        check(u == [1] + [int(n >= i) + int(n >= 2*d+1-i) for i in range(1,d+1)])
        old, u = u, [1] + [u[i-1] + u[min(i+1,d)] - old[i] for i in range(1,d+1)]
    for m in (2, 4):
        u, den, n = [1] + [0]*d, 1, 0
        while 2*u[d] < den and n < m*d*(d+1):
            u = [m*den] + [u[i-1] + u[min(i+1,d)] + (m-2)*u[i] for i in range(1,d+1)]
            den, n = m*den, n+1
            check((u[d] > 0) == (n >= d))
        check(2*u[d] >= den and m*d*(d+1) <= 4*n <= 4*m*d*(d+1))
        if m == 4 and d in (1,2,4,8,16):
            print(d, n)
print("path checks", checks)

def rotations(v):
    for i,j,k in permutations(range(3)):
        for x,y,z in product((-1,1), repeat=3):
            if x*y*z*(j-i)*(k-i)*(k-j) == 2:
                yield x*v[i], y*v[j], z*v[k]

def sq(v):
    return sum(x*x for x in v)

dark = 0
for v in product((-1,0,1), repeat=3):
    if not sq(v):
        continue
    for i,p in enumerate(rotations(v)):
        for j,q in enumerate(rotations(v)):
            left = list(rotations(q))[i]
            right = list(rotations(p))[j]
            gap = sq([a-b for a,b in zip(left,right)])
            front = sq([a+b for a,b in zip(left,right)])
            check(gap + front == 4*sq(v))
            dark += int(front == 0)
print("zero fronts", dark, "total checks", checks)
```
