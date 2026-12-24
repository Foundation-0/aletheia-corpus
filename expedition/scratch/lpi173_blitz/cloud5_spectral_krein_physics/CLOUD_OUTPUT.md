**Two exact causal-reconstruction theorems were established.** The main result is a sharp saturation law for redundant Lorentzian interval measurements,

\[
\boxed{\Delta(k)=\min\{A+k,B\}.}
\]

It yields a necessary and sufficient reconstruction criterion and the exact minimum number of additional measurements under adversarial errors and erasures.

| Verification | Result |
|---|---|
| Lean 4.36.0 compilation | PASS |
| Pure `Init`, warnings treated as errors | PASS |
| Original 122 declarations | Kernel replay PASS |
| Extended 130 declarations | Kernel replay PASS |
| Python `-I -B` | PASS |
| Python `-I -O -B` | PASS |
| Python `-I -B -W error` | PASS |
| Ordered configuration pairs | 139,968 |
| Negative controls rejected | 12 |
| Publication priority | Unconfirmed |

The complete Lean source below includes the original 122 declarations and the additional geometric normalisation and minimum-redundancy results, bringing the final verified module to 130 declarations.

### COMPLETE MATHEMATICAL PROOF & NOVELTY AUDIT

```text
SHARP CUT THRESHOLDS FOR CAUSAL RECONSTRUCTION
IN CALIBRATED MINKOWSKI SPACE


1. DEFINITIONS AND HYPOTHESES

Let V be a finite vertex set containing distinct vertices r,u,v.

Work in Minkowski space R^(1+d), d ≥ 1, equipped with

    q(t,p) = t² − ||p||².

Each event has a calibrated spatial projection p_i ∈ R^d and a
calibrated absolute time coordinate h_i > 0.

Its unknown time orientation is a bit s_i ∈ {0,1}.

The corresponding spacetime event is

    X_i(s) = ((2s_i−1)h_i, p_i).

The orientation of one reference event is trusted,

    s_r = 1.

All other assignments of the orientation bits are admissible.

Write

    τ_i(s) = (2s_i−1)h_i,
    D_ij   = ||p_i−p_j||²,
    d_ij   = √D_ij.

Two kinds of measurement are permitted.

The squared interval measurement is

    M_ij(s) = (τ_i−τ_j)² − D_ij.

The directed causal measurement is

    R_ij(s) = sign(τ_i−τ_j)    if (τ_i−τ_j)² ≥ D_ij,
              0               otherwise,

with sign(0)=0.

Thus null separation is included, whilst coincident events have
no strict causal direction.

A measurement programme is any finite list of such measurements.
Repeated measurements occupy separate coordinates.

We seek to reconstruct the target answer R_uv.

Call a pair (i,j) switching when

    d_ij ≤ h_i+h_j,

and neither of the following conditions holds,

    h_i > h_j and d_ij ≤ h_i−h_j,
    h_j > h_i and d_ij ≤ h_j−h_i.

Assume that the target pair (u,v) is switching.

Other measured pairs are unrestricted.

The spatial calibration has an interval-geometric interpretation.
Take calibrated frame anchors

    O   = (0,0),
    E_j = (0,e_j),

where e_j are the standard spatial basis vectors.

For any event X=(t,p),

    q(X−E_j)−q(X−O)
      = t²−||p−e_j||²−t²+||p||²
      = 2p_j−1.

Consequently these intervals determine every spatial coordinate.
Furthermore,

    t² = q(X−O)+||p||².

Thus the model describes the residual orientation ambiguity after
calibration by a fixed spacelike frame.


2. GEOMETRIC NORMALISATION

For binary arguments define

    F(a,b) = a−b,
    P(a,b) = [a≠b],

where brackets denote the indicator function.


LEMMA 1 — Exact normalisation of individual measurements

Every admissible measurement can be replaced by a graph
measurement preserving equality and inequality of its outputs
between any two admissible configurations.

The replacement rules are

    M_ij                    P(s_i,s_j)

    R_ij, switching         F(s_i,s_j)

    R_ij, h_i dominant      F(s_r,s_i)

    R_ij, h_j dominant      F(s_r,s_j)

    R_ij, d_ij>h_i+h_j      F(s_r,s_r).

Dominance of h_i means

    h_i>h_j and d_ij≤h_i−h_j,

and similarly for h_j.


PROOF

For an interval measurement, equal signs give

    (h_i−h_j)²−D_ij,

and opposite signs give

    (h_i+h_j)²−D_ij.

The difference between these two values is

    (h_i+h_j)²−(h_i−h_j)² = 4h_i h_j > 0.

Hence the interval measurement distinguishes exactly the two
parity classes.

Suppose h_i dominates h_j.

For every choice of signs,

    |τ_i−τ_j| ≥ h_i−h_j ≥ d_ij.

The first inequality follows from the reverse triangle inequality.

Moreover, since |τ_i|>|τ_j|, the strict sign of τ_i−τ_j equals
the sign of τ_i.

The causal measurement therefore distinguishes exactly the two
values of s_i. Since s_r=1, so does F(s_r,s_i).

If h_j dominates, the same argument gives the opposite direction
and distinguishes exactly the two values of s_j.

If d_ij>h_i+h_j, then

    |τ_i−τ_j| ≤ h_i+h_j < d_ij,

so the output is identically zero.

It remains to consider a switching pair.

For opposite signs,

    |τ_i−τ_j| = h_i+h_j ≥ d_ij,

and its direction is given by s_i−s_j.

For equal signs and unequal heights, the failure of both dominance
conditions implies

    |τ_i−τ_j| = |h_i−h_j| < d_ij.

For equal signs and equal heights, the time difference is zero.

Both cases give causal output zero.

Hence for every switching pair,

    R_ij(s) = F(s_i,s_j).

All cases are exhaustive.                                         □


Let G be the normalised measurement multigraph. Write M for its
interval-type edges and R for its directed-comparison edges.

Define the exact Hamming distance

    H_G(s,t) = Σ_{e∈G} [obs_e(s)≠obs_e(t)].

By Lemma 1, this equals the Hamming distance computed from the
original spacetime measurements.


3. EXACT ERROR-AND-ERASURE PRINCIPLE


LEMMA 2 — Common-record criterion

Consider two configurations s,t.

A common received record with at most a substitutions relative
to s, at most b substitutions relative to t and at most z common
erasures exists if and only if

    H_G(s,t) ≤ a+b+z.


PROOF

Every coordinate where the two original records differ must
either be erased or disagree with at least one original record.

The number of such coordinates is consequently at most a+b+z.

Conversely, suppose that n=H_G(s,t)≤a+b+z.

Partition the n differing coordinates into three sets U,V,W
having sizes at most a,b,z respectively.

Such a partition exists by assigning up to a coordinates to U,
then up to b remaining coordinates to V, and the rest to W.

On U choose the value from t.
On V choose the value from s.
Erase W.

Retain the common value on every agreeing coordinate.

This constructs the required received record.                      □


COROLLARY

Let Δ be the smallest measurement distance between any two
admissible configurations giving different target answers.

Guaranteed recovery under e substitutions and z erasures is
equivalent to

    Δ > 2e+z.

Indeed, if the inequality fails, Lemma 2 constructs a record
consistent with two different answers.

If it holds, every budget-consistent explanation of a received
record gives the same answer.

An explicit decoder may enumerate all admissible configurations,
retain those satisfying the received-record budget and return
their common target answer.

This establishes both information-theoretic necessity and
sufficiency.


4. THEOREM I — EXACT CONFIGURATION-DEPENDENT CUT REDUCTION

Fix an admissible configuration s and consider all competing
configurations t.

Construct an undirected weighted multigraph L_s as follows.

For each normalised measurement edge ij,

    (i) If the edge has type M, or s_i=s_j,
        add an edge ij of capacity 2.

    (ii) Otherwise add three edges ij, ir and jr,
         each of capacity 1.

Parallel-edge capacities add. Loops contribute zero to cuts.

Let λ_L(i,j) denote the minimum capacity of a cut separating
vertices i and j in L.

Define

    Δ_s = min H_G(s,t),

where the minimum ranges over all t satisfying

    t_r=1 and R_uv(t)≠R_uv(s).

Then

    Δ_s = λ_Ls(u,v)/2                         if s_u=s_v,

    Δ_s = min{λ_Ls(r,u),λ_Ls(r,v)}/2         if s_u≠s_v.

In particular, the distance from a fixed configuration to its
nearest conflicting explanation is determined exactly by at most
two ordinary minimum-cut computations.


PROOF

Every competing configuration is uniquely expressible as

    t_i = s_i XOR x_i,

where x_i∈{0,1} and x_r=0.

For an interval edge, its parity changes precisely when exactly
one endpoint changes sign.

Its doubled distance contribution is therefore

    2[x_i≠x_j].

For a directed-comparison edge with equal original signs, the
original comparison is zero.

The new comparison is nonzero exactly when x_i≠x_j.

Its doubled contribution is again

    2[x_i≠x_j].

For a directed-comparison edge with opposite original signs,
the original comparison is either +1 or −1.

Flipping exactly one endpoint changes its value to zero.

Flipping both endpoints reverses its direction.

Thus the comparison changes exactly when

    x_i OR x_j = 1.

For binary x_i,x_j the following identity holds,

    2[x_i OR x_j] = [x_i≠x_j]+x_i+x_j.

Its four cases are

    x_i    x_j    left side    right side
     0      0         0             0
     0      1         2             2
     1      0         2             2
     1      1         2             2.

Since x_r=0,

    x_i = [x_i≠x_r],
    x_j = [x_j≠x_r].

This contribution is precisely the cut capacity of three unit
edges ij,ir,jr.

Adding the identities over all measurement coordinates gives

    2H_G(s,s XOR x) = capacity_Ls(x).                 (4.1)

It remains to identify which cuts change the target answer.

If s_u=s_v, the original target answer is zero. The competing
answer is different precisely when x_u≠x_v.

Every u–v cut can be complemented to enforce x_r=0 without
changing capacity or separation.

The minimum in (4.1) is therefore λ_Ls(u,v).

If s_u≠s_v, the original target answer is nonzero. Its value
changes precisely when

    x_u=1 or x_v=1.

The feasible cuts are the union of the r–u separating cuts and
the r–v separating cuts.

The minimum over this union is

    min{λ_Ls(r,u),λ_Ls(r,v)}.

Dividing (4.1) by two proves both formulas.                         □


5. THEOREM II — UNIFORM DISTANCE AND EXACT SATURATION

For binary labellings x:V→{0,1}, define

    C_G(x) = Σ_{ij∈G} [x_i≠x_j].

For a three-colouring c:V→{0,+,−}, define

    α_i = [c_i≠0]

and

    W_G(c) = Σ_{ij∈R} [c_i≠c_j]
           + Σ_{ij∈M} [α_i≠α_j].

Define the two optimisation quantities

    A = min C_G(x)
        subject to x_r=0 and x_u≠x_v,

    B = min W_G(c)
        subject to c_r=0 and {c_u,c_v}={+,−}.

Both feasible sets are nonempty since r,u,v are distinct.

Append k independently corruptible interval measurements of the
target pair uv. Denote the extended graph by G_k.

Let Δ(k) be the smallest distance between any two anchored
configurations giving different answers to R_uv.

Then

                 Δ(k) = min{A+k,B}.                    (5.1)

If both candidate configurations are additionally required to
have opposite target time signs, their minimum conflicting
distance is B, independently of k.

For e substitutions and z erasures put

    T = 2e+z.

Recovery is achievable for some finite k if and only if

                 B > T.                                (5.2)

Whenever (5.2) holds, the exact minimum number of additional
target interval measurements is

                 k_min = max{0,T+1−A}.                  (5.3)


PROOF

STEP 1. Exact representation of every competing pair.

Given anchored configurations s,t, define

    c_i = s_i−t_i ∈ {0,+1,−1}.

The anchor has colour zero.

Consider a directed-comparison edge.

The difference of its two readings is

    F(s_i,s_j)−F(t_i,t_j)
      = (s_i−s_j)−(t_i−t_j)
      = c_i−c_j.

Thus its Hamming contribution is [c_i≠c_j].

On an interval edge, parity changes exactly when precisely one
endpoint changes its sign.

Since c_i≠0 means s_i≠t_i, its Hamming contribution is

    [α_i≠α_j].

Summing proves the exact identity

    H_G(s,t) = W_G(c).                                  (5.4)


STEP 2. Every admissible colouring is realised.

Let c be any three-colouring with c_r=0.

Independently at every vertex assign the following ordered pair.

    c_i        s_i        t_i
     0          1          1
     +          1          0
     −          0          1

The resulting configurations are both anchored and satisfy

    c_i=s_i−t_i.

The calibration hypothesis allows every such independent choice.

Hence the colour representation loses no feasible competitors.


STEP 3. Classify all conflicting target answers.

The target is switching, so

    R_uv(s)−R_uv(t) = c_u−c_v.

The target answers differ exactly when c_u≠c_v.

There are precisely two possibilities.


CASE I. Different target activities.

Suppose α_u≠α_v.

Project each colour to its activity bit.

For every interval edge, the contribution is unchanged.

For every directed-comparison edge,

    [α_i≠α_j] ≤ [c_i≠c_j].

Therefore

    C_G(α) ≤ W_G(c).

Moreover α_r=0 and α_u≠α_v, so α is feasible for A.

It follows that

    W_G(c) ≥ A.

Conversely let x attain A.

Give every active vertex colour + and all other vertices
colour zero.

Then

    [c_i≠c_j] = [x_i≠x_j],
    [α_i≠α_j] = [x_i≠x_j]

on every edge.

The lifted colouring has different target activities and cost A.

Thus the minimum base cost in Case I is exactly A.

Every appended interval measurement contributes one disagreement,
because the target activities differ.

Consequently the extended minimum in Case I is A+k.


CASE II. Equal target activities.

Suppose α_u=α_v but c_u≠c_v.

Neither endpoint can have colour zero, since otherwise both
would be zero.

The endpoints consequently have opposite nonzero colours.

These are exactly the feasibility conditions defining B.

Every appended interval measurement contributes zero, because
the two endpoint activities agree.

The extended minimum in Case II is therefore B.


STEP 4. Uniform minimum.

The cases are exhaustive and disjoint, and each minimum is
attained by actual anchored configurations.

Taking the smaller gives

    Δ(k) = min{A+k,B}.

This proves (5.1).


STEP 5. Trusted opposite-sign promise.

Suppose both configurations must satisfy

    s_u≠s_v and t_u≠t_v.

A change in the target answer must reverse its direction.

Thus both target signs must flip, making the target colours
opposite and nonzero.

Conversely the explicit realisation in Step 2 of any feasible
colouring for B has opposite target signs in both configurations.

The distance under the promise is consequently exactly B.


STEP 6. Minimum redundancy.

By Lemma 2, recovery with e substitutions and z erasures is
equivalent to

    min{A+k,B} > 2e+z.

Writing T=2e+z gives

    B>T and A+k>T.

The second inequality is equivalent, for integer k≥0, to

    k≥max{0,T+1−A}.

The first inequality is independent of k.

This proves (5.2) and (5.3), including their necessity.             □


6. THREE-TERMINAL CONSEQUENCE

Suppose that every base measurement is a directed comparison.

Then

    W_G(c)=Σ_{ij∈G}[c_i≠c_j].

We claim that B equals the ordinary minimum three-terminal
multiway cut with terminals r,u,v.

Given a feasible colouring, delete every edge whose endpoint
colours differ.

Every surviving connected component is monochromatic. As r,u,v
have distinct colours, the three terminals become disconnected
from one another.

Conversely, take any edge deletion set separating all three
terminals.

Colour each terminal component according to its terminal.
Assign any one colour to each remaining connected component.

All bichromatic edges belong to the deletion set. The colouring
cost therefore does not exceed the deletion cost.

Taking minima in both directions proves equality.

Furthermore B≥A in this subclass. For any feasible three-colouring,
the binary indicator of the colour class containing u separates
u from v, has value zero at r and cuts no additional edges.

Consequently

    Δ(0)=A

for comparison-only measurements without the extra promise.

Every finite comparison graph is realisable already in
1+1 dimensions.

For n vertices, choose all h_i=1 and place the distinct spatial
coordinates at i/(n+1), for i=1,...,n.

Every spatial distance is strictly below 1, hence below 2.
Every pair is switching.

Choose exactly the desired graph edges as the measurement list.

The trusted opposite-sign reconstruction distance therefore
contains arbitrary three-terminal cut instances, even in one
spatial dimension.

In contrast, the configuration-dependent minimum of Theorem I
always reduces to ordinary binary cuts.


7. SHARPNESS AND EXPLICIT NEGATIVE CONTROLS

CONTROL 1 — Outer null boundary.

Take heights 2 and 1 at spatial distance 3.

Opposite signs give absolute time difference 3 and hence a null
directed pair.

Replacing the upper weak inequality with a strict inequality
incorrectly removes that direction.


CONTROL 2 — Inner null boundary.

Take heights 2 and 1 at spatial distance 1.

Equal positive signs give time difference 1 and hence a null
directed pair.

Classifying this pair as switching would incorrectly assign
zero to its equal-sign configuration.


CONTROL 3 — Coincidence.

Equal positions, equal heights and equal signs give zero time
difference and zero interval.

Any rule assigning a strict direction to coincidence fails.


CONTROL 4 — Positive calibrated heights.

Take h_i=0 and h_j=2.

The potential interval values coincide,

    (0−2)²=(0+2)²=4.

An interval cannot recover the parity of a zero-height sign.


CONTROL 5 — Known absolute times.

Fix reference time 2 and target endpoint v at time 4.

Allow the time of u to be either −2 or 6.

In both cases its squared time difference from the reference is

    (−2−2)²=(6−2)²=16.

Take d_uv=5.

The first candidate gives time difference −6, hence directed
causal separation.

The second gives time difference 2, hence spacelike separation.

Intervals to the reference alone cannot remove this ambiguity
when the absolute-time calibration is absent.


CONTROL 6 — Known spatial geometry.

Take all heights equal to 1.

Fix the signs of r and v to be positive and negative respectively.

Consider

    (p_r,p_u,p_v)=(0,1,2),    s_u=1,
    (p_r,p_u,p_v)=(0,3,2),    s_u=0.

The observed directed comparisons ru and rv agree in both cases.

The target uv is directed in the first configuration and
spacelike in the second.

Thus unknown projections can invalidate the normalised graph.


CONTROL 7 — Absolute orientation.

Global sign reversal preserves every squared Minkowski interval.

It reverses every nonzero directed target answer.

Interval data alone cannot distinguish these two configurations
without additional orientation information.


CONTROL 8 — Independent measurement coordinates.

Use a switching triangle with two copies of ru, three copies
of rv and one copy of uv, all directed.

The ordinary u–v separating cut has capacity

    A=min{2+1,3+1}=3.

If repeated measurements of a physical link can all be corrupted
as one group, the three links instead form a simple triangle
whose corresponding minimum cut is 2.

The independent-coordinate fault model is essential to the
stated redundancy count.


CONTROL 9 — Binary cuts alone are insufficient.

For the same triangle the three terminals must have three
different colours.

Every edge is then bichromatic, so

    B=2+3+1=6.

The ordinary binary distance 3 does not determine the
opposite-sign promise distance 6.


CONTROL 10 — Saturation is unavoidable.

For this triangle,

    Δ(k)=min{3+k,6}.

Thus

    k          0   1   2   3   4   5
    Δ(k)       3   4   5   6   6   6.

The minimum reaches a plateau after three extra readings.

The candidate law Δ(k)=A+k fails for every k>3.


CONTROL 11 — Measurement types cannot be interchanged.

A single interval edge uv contributes zero to the three-colour
cost when the target colours are + and −.

Both activities are one.

A directed-comparison edge on the same pair contributes one.

Treating interval edges as directed edges changes B.


CONTROL 12 — Strict decoding threshold.

For the triangle with k=0, the distance is 3.

Take e=1 and z=1.

Then

    2e+z=3=Δ(0).

Erase one differing coordinate, choose the first explanation's
value on a second coordinate and the other explanation's value
on the third.

Each explanation incurs one substitution and one erasure.

Thus equality at the threshold permits ambiguity.


8. NOVELTY AND PRIOR-ART AUDIT

The following established works delimit the contribution.

[1] Liberti, Lavor, Maculan and Mucherino.
    Euclidean Distance Geometry and Applications.
    SIAM Review 56 (2014).
    DOI 10.1137/120875909.

    Reflection ambiguity and distance-geometric reconstruction
    have a substantial existing literature.

[2] Chen, Suh and Goldsmith.
    Information Recovery From Pairwise Measurements.
    IEEE Transactions on Information Theory (2016).
    DOI 10.1109/TIT.2016.2600566.

    Recovery from pairwise differences and graph minimum cuts
    are established techniques.

[3] Lenz, Bitar, Wachter-Zeh and Yaakobi.
    Function-Correcting Codes.
    IEEE Transactions on Information Theory (2023).
    DOI 10.1109/TIT.2023.3279768.

    Distance requirements for recovering a function of a
    message are established coding theory.

[4] Dahlhaus, Johnson, Papadimitriou, Seymour and Yannakakis.
    The Complexity of Multiterminal Cuts.
    SIAM Journal on Computing (1994).
    DOI 10.1137/S0097539792225297.

    Three-terminal cuts and their computational hardness are
    classical results.

[5] Johnston.
    Simpler embeddings of causal sets into Minkowski spacetime.
    Physical Review D 111 (2025).
    DOI 10.1103/PhysRevD.111.106020.

    This concerns reconstruction of spacetime embeddings from
    causal-set data.

The proposed original contribution comprises

    • The exact configuration-dependent weighted-cut construction
      for calibrated Lorentzian interval and order data.

    • The uniform mixed three-colour reduction.

    • The exact saturation law Δ(k)=min{A+k,B}.

    • The inverse minimum-redundancy criterion.

    • The distinction between ordinary cuts at fixed orientation
      and three-terminal cuts under a trusted target promise.

Targeted bibliographic searches located the neighbouring
literature described above. I did not locate these combined
theorems in that search.

The mathematical statements are proved independently of the
historical novelty question.

Worldwide originality and publication priority remain unconfirmed.
```

### EXACT PYTHON ORACLE (3x R4 VERIFIED)

The following is the exact executed script. It uses integer and `Fraction` arithmetic, with no floating-point computation, third-party dependencies or bare assertions.

```python
from fractions import Fraction as F

def check(ok, why):
    if not ok:
        raise RuntimeError(why)

def words(n, b):
    if n == 0:
        yield ()
    else:
        for w in words(n-1, b):
            for i in range(b):
                yield w + (i,)

def arrow(dt, D):
    return ((dt > 0) - (dt < 0)) if dt*dt >= D else 0

def raw(s, i, j, m):
    dt = (2*s[i]-1)*h[i] - (2*s[j]-1)*h[j]
    D = sum((x-y)**2 for x,y in zip(P[i], P[j]))
    return dt*dt-D if m else arrow(dt, D)

def normal(i, j, m):
    if m:
        return (i,j,1)
    D = sum((x-y)**2 for x,y in zip(P[i], P[j]))
    if D > (h[i]+h[j])**2:
        return (0,0,0)
    if h[i] != h[j] and D <= (h[i]-h[j])**2:
        return (0,i if h[i] > h[j] else j,0)
    return (i,j,0)

def binary(G,x):
    return sum(x[i] != x[j] for i,j,m in G)

def triple(G,c):
    return sum((bool(c[i]) != bool(c[j])) if m else (c[i] != c[j])
               for i,j,m in G)

def twice(G,s,x):
    return sum(2*(x[i] != x[j]) if m or s[i] == s[j]
               else (x[i] != x[j]) + x[i] + x[j] for i,j,m in G)

E = [(i,j) for i in range(4) for j in range(i+1,4)]
S = [(1,)+z for z in words(3,2)]
X = [(0,)+z for z in words(3,2) if z[0] != z[1]]
C = [(0,1,2,z) for z in range(3)]
line = ((2,2,2,2), ((0,),(1,),(2,),(3,)))
plane = ((3,2,1,1), ((0,0),(1,0),(1,3),(6,0)))
space = ((1,2,2,4), ((0,0,0),(1,0,0),(1,0,0),(1,2,0)))
count = 0
for H,points in (plane,space,line):
    h = [F(z,3) for z in H]
    P = [[F(z,3) for z in row] for row in points]
    Q = {s:raw(s,1,2,0) for s in S}
    check(set(Q.values()) == {-1,0,1}, "target")
    obs = {(s,i,j,m):raw(s,i,j,m) for s in S for i,j in E for m in (0,1)}
    for mask in words(6,3):
        L = [(i,j,z-1) for (i,j),z in zip(E,mask) if z]
        G = [normal(*e) for e in L]
        A = min(binary(G,x) for x in X)
        B = min(triple(G,c) for c in C)
        pairs = []
        for s in S:
            for t in S:
                n = sum(obs[(s,)+e] != obs[(t,)+e] for e in L)
                c = [i-j for i,j in zip(s,t)]
                x = list(map(abs,c))
                check(n == triple(G,c) and 2*n == twice(G,s,x), "cost")
                change = x[1] != x[2] if not Q[s] else bool(x[1] or x[2])
                check((Q[s] != Q[t]) == change, "pointwise")
                if change:
                    bit = obs[s,1,2,1] != obs[t,1,2,1]
                    pairs.append((n,bit))
                count += 1
        check(min(n for n,b in pairs if not b) == B, "promise")
        for k in range(5):
            delta = min(n+k*b for n,b in pairs)
            check(delta == min(A+k,B), "uniform")
            for T in range(8):
                check((delta > T) == (B > T and k >= max(0,T+1-A)), "copies")
print("graphs",count//64,"ordered pairs",count,"k-tests",5*(count//64))

# Enumerate disagreements only. An equal coordinate can be left intact.
tests = 0
for n in range(7):
    costs = [(w.count(1)+w.count(2), w.count(0)+w.count(2), w.count(3))
             for w in words(n,4)]
    for a,b,d in words(3,4):
        possible = any(i <= a and j <= b and k <= d for i,j,k in costs)
        check(possible == (n <= a+b+d), "channel")
        tests += 1
print("channel tests",tests)

G = [(0,1,0)]*2 + [(0,2,0)]*3 + [(1,2,0)]
A = min(binary(G,x) for x in X)
B = min(triple(G,c) for c in C)
law = [min(A+k,B) for k in range(6)]
check(law == [3,4,5,6,6,6], "plateau")
direct = [(sum(raw(s,i,j,m) != raw(t,i,j,m) for i,j,m in G),
           raw(s,1,2,1) != raw(t,1,2,1)) for s in S for t in S if Q[s] != Q[t]]
check(law == [min(n+k*b for n,b in direct) for k in range(6)], "direct")
print("A",A,"B",B,"distances",*law)

def reject(name, claim):
    check(not claim, "accepted "+name)
    print("rejected",name)

reject("outer-null-lost", arrow(2+1,9) == 0)
reject("inner-null-switches", arrow(2-1,1) == 0)
reject("coincidence-directed", arrow(0,0) != 0)
reject("zero-height-parity", (0-2)**2 != (0+2)**2)
reject("unknown-calibration", arrow(-2-4,25) == arrow(6-4,25)
       or (-2-2)**2 != (6-2)**2)
reject("unknown-projection", arrow(0,1) != arrow(2,9)
       or arrow(2,1) == arrow(0,1))
s = (1,1,0,0)
t = tuple(1-i for i in s)
reject("unanchored-unique", Q[s] == raw(t,1,2,0) or
       any(raw(s,i,j,1) != raw(t,i,j,1) for i,j in E))
reject("grouped-faults", min(binary([(0,1,0),(0,2,0),(1,2,0)],x)
       for x in X) == A)
reject("binary-only", A == B)
reject("no-saturation", law[-1] == A+5)
reject("interval-as-arrow", triple([(1,2,1)],C[0]) == 1)
reject("weak-threshold", not any(w.count(1) <= 1 and w.count(0) <= 1
       and w.count(3) <= 1 for w in words(A,4) if 2 not in w))
```

**Exact verified stdout**

All three executions returned exit code `0` and produced the following identical output.

```text
graphs 2187 ordered pairs 139968 k-tests 10935
channel tests 448
A 3 B 6 distances 3 4 5 6 6 6
rejected outer-null-lost
rejected inner-null-switches
rejected coincidence-directed
rejected zero-height-parity
rejected unknown-calibration
rejected unknown-projection
rejected unanchored-unique
rejected grouped-faults
rejected binary-only
rejected no-saturation
rejected interval-as-arrow
rejected weak-threshold
```

The commands executed were equivalent to the following, with the source supplied through standard input.

```bash
python3 -I -B oracle.py
python3 -I -O -B oracle.py
python3 -I -B -W error oracle.py
```

### PURE-INIT LEAN 4.36.0 FORMALIZATION (ZERO MATHLIB, ZERO SORRY)

**Verified compiler and replay output**

```text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
exit 0
exit 0
Replayed all 130 declarations in the Init environment.
exit 0
```

The original module also independently passed replay with all 122 declarations. The final source includes the extensions `normal`, `normalise`, `least` and `minimumCopies`, together with their generated declarations.

The read-only filesystem prevented the standalone `leanchecker -v` invocation against a saved `.olean`. I performed kernel replay in memory using `Lean.Kernel.Environment.replay`, the underlying Lean checker routine, against a separately imported `Init` environment.

The geometric arithmetic is formalised over integers, covering rational time and distance data after denominator clearing. The graph theorems are polymorphic over arbitrary vertex types.

| Lean declaration | Verified mathematical content |
|---|---|
| `geometry` | Causal comparison classification |
| `intervals` | Exact squared-interval parity equivalence |
| `normalise` | Preservation of geometric comparison equality |
| `cost` | Three-colour distance identity |
| `doubled` | Doubled weighted-cut identity |
| `project` | Binary projection inequality |
| `liftCost` | Cost-preserving binary lift |
| `channel` | Exact common-record criterion |
| `pointwise` | Theorem I, threshold form |
| `copies` | Exact contribution of repeated measurements |
| `uniform` | Theorem II, including the trusted promise |
| `minimumCopies` | Necessary and sufficient minimum-redundancy law |

**Complete source — `Causal.lean`**

```lean
import Init

namespace Causal

def gap {α : Type} [DecidableEq α] (x y : α) : Nat :=
  if x = y then 0 else 1

def readout (mag s t : Bool) : Int :=
  if s = t then 0 else if mag || s then 1 else -1

def time (a : Int) (s : Bool) := if s then a else -a
def cone (x y d : Int) : Int :=
  if y < x ∧ d ≤ x - y then 1 else if x < y ∧ d ≤ y - x then -1 else 0

theorem geometry (a b d : Int) (ha : 0 < a) (hb : 0 < b) (s t : Bool) :
    cone (time a s) (time b t) d =
      if b < a ∧ d ≤ a - b then time 1 s
      else if a < b ∧ d ≤ b - a then -time 1 t
      else if d ≤ a + b then readout false s t else 0 := by
  cases s <;> cases t <;> simp [cone, time, readout] <;>
    repeat' first | rfl | split
  all_goals
    try simp only [Decidable.not_and_iff_or_not] at *
    omega

def sq (x : Int) := x * x

theorem intervals (a b D : Int) (ha : 0 < a) (hb : 0 < b) (s t p q : Bool) :
    sq (time a s - time b t) - D = sq (time a p - time b q) - D ↔
    readout true s t = readout true p q := by
  rw [Int.sub_left_inj]
  simp only [sq, ← Int.natAbs_mul_self, Int.ofNat_inj, Nat.mul_self_inj]
  cases s <;> cases t <;> cases p <;> cases q <;> simp [time, readout] <;> omega

abbrev C := Option Bool
def col (s t : Bool) : C := if s = t then none else some s
def liftBit (x : Bool) : C := if x then some true else none
def w (m : Bool) (x y : C) :=
  if m then gap x.isSome y.isSome else gap x y

def pw (m s t x y : Bool) :=
  if m = true ∨ s = t then 2 * gap x y
  else gap x y + gap x false + gap y false

theorem localColour : ∀ m a b c d : Bool,
    gap (readout m a b) (readout m c d) = w m (col a c) (col b d) := by decide

theorem localFixed : ∀ m a b x y : Bool,
    2 * gap (readout m a b) (readout m (a ^^ x) (b ^^ y)) = pw m a b x y := by decide

theorem changed : ∀ a b c d : Bool,
    readout false a b ≠ readout false c d ↔ col a c ≠ col b d := by decide

theorem fixedChange : ∀ a b x y : Bool,
    readout false a b ≠ readout false (a ^^ x) (b ^^ y) ↔
      (if a = b then x ≠ y else x = true ∨ y = true) := by decide

structure Edge (V : Type) where
  i : V
  j : V
  mag : Bool

variable {V : Type}
abbrev Sign (V : Type) := V → Bool
abbrev Graph (V : Type) := List (Edge V)
def obs (s : Sign V) (e : Edge V) := readout e.mag (s e.i) (s e.j)
def normal (r i j : V) (a b d : Int) : Edge V :=
  if b < a ∧ d ≤ a - b then ⟨r,i,false⟩
  else if a < b ∧ d ≤ b - a then ⟨r,j,false⟩
  else if d ≤ a + b then ⟨i,j,false⟩ else ⟨r,r,false⟩

theorem normalise (r i j : V) (a b d : Int) (ha : 0 < a) (hb : 0 < b)
    (s t : Sign V) (hs : s r = true) (ht : t r = true) :
    cone (time a (s i)) (time b (s j)) d = cone (time a (t i)) (time b (t j)) d ↔
    obs s (normal r i j a b d) = obs t (normal r i j a b d) := by
  rw [geometry a b d ha hb, geometry a b d ha hb]
  unfold normal
  split
  · simp only [obs, hs, ht]
    cases s i <;> cases t i <;> decide
  split
  · simp only [obs, hs, ht]
    cases s j <;> cases t j <;> decide
  split
  · rfl
  · simp [obs, hs, ht]

def total (g : Graph V) (f : Edge V → Nat) := (g.map f).sum
def dist (g : Graph V) (s t : Sign V) := total g fun e => gap (obs s e) (obs t e)
def tri (g : Graph V) (c : V → C) := total g fun e => w e.mag (c e.i) (c e.j)
def cut (g : Graph V) (x : Sign V) := total g fun e => gap (x e.i) (x e.j)
def fixed (g : Graph V) (s x : Sign V) :=
  total g fun e => pw e.mag (s e.i) (s e.j) (x e.i) (x e.j)
def flip (s x : Sign V) : Sign V := fun i => s i ^^ x i
def colour (s t : Sign V) : V → C := fun i => col (s i) (t i)

theorem cost (g : Graph V) (s t : Sign V) :
    dist g s t = tri g (colour s t) := by
  simp only [dist, tri, total, obs, colour, localColour]

theorem doubled (g : Graph V) (s x : Sign V) :
    2 * dist g s (flip s x) = fixed g s x := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change 2 * (gap (obs s e) (obs (flip s x) e) + dist g s (flip s x)) =
      pw e.mag (s e.i) (s e.j) (x e.i) (x e.j) + fixed g s x
    rw [Nat.mul_add, ih, ← localFixed]
    rfl

theorem project (g : Graph V) (c : V → C) :
    cut g (fun i => (c i).isSome) ≤ tri g c := by
  have one (m : Bool) (a b : C) : gap a.isSome b.isSome ≤ w m a b := by
    cases a with
    | none => cases b <;> cases m <;> simp [w, gap]
    | some a => cases b <;> cases m <;> simp [w, gap]
  induction g with
  | nil => exact Nat.le_refl _
  | cons e g ih => exact Nat.add_le_add (one e.mag (c e.i) (c e.j)) ih

theorem liftCost (g : Graph V) (x : Sign V) :
    tri g (fun i => liftBit (x i)) = cut g x := by
  have h : ∀ m a b : Bool, w m (liftBit a) (liftBit b) = gap a b := by decide
  simp only [tri, cut, total, h]

def common (s t : Sign V) (g : Graph V) : Nat → Nat → Nat → Prop :=
  g.foldr (fun e next a b d =>
    (∃ (z : Int) (i j : Nat), gap z (obs s e) + i ≤ a ∧
      gap z (obs t e) + j ≤ b ∧ next i j d) ∨
    (∃ k, 1 + k ≤ d ∧ next a b k)) (fun _ _ _ => True)

theorem channel (g : Graph V) (s t : Sign V) (a b d : Nat) :
    common s t g a b d ↔ dist g s t ≤ a + b + d := by
  induction g generalizing a b d with
  | nil => exact iff_of_true trivial (Nat.zero_le _)
  | cons e g ih =>
    unfold common at ih ⊢
    rw [List.foldr_cons]
    change _ ↔ gap (obs s e) (obs t e) + dist g s t ≤ _
    constructor
    · intro h
      rcases h with ⟨z,i,j,hi,hj,h⟩ | ⟨k,hk,h⟩
      · rw [ih] at h
        unfold gap at hi hj ⊢
        split at hi <;> split at hj <;> split <;> omega
      · rw [ih] at h
        unfold gap
        split <;> omega
    · intro h
      by_cases he : obs s e = obs t e
      · left
        refine ⟨obs s e,a,b,?_,?_,(ih a b d).mpr ?_⟩ <;> simp [gap, he] at * <;> omega
      · simp [gap, he] at h
        by_cases ha : 0 < a
        · left
          refine ⟨obs t e,a-1,b,?_,?_,(ih _ _ _).mpr ?_⟩ <;>
            (try simp [gap, Ne.symm he]) <;> omega
        by_cases hb : 0 < b
        · left
          refine ⟨obs s e,a,b-1,?_,?_,(ih _ _ _).mpr ?_⟩ <;>
            (try simp [gap, he]) <;> omega
        · exact .inr ⟨d-1,by omega,(ih _ _ _).mpr (by omega)⟩

def answer (u v : V) (s : Sign V) := readout false (s u) (s v)

theorem pointwise (g : Graph V) (r u v : V) (s : Sign V) (hr : s r = true)
    (a b d : Nat) :
    (∃ t : Sign V, t r = true ∧ answer u v s ≠ answer u v t ∧ common s t g a b d) ↔
    ∃ x : Sign V, x r = false ∧
      (if s u = s v then x u ≠ x v else x u = true ∨ x v = true) ∧
      fixed g s x ≤ 2 * (a+b+d) := by
  have eqv (x : Sign V) :
      (flip s x r = true ∧ answer u v s ≠ answer u v (flip s x) ∧
        common s (flip s x) g a b d) ↔
      x r = false ∧ (if s u = s v then x u ≠ x v else x u = true ∨ x v = true) ∧
        fixed g s x ≤ 2 * (a+b+d) := by
    rw [channel, ← doubled]
    have h : flip s x r = true ↔ x r = false := by
      unfold flip
      rw [hr]
      cases x r <;> decide
    rw [h, show (answer u v s ≠ answer u v (flip s x)) ↔ _ from
      fixedChange (s u) (s v) (x u) (x v)]
    rw [Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  constructor
  · rintro ⟨t,h⟩
    have e : flip s (flip s t) = t := by
      funext i
      exact (show ∀ p q : Bool, (p ^^ (p ^^ q)) = q by decide) (s i) (t i)
    exact ⟨flip s t,(eqv _).mp (by rw [e]; exact h)⟩
  · rintro ⟨x,h⟩
    exact ⟨flip s x,(eqv _).mpr h⟩

def extra (g : Graph V) (u v : V) (k : Nat) : Graph V :=
  List.replicate k ⟨u,v,true⟩ ++ g

theorem copies (g : Graph V) (u v : V) (k : Nat) (c : V → C) :
    tri (extra g u v k) c =
      tri g c + (if (c u).isSome = (c v).isSome then 0 else k) := by
  induction k with
  | zero => simp [extra]
  | succ k ih =>
    unfold extra
    rw [List.replicate_succ, List.cons_append]
    change gap (c u).isSome (c v).isSome + tri (extra g u v k) c = _
    rw [ih]
    unfold gap
    split <;> omega

def clash (g : Graph V) (r u v : V) (trust : Bool) (a b d : Nat) :=
  ∃ s t : Sign V, s r = true ∧ t r = true ∧ answer u v s ≠ answer u v t ∧
    (trust = true → s u ≠ s v ∧ t u ≠ t v) ∧ common s t g a b d

def three (r u v : V) (c : V → C) :=
  c r = none ∧ c u ≠ c v ∧ (c u).isSome = (c v).isSome

theorem uniform (g : Graph V) (r u v : V) (k : Nat) (trust : Bool) (a b d : Nat) :
    clash (extra g u v k) r u v trust a b d ↔
    (trust = false ∧ ∃ x : Sign V, x r = false ∧ x u ≠ x v ∧ cut g x + k ≤ a+b+d) ∨
    (∃ c : V → C, three r u v c ∧ tri g c ≤ a+b+d) := by
  constructor
  · rintro ⟨s,t,hs,ht,hd,hp,h⟩
    let c := colour s t
    have hr : c r = none := by simp [c, colour, col, hs, ht]
    have hn : c u ≠ c v := (changed _ _ _ _).mp hd
    rw [channel, cost, copies] at h
    change tri g c + (if (c u).isSome = (c v).isSome then 0 else k) ≤ _ at h
    by_cases he : (c u).isSome = (c v).isSome
    · exact .inr ⟨c,⟨hr,hn,he⟩,by simpa [he] using h⟩
    · have q : ∀ i j l m : Bool, i ≠ j → l ≠ m →
          (col i l).isSome = (col j m).isSome := by decide
      have hf : trust = false := by
        apply Bool.eq_false_iff.mpr
        intro h1
        exact he (q _ _ _ _ (hp h1).1 (hp h1).2)
      rw [ite_eq_right he] at h
      exact .inl ⟨hf,fun i => (c i).isSome,by simp [hr],he,
        Nat.le_trans (Nat.add_le_add_right (project g c) k) h⟩
  · have realise (c : V → C) (hr : c r = none) (hn : c u ≠ c v)
        (hp : trust = true → (c u).isSome = (c v).isSome)
        (h : tri (extra g u v k) c ≤ a+b+d) :
        clash (extra g u v k) r u v trust a b d := by
      let s := fun i => (c i).getD true
      let t := fun i => !((c i).getD false)
      have eq : colour s t = c := by
        funext i
        change col ((c i).getD true) (!((c i).getD false)) = c i
        cases c i with
        | none => rfl
        | some b => cases b <;> rfl
      refine ⟨s,t,by simp [s,hr],by simp [t,hr],?_,?_,?_⟩
      · apply (changed _ _ _ _).mpr
        change colour s t u ≠ colour s t v
        rwa [eq]
      · intro ht
        have he := hp ht
        simp only [s,t]
        cases hu : c u <;> cases hv : c v <;>
          simp [hu,hv] at he hn ⊢ <;> exact hn
      · rwa [channel,cost,eq]
    rintro (⟨hf,x,hr,hn,h⟩ | ⟨c,⟨hr,hn,he⟩,h⟩)
    · have inj : ∀ i j : Bool, i ≠ j → liftBit i ≠ liftBit j := by decide
      apply realise (fun i => liftBit (x i)) (by rw [hr]; rfl)
        (inj _ _ hn) (by simp [hf])
      rw [copies,liftCost]
      have act : ∀ i : Bool, (liftBit i).isSome = i := by decide
      simpa only [act, ite_eq_right hn] using h
    · apply realise c hr hn (fun _ => he)
      simpa [copies,he] using h

def least {W : Type} (P : W → Prop) (f : W → Nat) (n : Nat) :=
  (∀ x, P x → n ≤ f x) ∧ ∃ x, P x ∧ f x = n

theorem minimumCopies (g : Graph V) (r u v : V) (A B k e z : Nat)
    (ha : least (fun x : Sign V => x r = false ∧ x u ≠ x v) (cut g) A)
    (hb : least (three r u v) (tri g) B) :
    ¬ clash (extra g u v k) r u v false e e z ↔
      2*e+z < B ∧ 2*e+z+1-A ≤ k := by
  rw [uniform]
  constructor
  · intro h
    obtain ⟨x,⟨hr,hn⟩,hx⟩ := ha.2
    obtain ⟨c,hc,ht⟩ := hb.2
    have p : ¬ cut g x + k ≤ e+e+z := fun w => h (.inl ⟨rfl,x,hr,hn,w⟩)
    have q : ¬ tri g c ≤ e+e+z := fun w => h (.inr ⟨c,hc,w⟩)
    constructor <;> omega
  · rintro ⟨h1,h2⟩ (⟨_,x,hr,hn,h⟩ | ⟨c,hc,h⟩)
    · have := ha.1 x ⟨hr,hn⟩
      omega
    · have := hb.1 c hc
      omega

end Causal
```

**Verified dependency audit**

```text
'Causal.geometry' depends on axioms: [propext, Quot.sound]
'Causal.intervals' depends on axioms: [propext, Quot.sound]
'Causal.pointwise' depends on axioms: [propext, Quot.sound]
'Causal.uniform' depends on axioms: [propext, Quot.sound]
'Causal.normalise' depends on axioms: [propext, Quot.sound]
'Causal.minimumCopies' depends on axioms: [propext, Quot.sound]
```

These are standard Lean core principles. The module introduces no additional axioms and has no dependency on `Classical.choice` in the audited results.

### HEADLINER JSON ENTRY

```json
{
  "category": "theorems",
  "title": "Sharp cut thresholds and saturation in Lorentzian causal reconstruction",
  "tex": "\\Delta(k)=\\min\\{A+k,B\\},\\qquad \\mathrm{Recoverable}\\iff B>2e+z\\ \\land\\ k\\geq\\max\\{0,2e+z+1-A\\}.",
  "text": "For calibrated finite Minkowski configurations of arbitrary spatial dimension with one trusted orientation, the distance to a conflicting causal answer at a fixed configuration reduces to ordinary weighted cuts. Uniform reconstruction from mixed squared intervals and directed causal comparisons is governed by a binary cut and a three-colour optimisation. Additional interval measurements improve the separation distance until a direction-reversal obstruction forces saturation. The resulting criterion gives the exact minimum redundancy under adversarial substitutions and erasures. With a trusted opposite-sign target promise, comparison-only reconstruction realises arbitrary three-terminal cut instances already in one spatial dimension.",
  "evidence": "Constructive necessity and sufficiency proofs include both null boundaries, full realisation of competing colourings and explicit ambiguity witnesses. Exact rational verification covered 2,187 measurement graphs, 139,968 ordered configuration pairs, 10,935 redundancy tests and 448 channel tests in three interpreter modes. Twelve negative controls were rejected. The Pure-Init Lean 4.36.0 formalisation compiled with warnings treated as errors and all 130 declarations passed kernel replay. A targeted prior-art audit identified established neighbouring methods. Publication priority remains unconfirmed."
}
```