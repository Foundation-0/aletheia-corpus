# SOP-27 Why-Peel for Erdos 23

Method: ask "why" until a checkable cause remains. Then run the T1-T4 false-bedrock sieve on each cause.
T1: is the cause a computed fact or an assumed one? T2: does it survive a change of encoding?
T3: does a known extremal example saturate it? T4: does it predict something testable?

## (a) Why does order-6 flag SDP stall at 93/2000 > 1/25 on triangle-free graphs?

1. Why no proof of 1/25 at order 6? Because a feasible primal object exists: 38 positive integer weights on six-vertex triangle-free graphs (total 10^10) defeat every nonnegative row combination at f = 93/2000.
2. Why does that object defeat the rows? Moment matrices (0, 2, 4 roots) are positive definite, conditional degrees are at least 1825023597/6493376905 > 4*93/2000, and every four-root recolouring ratio is at least 3728561333/80150983996 > 93/2000.
3. Why is the recolouring ratio the binding piece? A recolouring row is cost over flip budget. The budget is a half-integral stable-set value, so it is bounded by the sampled pattern masses, and the pseudo-distribution makes cost proportionally large.
4. Why can a pseudo-distribution exist above 1/25? Six-vertex flags see 5-cycles only through a few labelled copies. A distribution that is positive on flags but not realized by any graph can carry a 5-cycle density that real triangle-free graphs would pay for in cuts.
5. Bedrock claim: the order-6 colour set (edge, non-edge) cannot see common neighbours, so it cannot price 5-cycles.

Sieve:
* T1: items 1-2 are exact computations (verifier, all three modes). Items 3-5 are interpretation. Item 5 is a hypothesis, not a proof.
* T2: the statement depends on the implemented row family (Report Section 6). It is not shown equal to the original solver's full row system. Bedrock status: only for that family.
* T3: the balanced C_5 blow-up has density 1/25, so any valid certificate must be tight there. The wall at 93/2000 is above it, as an SDP wall should be.
* T4: prediction, that adding a common-neighbour colour lifts the wall. Confirmed by (b): Theorem B works only with that extra colour.
* Verdict: the wall is real for the family and its cause is plausibly missing 5-cycle pricing. It is not a statement about graphs.

## (b) Why does the 3-colour K_5 lift shatter [1/49, 1/44] and boost the C_5 threshold over 60x?

Colours: 1 = edge, 2 = common neighbour, 0 = distance at least 3.

1. Why does the gap close (Theorem A)? With colour 2, a triangle-free, C_5-free graph has a well-defined distance-at-most-2 structure: on 5 sampled vertices every pair is edge, common-neighbour or far, with no other case.
2. Why does that help? On odd girth at least 7 the colour classes of a sampled 5-set are forced to match the pattern of C_7 distances. The certificate (127 colourings, ranks 20, 12, 16, 14, 4, 11, 32 tight orbits) is then tight exactly at C_7, so the bound is N^2/49 for all densities, not only dense ones.
3. Why the 60x threshold gain? Round 1 used a closed 5-walk density T with T^(1/3) at most 7/500, so T at most 1/364431. The lifted certificate prices 5-cycles directly, so the cut inequality 25*monoEdges <= N^2 holds up to ordered density 1/6000 (unordered N^5/60000).
4. Why is it a case of exactness, not slack? Blow-up scaling: D_2(G(t)) = t^2 D_2(G) and #C_5(G(t)) = t^5 #C_5(G), so both hypotheses and conclusions are scale invariant. Finite N needs no limit.

Sieve:
* T1: A, B and C_7 sharpness are proved in Lean for arbitrary finite graphs (`Erdos23EndToEnd.lean`). Items 1-4 are therefore bedrock. The interpretation in 2 (why those ranks) is not.
* T2: the same colouring conclusion holds in the finite-graph Lean statement and in the weighted-graph written proof.
* T3: C_7 blow-up attains N^2/49 exactly (`c7_blowup_sharp`).
* T4: see the prediction below.

Prediction for k = 4 (odd girth at least 9, bound N^2/81):
* Extremal example: balanced C_9 blow-up on 9m vertices, with m^2 monochromatic edges, which is N^2/81.
* Needed lift: a 4-colouring of sampled pairs by distance (edge, 2, 3, far), that is, distance at most 3 resolved. In C_9 every pair has distance at most 4, so colour "far" is distance 4.
* Order: the C_7 lift used 5 vertices. Expect at least 7 sampled vertices for k = 4, because more of a 9-cycle must be visible. The flag SDP then has far more colourings than 127 and orbit counts grow quickly.
* Scope: this is a conjecture about method, not a result. No k = 4 certificate has been built or checked here. Whether the extra colour is enough is unknown.
* Failure mode to test first: C_5 and C_7 freeness must both be encoded, so the forbidden list is {K_3, C_5, C_7}, not just {K_3, C_5}.
