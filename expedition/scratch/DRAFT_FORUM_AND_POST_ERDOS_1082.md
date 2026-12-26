# Drafts: Erdős #1082 (NOT POSTED)

Nothing below has been posted anywhere. Both drafts are for Raz to edit and send himself.

---

## 1. Comment for https://www.erdosproblems.com/forum/thread/1082

A small improvement on the linear coefficient, with a proof that uses no unrefereed preprint: for every $n\ge4$ points in the plane with no three collinear,

$$D(P)>\tfrac{79}{234}\,n=\bigl(\tfrac13+\tfrac1{234}\bigr)n\approx0.3376\,n,$$

against the $n/3$ of Ágoston–Bhowmick (arXiv:2611.25148, Theorem 1). It is nowhere near $\lfloor n/2\rfloor$; at $n=20$ it gives seven distances where the conjecture asks for ten.

The argument counts isosceles triangles by apex, so with $k=D(P)$ near $n/3$ the multiplicities $m_{pi}$ can exceed three only by a small total budget. It then repeatedly deletes a point farthest from the centroid of what remains, rescales the remaining maximum radius to $1/2$, and uses $2p\cdot(x-y)=|x|^2-|y|^2$ for equidistant $x,y$ to tie each base to radial variation; the points deleted earlier stay far enough from the moving centroid to control a $2\times2$ projection, and four supporting lines for the row cost force each deletion to use a fixed share of the budget. Six finite tables (160 radii) close the classes $3k-n=1,\dots,5$ and $\ge6$. Altman's hull inequality $H\le2k+1$ and the rounding $3k\ge n+1$ are both re-proved from scratch, so Theorem 1 of the arXiv paper is checked but not used. The centroid and defect ideas are credited to Bhowmick's hal-05864246, which I could not retrieve, so nothing from it is quoted or relied on.

Two side results that might be useful to anyone pushing the weighting method. The earlier scalar system (seven inequalities, any weights) cannot give more than $k\ge36n/107$: there is an exact simultaneous witness at $(n,k)=(107,36)$ meeting all eleven cutoffs. One geometric fact already breaks that ceiling, since the six squared distances of four points of diameter at most one sum to at most five, which drops the price of excess multiplicity from $3/2$ to $5/4$ and gives $106n/315$. The deletion proof gets further by changing what is counted rather than reweighting. Separately, $D(P)\ge\lfloor n/2\rfloor$ holds on any subset of two concentric circles (also with the centre, under no-three-collinear) and on any finite subset of a real hyperbola, and an exact search over 960 diameter-lens configurations with restricted palettes finds no set of $\ge20$ points with $\le11$ distances.

On checking: the arithmetic layer (scalar chain, the six tables, the prefix induction, the conditional closure $79n<234k$, and the $36/107$ ceiling with its witness) is formalised in Lean 4.36.0, core library only, with no `sorry`. The tables reduce in the kernel with no axioms. Two independent exact-arithmetic oracles reject all 166 single-entry mutations of the tables. The point-set geometry is written mathematics and is **not** formalised; the Lean statement takes the geometric premises as an explicit hypothesis. The proofs were produced with AI models (OpenAI Codex, `gpt-6.3-astra`) under my direction and reviewed adversarially by another model (Claude Opus 5.5); no human has refereed them, which is the main reason for posting here. Corrections very welcome.

- Written proof and replay material: https://github.com/Foundation-0/math0/pull/185 (`studies/erdos-open-progress/erdos-1082/`, see `PEEL.md`, `UPSTREAM.md`, `CEILING.md`)
- Lean package: https://github.com/Foundation-0/math0/tree/palomar/erdos-1082-record/studies/erdos-1082-distinct-distances

---

## 2. Short announcement (X / GitHub)

**X (≤280 characters):**

> Erdős #1082: every n ≥ 4 points with no three collinear determine more than 79n/234 ≈ 0.3376n distinct distances, up from n/3, with no reliance on unrefereed preprints. Arithmetic layer in Lean 4, geometry written, not yet refereed. https://github.com/Foundation-0/math0/pull/185

**GitHub (release note / discussion):**

> **Erdős #1082: $D(P) > 79n/234$**
>
> For $n\ge4$ planar points with no three collinear, $D(P)>79n/234\approx0.3376n$, improving the $n/3$ of Ágoston–Bhowmick. Altman's hull inequality and the rounding $3k\ge n+1$ are proved from scratch, so nothing depends on an unrefereed preprint. Companion results: the earlier scalar method is capped at exactly $36/107$ (witness at $(107,36)$), one affine inequality lifts it to $106/315$, and the half-bound $\lfloor n/2\rfloor$ holds on two concentric circles and on real hyperbolas.
>
> The scalar chain, the six tail tables, the conditional closure $79n<234k$ and the ceiling are checked in Lean 4.36.0 (core only, no `sorry`, `leanchecker --fresh`); the point-set geometry is written and not formalised. Produced with AI models under human direction, AI-reviewed, not yet refereed by a human. The half-bound for arbitrary sets stays open.
>
> Proof: [Foundation-0/math0#185](https://github.com/Foundation-0/math0/pull/185) · Lean: [`palomar/erdos-1082-record`](https://github.com/Foundation-0/math0/tree/palomar/erdos-1082-record/studies/erdos-1082-distinct-distances)

---

### Notes for Raz before posting

- The forum comment speaks in the first person ("I could not retrieve", "under my direction"). Edit if you want "we".
- The AI-provenance sentence is deliberate. The forum readership will ask, and the Palomar metadata says the same thing.
- The 960-lens result uses restricted palettes (integers in [1,48], or a+b√d with d ∈ {2,3,5}). It is phrased that way above so nobody reads it as a general exclusion.
