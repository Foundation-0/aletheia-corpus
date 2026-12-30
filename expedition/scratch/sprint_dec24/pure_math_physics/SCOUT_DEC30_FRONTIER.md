# Bounded Frontier Scout — Dec 30 (Pure-Math Targets + Peer Ping-Pong)

Read-only scout. Run: 2026-12-30T21:28Z. Cutoff for peer activity: 2026-12-30T18:00Z.
Repos queried via `gh api` / `gh pr list` / `gh issue list`. ZERO repo edits or posts.

## 1. Peer Ping-Pong Check (new external activity since 18:00Z, author != ahrazzle)

Only TWO new external-peer events in the whole window:

- **Foundation-0/continuum #102** (orda-aska): PR updated **21:00:37Z** — draft body note
  ("working draft for #101, kept open so we can work in parallel"). No new commits after
  cutoff (last commit 2026-12-29T14:39Z), no comments after cutoff. Metadata/body edit only.
- **Foundation-0/math0 issue #54** (43therean, "[Breakthrough Tracker] Active Exact-Arithmetic
  Witnesses..."): issue updated **21:09:16Z** — body edit by the issue author; no comments
  after cutoff.

Everything else updated after 18:00Z is ahrazzle's own work (excluded):
- continuum #106 (18:26Z, incl. ahrazzle's own comment on M1 `long double` precision)
- math0 #510, #511, #512, #513; physics0 #44, #45; kernels #104.

Named items with NO new external activity in window:
- continuum #101, #104, #106 — no external commits/comments since 18:00Z.
- math0 #378 — CLOSED PR by orda-aska ("M1 abelian Walsh unimodularity and Steiner hub"),
  last update 2026-12-29T17:04Z (before cutoff).
- kernels #103, #104 — ahrazzle's own issues; only ahrazzle edits after cutoff.
- weft #565 (orda-aska) — last update 2026-12-27T17:28Z, before cutoff; quiet.
- holosphere #36 (orda-aska) — last update 2026-12-27T16:40Z, before cutoff; quiet.

Net: ping-pong is quiet. The only live external threads are orda-aska on continuum #102
and 43therean on math0 #54; neither produced new commits or review comments in-window.

## 2. Hagihara Conjecture 3.3 / solved-conjectures#3904

**solved-conjectures#3904 — state: OPEN.**
- Title: "Proposal: exact witnesses for Hagihara's Example 3.7 (arXiv:2611.10920), with a
  Lean 4 check of the first". Opened by LoiaLabsLLC 2026-12-30T05:09:31Z. Comment count: 1.
- Latest comment (ahrazzle, 2026-12-30T19:04:33Z) — claims a complete unconditional proof
  of the open gap: for every real t < alpha (alpha = -0.15064425142615..., the unique
  negative root of p(t) = t^3 - 24t^2 + 3t + 1), the sum
  f(n,t) = sum_{k=0..floor(n/2)} t^k C(2n-k, n+k) C(n,k)
  takes strictly negative values for infinitely many n and strictly positive for infinitely
  many n. Proof route: algebraic identity p(t) - 27t^2 g(w,t) = (3tw+1+t)^2 (1+t-6tw) with
  g(w,t) = 2tw^3 + (1+t)w^2 - 1; Lagrange-Burmann inversion; Cauchy root bound; Pringsheim.
  Also Theorem B (convergence radius R(t) = 1/|lambda_pm(t)|) and Theorem C (explicit
  order-3 polynomial recurrence via creative telescoping). Scope note in the comment: does
  NOT address positivity on (alpha, 0) and does NOT prove the general existential
  Conjecture 3.3. Full proof + zero-float verifiers + 346-mutant adversarial suite live in
  math0 PR #511.

**math0 PRs already covering Hagihara:**
| PR | State | Head branch | Title |
|----|-------|-------------|-------|
| #512 | OPEN | feat/hagihara-conjecture-3-3-case-ii2 | Hagihara Conjecture 3.3 case (II-2) necessity proof study with exact verifiers (ahrazzle, upd 2026-12-30T20:05Z) |
| #511 | OPEN | feat/hagihara-example-3-7-sign-changes | Hagihara Example 3.7 sign-change proof study with exact verifiers (ahrazzle, upd 2026-12-30T19:01Z) |

Note: #3904 tracks Hagihara's **Example 3.7**, not Conjecture 3.3 proper. The Conjecture 3.3
(II-2) case is tracked in math0 **#512**. There is no dedicated Conjecture-3.3 issue in
solved-conjectures (only #3904 and a generic #156 "Named conjecture research").

## 3. Top 5 Open Frontier Pure-Math Targets (H4-clean, zero ML/RL/LLM)

Source: open issues in 1337isnot1337/solved-conjectures (top 30) + recent
google-deepmind/formal-conjectures activity. Already-solved/audited issues
(#3519, #599, #3904, #4011, #1563, #1490, #3415, #3523, #3229, #3084) excluded.

1. **#3655 — Cappallo: sharp digit-complexity bound for irrationality exponent two**
   https://github.com/1337isnot1337/solved-conjectures/issues/3655 (3 comments, open)
   For xi with irrationality exponent mu(xi)=2 and base b>=2, p_{xi,b}(n) counts distinct
   length-n blocks of the base-b fractional digits of xi; the issue asks which of the two
   possible values minimizes limsup_n p_{xi,b}(n). Exact, number-theoretic, digit-combinatorial;
   amenable to exact-rational block counting and zero-float verification.

2. **#3644 — Fang–Huang Question 7.1: vertex-transitive graphs and max H-intersecting density**
   https://github.com/1337isnot1337/solved-conjectures/issues/3644 (0 comments, open)
   From arXiv:2611.27793 §7: a family F of graphs on [n] is H-intersecting if every pairwise
   intersection contains a copy of H. Question: do exactly the vertex-transitive H attain
   maximum H-intersecting density 2^(-e(H))? Finite extremal combinatorics with an exact
   rational target density — well suited to exact enumeration + Lean.

3. **#3624 — Ma–Li Conjecture 1.8: large point-degrees in intersecting families of subspaces**
   https://github.com/1337isnot1337/solved-conjectures/issues/3624 (2 comments, open)
   From arXiv:2606.08709: over an n-dim space V/F_q, a family F of k-dim subspaces is
   intersecting if any two share a nonzero vector; the conjecture bounds the maximum degree
   of a point (1-dim subspace) in such a family. Finite-field extremal combinatorics — exact
   counting over F_q, ideal for exact-rational solvers.

4. **#3627 — Fox–Pach–Suk: counting intersection graphs of x-monotone curves**
   https://github.com/1337isnot1337/solved-conjectures/issues/3627 (0 comments, open)
   From arXiv:2405.20547: enumeration of labelled intersection graphs of n x-monotone curves;
   the authors prove upper bounds 2^{O(k ...)} and pose the matching lower-bound/enumeration
   conjecture. Finite enumerative combinatorics / combinatorial geometry — crisp counting
   targets verifiable by exact computation on small n.

5. **#3657 — Jung–Lew: which complete multipartite graphs are rigid in dimension d?**
   https://github.com/1337isnot1337/solved-conjectures/issues/3657 (0 comments, open)
   Determine, for all d, k>=3 and n_1..n_k, whether the complete k-partite graph
   K_{n_1,...,n_k} is d-rigid (generic bar-and-joint frameworks in R^d). Rigidity is the rank
   of an exact rational rigidity matrix — a clean exact-linear-algebra / spectral-flavored
   target for a zero-float solver + Lean rank certification.

**formal-conjectures note:** recent pure-math items there include Euler bricks / perfect
cuboids necessary conditions (#13220, #13221 — classic diophantine) and single-deletion
correction for VT0 codes (#13141); the Euler-brick direction is a high-value number-theory
frontier if a diophantine target is wanted.

## Footer
Report written to $HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SCOUT_DEC30_FRONTIER.md
No /home/<user> paths leaked; all repo references use $HOME or repo URLs. Read-only; no posts made.
