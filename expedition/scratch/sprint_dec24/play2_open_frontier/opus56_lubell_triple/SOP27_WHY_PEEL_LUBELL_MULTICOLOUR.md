# SOP-27 Why-Peel: `LubellMulticolour` (SOP-22 horizon + Law 4/5 checks)

Base dir `D=deliverable/LubellMulticolour/`, base `B=deliverable/LubellRigidity/`.
Sources: `OPUS56_LUBELL_TRIPLE_REPORT.md`, `D/../README.md`, `Values/Upper/Gap/Middle/Exact/Lower.lean`.
Verdict: $k{=}1$ (Conjecture 1.5, arXiv:2612.37543) is prior-proved, not ours (`REPORT.md:3-6,20`);
the new content is the universal $k$-colour table (`Values.lean:170,178,288,301`).
All GitHub checks below are read-only (`gh api` GETs, 2026-12-28 state); nothing was posted.

## 1. Peel: why $(n,k)=(6,4)$ is sporadic and $(7,5)$ is not

Normalise by $n!$: a full layer weighs $1$, $\mathrm{wt}(X)=1/\binom{n}{|X|}$ (`B/LYM.lean:140`),
`excess` $=2(n-2)!$ normalises to $1/\binom n2$ (`B/Cost.lean:15`).
A heavy legal family is exactly $F_M$ (`rigidity`, `B/Rigidity.lean:204`):
$\{\{x\}:x\in M\}\cup\{M\}\cup\{\{x\}^c:x\notin M\}$ (`B/Rigidity.lean:14-16`), weight $1+\mathrm{wt}(M)$.

**Why? chain for the $k=n-2$ drop** (`near_tot`, `Values.lean:135-167`):
1. At most two colours are heavy (§2), and if two are, they are $F_M,F_{M^c}$ (`heavy_pair`, `Exact.lean:26-50`).
2. Pair case $|M|\in\{2,n-2\}$ (`wt_pair_or`, `B/Main.lean:334`): heavies eat all singletons/cosingletons,
   lights live in sizes $2..n-2$ but $M,M^c$ are blocked (`Two.low/out`, `Exact.lean:60-61`). Either a light
   loses $\ge1/\binom n2$ (`pair_gap`, `Middle.lean:161`) or lights fit in the $n-5$ layers $3..n-3$
   (`Two.pair_case`, `Exact.lean:188-247`) — one layer short of the $n-4$ lights. Hence $\le k+1/\binom n2$.
3. Triple case $3\le|M|,\ |M|+3\le n$ (`wt_le_triple`, `B/Main.lean:312`): heavies weigh $1+1/\binom n3$ each,
   so `Two.upper` (`Exact.lean:133`) gives $\le k+2/\binom n3$. Arithmetic $2/\binom n3>1/\binom n2\iff n<8$
   (equality at $n=8$: $2\cdot720=1440$, checked directly) kills $n\ge8$ via `triple_small` (`Values.lean:130`).
   Left standing: $n\in\{6,7\}$ — and $n=7$ needs structure, not arithmetic.

**Why $n=7$ fails despite $2/35>1/21$:** lights $=3$, and $|M|\in\{3,4\}$ so heavies block one set in
*each* of layers $3,4$. `seven_strict` (`Values.lean:44-103`) finds a light colour $i$ missing a fixed
pair $u$ and copair $v$ (pigeonhole: $3$ lights vs the $2$ colours $c(u),c(v)$; the $4$-name cover of
`Fin 5` is impossible, `Values.lean:81-103`). Then trichotomy gives $\mathrm{wt}(i)<1$:
contains a pair/copair $\Rightarrow$ `pair_gap` vs the missed $u$/$v$ (`Values.lean:66-76`);
contains neither $\Rightarrow$ sizes $3$–$4$ only (`Values.lean:77-80`), and missing $M,M^c$ in the
only two available layers $\Rightarrow$ `mid_strict` (`Values.lean:19-41`: `anti_gap` if antichain,
`stack_gap` (`Middle.lean:84`) otherwise). Granularity closes it: every weight at $n=7$ is a multiple
of $48$ (`wt_seven`, `Values.lean:106`), $\mathrm{wt}(M)=144$, and $5\cdot5040+2\cdot144-48=5\cdot5040+240$
exactly the `near_value` bound (`Values.lean:156-167`).

**Why $n=6$ escapes — four coincidences, all load-bearing:**
- (a) *Triple feasible:* $3\le|M|,\ |M|+3\le6$ forces $|M|=3=n/2$ (`Values.lean:189-191` uses only
  `Two.upper`$+$`wt_le_triple` here — no loss needed). $n\le5$ admits no triple case at all.
- (b) *Complementary pair in one layer:* $|M^c|=3=|M|$, so heavies damage exactly **one** layer (layer $3$),
  not two. (No set is self-complementary; the pair $\{M,M^c\}$ sits inside layer $3$.)
- (c) *Layer counting closes:* lights $=n-4=2$; untouched layers are $\{2,4\}$ — also $2$, since
  $F_M\setminus\{M\}$ has sizes $1,5$ only (`card_sides`, `Lower.lean:152`; `sizes`, `Values.lean:209`).
  In general lights $=n-4$ vs untouched $=(n-3)-|\{|M|,n-|M|\}|$: equality iff $|\{|M|,n-|M|\}|=1$ iff
  $|M|=n/2$. At $n=7$: $2$ untouched layers ($2,5$) for $3$ lights — the deficit `seven_strict` exploits.
- (d) *Each untouched layer is one legal colour:* single layers are antichains, hence legal
  (`legal_of_card`, `Lower.lean:166`). `sixFam/sixTone` (`Values.lean:194-285`) = $F_M,F_{M^c}$ (colours
  $0,1$) $+$ layer $2$ (colour $2$) $+$ layer $4$ (colour $3$): total $4+2/\binom63=41/10$ (`six_value`,
  `Values.lean:288`). At $n=7$ the analogous third light would have to live in the punctured layers $3,4$.

Bedrock: sporadicity = conjunction (a)–(d); removing any one (odd $n$, $n\ge8$, $k\ne n-2$) restores
`near_value` (`Values.lean:170`) or `main_value` (`Values.lean:178`, $k\le n-3$: enough full layers).

## 2. Bare operators + T1–T4 sieve

Sieve (as in prior SOP-27 peels): **T1** not a tooling/prototype imprint; **T2** not a
basis/coordinate/gauge choice; **T3** not a dual/quotient vocabulary restatement;
**T4** proof-backed necessity, no unproved extrapolation. Halt = first T4-backed layer.

- **`heavy_colour` (`Upper.lean:44-48`)** via `heavy_meets` (`Upper.lean:35-40`): bare operator =
  *2-block cut capacity*. Fix $x$; the pair $\{\{x\},\{x\}^c\}$ is a 2-set cut and every heavy class
  meets it (rigidity: $F_M$ picks exactly one side per $x\in M$/$x\notin M$). Disjoint classes inject
  into the $\le2$ colours of the cut — for *every* $x$ simultaneously, which forces complementary
  heavies (`heavy_pair`). Generalises to any classified extremals meeting a small cut; it is not
  LYM/Kruskal–Katona itself.
- **`anti_gap` (`Gap.lean:309-326`)**: bare operator = *Johnson-graph connectivity lifted by facet
  averaging*. `exists_pair` (`Gap.lean:249`) walks $j$-sets by single swaps (Johnson graph is
  connected) to a crossing edge `Pair` (`Gap.lean:120`); `low_step` (`Gap.lean:65`) distributes local
  weight over facets $\mathrm{del}\,U\,x$ (LYM averaging); `loss` (`Gap.lean:164`) propagates the edge
  defect up to the full set, losing exactly $\mathrm{wt}(P)=1/\binom nj$. Needs only connectivity +
  normalised matching, **not** Kruskal–Katona optimality — so it transports to graded posets with
  rank symmetry + facet averaging (e.g. $q$-analogues plausibly), and fails without them. Not KK.
- **`pair_gap` (`Middle.lean:161-173`)**: *antichain-or-stack dichotomy*. Antichain $\Rightarrow$
  `anti_gap` ($j=2$) or its complement dual `anti_gap_dual` (`Middle.lean:148`); non-antichain
  $\Rightarrow$ `stack_gap` (`Middle.lean:84`, peel top/bottom, cost one `excess`, via `top_cost`
  `Middle.lean:57`). Bare operator: strip extremal ranks until antichain-or-chain-obstruction.
- **`multicolour_equality` (`Upper.lean:134-192`)**: *tight-sum propagation* (`eq_of_tot_eq`,
  `Upper.lean:106`): equality in $\sum_i \mathrm{wt}_i\le\sum_i\mathrm{share}_i$ (`share`,
  `Upper.lean:51`) forces each cap tight; heavy caps $=$ single-family max $\Rightarrow$
  `lubell_eq_max_iff` (`B/Main.lean:352`) gives $|M|\in\{2,n-2\}$ and $F_M,F_{M^c}$; lights $=1$ only
  as a number, not classified.

| Claim | T1 | T2 | T3 | T4 / trap |
|---|---|---|---|---|
| `heavy_colour` | pass: theorem-level, `rigidity` reused | pass: any fixed $x$; conclusion $x$-free | pass: not complement-duality alone | pass: `heavy_meets`+disjointness. Bedrock = cut capacity |
| `anti_gap` | pass | pass: facet averaging is canonical (counting) | pass: connectivity $\ne$ shadow-optimality | pass for Boolean lattice. **Trap:** claiming KK-strength — false bedrock |
| `pair_gap` | pass | pass | dual case legitimately via `compl` involution | pass: dichotomy exhaustive (`Anti` decidable, `Middle.lean:16`) |
| `multicolour_equality` | pass | pass | pass | pass, but **only at cap** $k+2/\binom n2$. Trap: reading light $=1$ as classification |
| $k{=}n{-}2$ equality cases | — | — | — | **OPEN, genuine:** $\ge3$ competing shapes (pair-heavy w/ one gap-loss; one-heavy $+$ layers, `next_attained` `Lower.lean:309`; triple-heavy at $n=8$ where $2/\binom83=1/\binom82$). Needs equality-versions of `pair_gap/anti_gap/stack_gap` — not corollaries of $\le$ |
| weight-$1$ legal classification | — | — | — | **OPEN/wild, genuine:** includes every full layer (`legal_of_card`), every `sides F_M` (`Lower.lean:146`), mixtures. No finite $F_M$-like list exists; do not promise one (`README.md:101`, `REPORT.md:36`) |
| $n{=}6$ exception | pass | pass | pass | pass: `six_tot` (`Values.lean:185`) + attainment; rests on Lean alone ($n\ge6$, `README.md:103`) |

## 3. Law 4: prior art + exact issue status (`gh api`, read-only)

| # | Object | Title | arXiv | State | Comments | Note |
|---|---|---|---|---|---|---|
| 12704 | issue | Arxiv/2612.37543: the sharp Lubell bound for a forbidden triple | 2612.37543 Conj. 1.5 | open (MelQiao, 2026-12-28) | 0 | `sorry` statement; the issue |
| 12705 | **pull request, not issue** | feat(Arxiv/2612.37543): formalize the sharp Lubell bound… | 2612.37543 | open PR, `Fixes #12704` | 1 | $0$ review comments. Sole comment: ahrazzle 2026-12-28T18:22Z |
| 12714 | issue | Arxiv/2612.40025: wild-matching Ramsey growth | 2612.40025 Conj. 2.2 | open, unassigned, no labels | 0 | `sorry` statement; no contest observed |

12704-vs-12705 resolved: both numbers are correct, for different objects — issue #12704, implementing
PR #12705. `REPORT.md:6,24` citing "#12705" for the statement is the PR; the prior note's "#12704" is the issue.
The single #12705 comment credits Matthew-Eucaristo/math-problems, Infinilux/xiaoti-kuangzuo,
LyLyTM/lubellposet-lab (census), and Foundation-0/math0#439 — and **omits isitsolved/lean-receipts**,
which `README.md:59` lists as a prior Lean(+Mathlib) proof. Correction is warranted (`REPORT.md:24`);
none was posted here. Still genuinely open on *math* grounds for #12714 only in the weak sense
"open + 0 comments + unassigned at check time" — `gh` cannot prove no external proof exists.
For #12704/#12705 the *statement* is open in-repo (`sorry`) but the *theorem* is publicly proved
multiple times (`README.md:53-63`, incl. our #439 base `LubellRigidity`); do not claim `CONJECTURE_PROVED` as ours.

## 4. SOP-22 unlock horizon (Law 5: typed seams only, no smuggling)

**Genuine seams (same typed objects):** (i) `LubellRigidity` — literally the imported base (`rigidity`,
`tot_le_max`); (ii) internal Ramsey: `density_ramsey` (`Upper.lean:196`) converts
$\mathrm{wt}>k+2/\binom n2$ into a one-coloured forbidden triple, and `ramsey_lower/full_value`
(`Values.lean:301`, `B/Ramsey.lean:252`) is the saturation end — same colouring type `Sub n → Fin k`.
**Rejected (vocabulary only):** `QldpcHolonomy` (group-lift fibre parity) and `OreStrong`
(stable-set pullback under covers) share only the abstract schema "partition into capacity-capped
classes"; no invariant ($\mathrm{wt}$, $F_M$, Johnson connectivity) transports. Flagged false transfer.
Wild-matching Ramsey (#12714) is a different typed object (graphs, $\log$-ratio limits) — no seam.

- **U-1 (Equality gap theorems).** Classify attainers of `anti_gap` ($1-1/\binom nj$) and `pair_gap`:
  does the facet-loss chain force a layer-minus-one-set (or `sides`-type) extremal? Falsifies §2's open row.
- **U-2 (Parameter-free).** `anti_gap` for $q$-Johnson (subspaces) / multisets: needs rank-symmetry +
  exchange connectivity only — test exactly which hypotheses of `loss` (`Gap.lean:164`) are essential.
- **U-3 (Crossover).** $k=n-2$ equality classification (§2): settle whether the $n=8$ triple-heavy
  shape and the `next_attained` shape are the only extremal types, and the $n=7$ boundary shape.
- **U-4 (Dual lock).** Complement involution already proves `anti_gap_dual` (`Middle.lean:148`) for free;
  the lock is that `pair_gap`'s two cases ($j=2$, $j=n-2$) are one theorem under `compl` — any
  generalisation must be `compl`-equivariant or it is smuggling.
- **U-5 (Ranked follow-ups).** 1) U-1 equality classification of `anti_gap` (smallest, falsifiable);
  2) U-3 $k=n-2$ equality cases (uses U-1 + granularity as at `Values.lean:164`); 3) U-2 $q$-analogue
  (largest transport; kill if exchange connectivity fails). Weight-1 classification: do not schedule —
  wild (§2), no finite target.
