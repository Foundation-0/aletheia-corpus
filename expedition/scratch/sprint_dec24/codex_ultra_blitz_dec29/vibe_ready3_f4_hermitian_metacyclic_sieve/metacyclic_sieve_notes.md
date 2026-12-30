# metacyclic_sieve notes (READY-3 Task B)

Screening sieve for two-block group-algebra CSS codes, n=2|G| in [96,200],
|G| in [48,100], non-abelian groups only, w=|A|+|B|<=6, k>=12, 4-cycle screen.

## Counts
- groups built & axiom-verified (incl. duplicates): 284
- unique non-abelian groups after dedup: 199 (kinds: {'metacyclic': 146, 'dicyclic': 7, 'product': 45, 'permutation': 1})
- duplicates skipped (labelled): 85
- (A,B) candidates CSS-checked: 831257
- passing CSS (either orientation): 412986 (of which fc>4, not ranked: 297830)
- exact ranks computed: 69496 (capped per group: {'closure_cap': 6000, 'max_subgroups': 40, 'cand_per_subgroup': 192, 'ranks_anchored': 400, 'ranks_supp': 140, 'random': 2000, 'structured': 100, 'cross_anchor_pairs': 30, 'gen_pairs': 40})
- with k>=12: 43774
- gate pools: strict(fc=0,k>=12)=43774, fc<=4=43774, k>=10=43880; relaxation level=0
- runtime: 89236 ms

## Tier system
- Tier 1 = generates_G=true (<A∪B>=G exactly); Tier 2 = anchored
  generates_G=false (degenerate/disconnected Tanner graph).
- Tier 1 strict (CSS-passing, w<=6, k>=12, fc=0): 60 candidates / 44 groups;
  min n=96, max k=32; with n<=144 & k>=12: 31 (fc<=4 relaxed: 31);
  connected Tanner (components==1): 1 of 60 strict.
- shortlist tier counts: tier1=20 tier2=0.
- tanner_components computed exactly (union-find) for every
  shortlisted entry; cross-checked against [G:K], K=<AA^-1∪BB^-1>.

## Top 5 shortlist entries
- #1 tier1 C_24 ⋊_17 C_2 | n=96 k=16 w=5 fc=0+0 genG=True comp=4 anchor=None
- #2 tier1 C_12 ⋊_11 C_4 | n=96 k=12 w=4 fc=0+0 genG=True comp=6 anchor=None
- #3 tier1 C_24 ⋊_17 C_2 | n=96 k=12 w=4 fc=0+0 genG=True comp=6 anchor=None
- #4 tier1 C_6 ⋊_5 C_8 | n=96 k=12 w=4 fc=0+0 genG=True comp=6 anchor=None
- #5 tier1 C_8 ⋊_7 C_6 | n=96 k=12 w=4 fc=0+0 genG=True comp=6 anchor=None

## Diversity / ranking
- ranking: n_qubits asc, k desc, 4-cycles asc, w asc, generates_G
  true first, group name (mission: beat IBM Gross [[144,12,12]] at n<=200).
- diversity cap: at most 2 entries per distinct group (dedup key);
  shortlist spans 17 distinct groups (pool distinct: {0: 181}).

## Gates relaxed
- none: 43774 candidates passed all strict gates (w<=6, k>=12, fc=0).

## Caveats (honest)
- SCREENING ONLY: no certified circuit distance d_circ; distance/hook
  analysis deferred to the later exact solver (Astra).
- irreducible_degree_analysis is a consistency enumeration over divisor
  multisets, NOT a computed character table.
- subgroup enumeration and (A,B) enumeration are capped per group
  (deterministic, seeded); exact k is computed only for the capped
  ranked subset, so this is not an exhaustive search.
- dedup key (order, |G/G'|, class sizes, order profile) is an approximate
  isomorphism filter; some non-isomorphic groups may be merged.
- candidates with four_cycles_total>4 are never ranked (they cannot
  pass the gates even fully relaxed); exact k is computed only for
  the capped fc<=4 subset, so this is not an exhaustive search.
- generates_G=true does NOT imply a connected Tanner graph
  (components = [G:K], K=<AA^-1∪BB^-1>); exact component counts
  are reported per entry. Tier 2 entries are degenerate
  (disconnected, distance capped by small components).
- high-k anchored candidates can still have poor distance; this is a
  screening shortlist for the later exact distance solver only.
