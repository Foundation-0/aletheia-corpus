# 12h Math Collaborator Portals Pulse — Iteration 2 Report

UTC: 2026-12-15T22:22:14Z (state snapshot). Prior baseline: 2026-12-15T10:20:28Z (`pulse1`).
Method: unauthenticated public GitHub API (`gh` tokens for `ahrazzle`/`43therean`/`orda-aska`
all 401 invalid, same as Pulse 1). Public repos only (`type=public`, PRIV=0), zero `lake build`,
zero pushes, zero PRs created by this pulse. API rate remaining 12 at last call.

Counts: `1337isnot1337` 51 public / 38 non-fork, unchanged, 0 new / 0 gone.
`mgpai22` 155 public / 67 non-fork, unchanged, 0 new / 0 gone.
Only 3 repos have `pushed_at` after the baseline: `1337isnot1337/solved-conjectures`,
`1337isnot1337/alpoge-lean-deobfuscated`, `mgpai22/math`. All other 203 repos are untouched.

## 1. `1337isnot1337/solved-conjectures` — the 22:17:13Z push

`pushed_at=2026-12-15T22:17:13Z` is the `research` branch head commit, not a new `main` result.

### `main`: `7ab4f7d878` -> `dadaaae8c4a9` (+1 commit, PR #2571 merged 21:29:07Z)

Commit: "Move non-Lean data, verification receipts and retired pipeline files to release".
Per its own HISTORY entry, 1,236 files (35.9 MB) moved to release `repo-archives-2026-12-15`:
retired Frankl/six-speed data, `results/*/verification/` non-Markdown receipts, pipeline scripts.
Compare payload (300-file API cap): 281 removed, 19 modified, **0 added, 0 new `results/` dirs**.
All accepted Lean modules, catalogue results and rankings unchanged. **Results count stays 560.**
The only `results/` files touched are three `FORMALIZATION.md` link updates
(`alexandersson-graphical-dist`, `-parking-excedance`, `-transportation`).

### `research`: `8a6b5b6d71` (Pulse-1 head) -> `8548155064d4` (+16 commits, 11:19Z-22:17Z)

All 13 other non-main branches (`review/*`) are byte-identical to baseline. The 16 commits are
one Kelly-Ulam campaign in `research/kelly-ulam-colored-anchors/` plus one mega-move (#2570,
390 files out to the same release) and two Ivanov-credit commits. 12 new files, in order:

1. `773e321b` NEAR-EXTREMAL-CUBIC-VOLTAGE-RIGIDITY.md — cycle-space rigidity (follow-up to
   Pulse 1's REGULAR-LONG-VOLTAGE-RIGIDITY.md)
2. `dd6c517d` REGULAR-CARD-OVERLAP.md — regular-card extensions, exact switch deck overlap
3. `d958756b` MULTIROOT-PARITY-EXACT-OVERLAP.md — exact k-card overlap, spectral parity completions
4. `c5efa0b8` NAMED-ROOT-DELETION-TRADE-BOUND.md — exponential compression bound, named roots
5. `6d4f967e` ROOT-PERMUTATION-TRADE-BOUNDS.md — controlled/anonymous permutation extension
6. `fe467d73` ANONYMOUS-THREE-PORT-TRADE.md — anonymous Vandermonde trade, matching cards
7. `41176c79` ALTERNATING-PORT-LEAF-DECKS.md — A_t leaf decks, generalized spectra
8. `2a072e99` ORIENTED-SUBSET-PORT-CORES.md — oriented-subset compression of alternating cores
9. `480e94b2` TWIN-CORE-TWO-CARD-RECOVERY.md — recover twin cores from two cards + edge count
10. `1b6231fb` CORE-ORBIT-ROOT-CENSUS.md — arbitrary rooted attachments via core orbit census
11. `f551c590` NEAR-FULL-COSPECTRAL-OVERLAP.md — quantitative overlap + simultaneous spectra
12. `8548155` ALL-ORDERS-OVERLAP-RATE.md — every sufficiently large order, sharp template rate
    (`94c9e6ed` clarifies the port alternant; `5de46cdf`/`e9e06e18` add Ivanov credit)

Note: the sweep-1 `repos[]` list recorded research SHA `3de29aeee5e7`; Pulse 1's head
`8a6b5b6d71` is the verified ancestor of the current head (+16 clean compare). State file
now records `8548155064d4` and flags the stale value.

### K-11 full reads (anti-skim) + bare-operator structure

**ALL-ORDERS-OVERLAP-RATE.md (head, read in full).**
Stage A -> B: oriented-subset core order `b(t)=2^(t+3)+16t-12`, `t>=4`, A_t port action;
attach distinct consecutive leaf loads `m..m+t-1` plus `q` padding leaves at one intrinsically
recognizable top clone; partner by odd port permutation. Low-degree counts identify the missing
clone in any core card (restore orphaned leaves to it), so **no core-deletion card is common**;
top padding deletions cannot match port deletions (top load differs) nor each other (odd action
survives). Port leaf-deletion cards match iff decrementing load `x` creates a duplicate
(`x-1` already a load; signed histogram supports are disjoint per `x`), because the transposition
swap composes with the odd permutation to an even one. Exact unmatched count
`D = b(t)+q+S`, `S` = sum of least loads per maximal consecutive run. Spectra: augment word
span `W e_i` (`W` in core adjacency `B`, degree diagonal `Delta`) with `W e_*`; ordered-pair
transitivity of A_t (`t>=4`) makes all cross-Gram products index-independent, giving an orthogonal
map commuting with `B`, `Delta`, fixing `1` and `e_*` — hence equal adjacency, complement,
Laplacian and signless-Laplacian spectra. Induced counts agree through
`binom(t,2)+3t-4`, `t=floor(L-2log2 L)`, `L=log2 n`, via the alternating-polynomial degree bound.
Optimization: Euclidean division `n-b(t)-k=tm+q` (`k=binom(t,2)`) gives
`D = n/L + 2n*log2(L)/L^2 + O(n/L^2)` at **every** sufficiently large `n`; the matching template
lower bound follows from run sums `lx+binom(l,2)`, `l<=t`, `sum binom(l,2)<=binom(t,2)`, and
`min_x (x+4*2^-x) > -inf`. Scope is explicit: optimal only **within this selector template**;
no claim on other families, several decoration types, or core-card overlap. Prior art credited:
Ivanov arXiv:2608.11930 Thm 3.3/Cor 3.4 (even-port duplicate mechanism; refutes
Bowler-Brown-Fenner). Full-deck Kelly-Ulam unchanged.

**NEAR-FULL-COSPECTRAL-OVERLAP.md (read in full).** The `t`-sequence predecessor:
`n=b+tm+k`, exactly `n-b-m` common cards, same simultaneous-conjugacy proof (words in `B,Delta`,
Gram preservation under `W^T U`, prefixing by one letter; `1` fixed so `J` preserved; `t=3`
excluded because ordered-pair transitivity needs two unused ports). Rate `(1+o(1)) n/log2 n`
along `m=t*2^t` only; no optimality asserted there.

**NEAR-EXTREMAL-CUBIC-VOLTAGE-RIGIDITY.md (read in full).**
Stage A -> B: `d`-regular `X`, `d>=3`, binary signing, shortest odd cycle `D` of length `k>=9`,
defect `eps=3|V|-(d+1)k`; good = meets `D` in 3 positions, bad otherwise (`<=eps` bad by the
stability bound). Any two attachments of a bad component of size `s` project to cycle positions
at cyclic distance `<= r=s+3` (path through component + spokes has length `<=r`; if both arcs
were longer, parity with odd `D` is impossible; repeated endpoints handled as walks, length
`<k` walks decompose into shorter cycles over F2). Switching + spanning-tree normalization then
forces every signing vanishing on shorter cycles and on `D` to be balanced. Consequences:
if `k>2(s_max+3)`, cycle space = `<k` cycles + `D` (codimension 1, exactly 2 switching classes);
if `k>3(s_max+3)`, projections of each bad component lie in one arc of length `<=r` and the
signing has a geometric seam model (step/collapse + bounded routes). Stated next questions:
sharpness of the `k>3r` arc threshold for realizable defect components, and an effective
ordinary-deck certificate for the unique signing class when the base is not supplied.

### Open PRs on solved-conjectures: 24 (was 23)

Newest is #2569 (qqhgdkktu -> `research`, created 10:08:59Z, pre-baseline-push window but
post-snapshot). Maintainer self-PRs #2550-#2567 target `main`/`research` as before.
**Zero open PRs by `ahrazzle`** (or `orda-aska`/`43therean`). Closed-sorted page 1 shows only
maintainer merges #2571/#2570/#2553 and pre-snapshot items; no `ahrazzle` activity in window.

## 2. `1337isnot1337/alpoge-lean-deobfuscated`: `67362193af` -> `201beb48f37a`

Pushed 22:19:52Z. Compare ahead_by = 500 (API cap; payload holds 250 commits, 15:32Z-22:xxZ).
Authors in payload: Cinna Davis 137, sangxsh 38, Arihant Bansal 20, David Goldstick 15,
Adrián Vázquez 14, **shahid arifuddin 14**, Danil Pokulevskii 9, georgiiic 3.
Pattern is continuous merge traffic (#230-#390 range), not a single-topic push; no new branch
(1 branch total). Open PRs now 8 (was 4): 555tery x5 (Uniform Bombieri-Lang series #384-#389),
sangxsh #390, sparklesviii23 #383, georgiiic #382 — several already merged within minutes
(#382 merged 22:21:01Z). **Zero open PRs by `ahrazzle`.**
Closed page 1 (updated-sorted) shows `ahrazzle` PRs merged in-window, each with
`updated_at == merged_at` (no post-merge reply in-window): #378 (22:15:17Z, trace-coefficient
bounds in EffectiveShafarevich), #373 (21:40:04Z), #368 (21:18:20Z), #365 (21:05:58Z),
#360 (20:54:00Z), #356 (20:41:14Z), #352 (20:29:46Z), and more below the page. No action required.

## 3. Tracker PRs — replies/reviews requiring action: NONE

- `conway-99#6` ahrazzle: open, 0 comments / 0 review comments, updated 2026-11-19 (pre-snap).
- `conway-99#7`, `#8` orda-aska; `erdos-99#184` orda-aska: open, 0/0, updated 2026-12-12 (pre-snap).
- `verifier#1` 43therean: open, 1 comment / 16 review comments, updated 2026-11-28T17:16:14Z (pre-snap).
`unaddressed_maintainer_requests` stays 0. No new comments/reviews on our PRs in either
`solved-conjectures` or `alpoge-lean-deobfuscated` during the window (merged, not pending).

## 4. `mgpai22/math`: `6a6ba7b312` -> `92e9a438a857`, history rewritten

Pushed 17:32:03Z. Compare vs baseline SHA returns **404 "No common ancestor"** — main was
force-rewritten onto a new root (`38c7ac1a` "feat: initial"). 5 commits since snapshot:
`ebe09d0a` feat: add math-sprint and groemer-disks projects (fourteen sprint drafts, five disk
supplements; sole author Shishir Pai) -> `9f2a00cd` ci: publish to R2/shishirpai.com ->
`e09915f7` docs: link site/DOI -> `92e9a438` ci: publish every paper to shishirpai.com.
All other 154 `mgpai22` repos (incl. `pvsnp feat/gf3-binomial-solver@e250f96c`) untouched.

K-11 read: `groemer-disks/results/groemer-disks/README.md` in full. Stage A -> B: `n` points at
pairwise distance `>=2`; `L=floor(sqrt(12n-4))-2`, `D=(L+3)^2+3-12n`, `K=L+1` iff
`D=9^j(3m+2)` (Dickson 3-adic). Kernel proves `A+P+pi >= 2sqrt3(n-1)+(2-sqrt3)K+pi` (hull area
`A`, doubled perimeter `P`) for arbitrary finite real centers, with `n>=3` equality forcing a
side-2 equilateral tiling (`P=2K`); `n=121` is the first exceptional size, exact minimum
`74+203sqrt3+pi`; above `10^6`, sharpness is conditional on Dickson's theorem as a hypothesis
(`sharp_of_dickson`). Steiner-formula identification of the objective sits outside Lean.

**New open PR #1 by `ahrazzle`** (created 22:20:28Z, 0 comments): "feat(hexagon-forms):
formalize Gauss-reduced representatives and Dickson 3-adic obstructions", head
`ahrazzle/math-1@856ef788b0`, base `main`. This was **not** created by this pulse (zero PRs
here); local queue Rank 26 attributes it to the parallel LPI-96 lane (PR #1 queued, Stage-1
cert `14f0820e616f`). Flagging only because the baseline `outbound_policy` reads
`HOLD_NO_PR_OR_ISSUE_WITHOUT_PI_SIGNOFF` — reconcile on that lane, not here. No maintainer
reply exists yet, so nothing is actionable from this pulse.

## 5. Turn-0 interposition + Law-5 convergences (`Foundation-0/*` / `Moissanite-Labs/*`)

All three runs: `law5_guard=TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.
No exact-operator convergence is verified by the tool; hits are keyword-grade candidates.

| Item | Pillars | Matched primitives | Honest Law-5 reading |
|---|---|---|---|
| Kelly-Ulam all-orders | 1/7 pure_math_formal (2) | spectral_inertia_duality, asymptotic_complexity_constructivity | Candidate only. Operator core is A_t ordered-pair transitivity + Gram words in (B,Delta); no Foundation-0 card carries it (0 hits for cospectral/deck in operator atlas). Nearest local programme is Rank 26 sinc/Gram work — different operator, do not claim transfer. |
| Voltage rigidity | 1/7 pure_math_formal (1) | formal_lean_certificate | No exact match. Atlas "voltage" hits are voltage-gated morphogenesis (different sense) and an Fq Vandermonde slab (different: slab injectivity, not anonymous port trade). Keyword collision only. |
| Groemer disks | 2/7 architecture_silicon (1) + pure_math_formal (1) | fast_transform_fourier_hadamard (spurious), formal_lean_certificate | Strongest real convergence, but from local excavation, not the tool: CONV-C83-04/LPI-96 already certifies the sibling hexagon-forms Dickson descent (`24/24`, `x^2+3y^2+3z^2=D`, `D mod 3` wall) and lists groemer `Q(sqrt3)`/`R=(1+sqrt3)/2` as bridge B toward Foundation-0/incentre-lattices + point-charges packing. Groemer itself still needs its own exact-operator audit before any transfer claim. |

Top Law-5 candidates, ranked: (1) groemer/hexagon Dickson 3-adic descent <-> Foundation-0
packing lattices (already partially certified locally); (2) Kelly Gram-word conjugacy <->
verge-style Gram PSD certification technique (method analogy only, no shared operator);
(3) voltage F2 cycle-space codimension-1 rigidity <-> fibral-rigidity switching formalism
(shared F2 switching vocabulary, distinct objects). Everything else: obstruction/no-match.

## 6. Highest-EV contribution targets (no action taken this pulse)

1. **alpoge Leg 2/3** (queue Rank 29, `EXP-ALPOGE-OPENAI-DEC14-COLLAB-1`): ahrazzle PRs merge
   in minutes (7+ merged this window alone). Fastest unclaimed `Edition/` EntryPoint checks,
   then the Leg-3 2-point gauge bridge in `Foundation-0/math0`. Highest demonstrated velocity.
2. **mgpai22/math groemer-disks + hexagon-forms bridge** (Rank 26 / LPI-96): PR #1 already
   queued by the parallel lane awaiting mgpai22 review; groemer `sharp_of_dickson` hypothesis
   is the natural next exact-operator target. Respect the HOLD policy discrepancy noted above.
3. **solved-conjectures `research` Kelly-Ulam sequels**: the authors' own next questions —
   sharpness of `k>3r` local-arc threshold; effective deck certificate for the unique long
   signing without the base supplied; template-external rate improvement beyond
   `n/log2 n`. Contributions land as `research`-branch PRs (cf. open #2569/#2490).
4. **Tracker drain (low EV now)**: `conway-99#6` untouched since 2026-11-19; no maintainer
   signal in-window. Revisit only on activity.

## 7. State file + hygiene

`cartography/collaborator_portals_state.json` updated: snapshot `2026-12-15T22:22:14Z`,
new `pulse2` block, `solved-conjectures` main `dadaaae8c4` + research head + 12 new files,
`alpoge` main `201beb48f37a`, `mgpai22/math` main `92e9a438a857` (orphan rewrite recorded),
tracker `pulse2_checked_utc` with 0 new replies. `AUDIT_LOG.md` and
`EXPERIMENTATION_QUEUE.md` untouched (queue header already reads 12/25 open at 22:02Z via a
parallel update, so no slot was needed; nothing here is a genuinely novel row — groemer
already lives in Rank 26, Kelly-Ulam folds into the existing pulse thread).
Caveats: compare endpoints cap at 250-300 commits/files (alpoge `ahead_by=500` is a floor,
main/research file counts are cap-truncated but commit counts and per-commit fetches are exact);
merged alpoge PRs were assessed by counts/timestamps, not per-PR comment fetches.
