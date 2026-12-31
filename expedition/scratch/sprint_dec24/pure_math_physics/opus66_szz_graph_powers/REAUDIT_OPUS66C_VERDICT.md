VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 0 | P2: 3

Independent blinded read-only re-audit of `szz_powers_reaudit_c` (small-class graph powers &
hereditary closure). Zero mathematical-soundness or reproducibility blockers. Three minor P2
polish items (two manuscript exposition gaps, one verifier comment inaccuracy) are listed with
exact surgical fixes. All replays, all pinned counts, all 74 mutants, the 3-mode R4 parity, and
three independent zero-shared-code adversarial check families passed from scratch.

Audit date: 30 Dec 2026. Auditor: independent, read-only inside the snapshot; all Python invoked
as `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`; independent scripts lived in `/tmp` only
(`/tmp/reaudit_indep.py`, `/tmp/reaudit_judge_probe.py`); zero artifacts created in the snapshot
(final `sha256sum -c` re-verified 6/6 OK; `find` shows no new files, 0 `__pycache__`/`*.pyc`).

---

## 1. Coverage manifest (exact files and slices read)

| File | Lines | Read |
|---|---|---|
| MANUSCRIPT.md | 253 | full (1–253, single <=500 slice) |
| SUMMARY.md | 87 | full |
| verify_szz_powers.py | 1002 | full (1–500, 501–1002) |
| mutate_szz_powers.py | 311 | full |
| run_r4.py | 291 | full |
| R4_RECEIPT.json | 124 | full |
| SHA256SUMS.txt | 6 | full |
| sources/zenodo_25143900/rec.json | 1 (JSON) | full |
| sources/arxiv_2611.15299/tex/main.tex | 1080 | targeted: 156–190, 286–325 + full-file greps (numbering, quotations) |
| sources/arxiv_2611.15299/tex/preamble.tex | — | grep: theorem-counter definitions (127–144) |
| sources/arxiv_2611.15299/p.txt | — | grep: compiled numbering (Theorem 1, Props 2/3, Problem 8) |
| sources/arxiv_2611.15299/abs.html | — | grep: citation metadata (title/authors/date/id) |

Primary-source checks (not full reads): quotation and numbering integrity only; the [SZZ] proof
itself is explicitly out of scope (MANUSCRIPT.md:252 inherits it as a black box, disclosed).

## 2. Exact replay outputs

| Check | Command | Result |
|---|---|---|
| Manifest | `sha256sum -c SHA256SUMS.txt` | 6/6 `OK`, rc=0 (re-verified again at audit end) |
| Verifier | `python3 -I -B verify_szz_powers.py` | rc=0; 20 `PASS` lines; `ALL PASS: 20 checks, 513841 cases`; wall 1.65 s |
| Mutants | `python3 -I -B mutate_szz_powers.py` | rc=0; `PASS: 74 mutants, {"BAD_ANCHOR": 0, "CRASHED": 0, "INCONSISTENT": 0, "KILLED": 74, "MISATTRIBUTED": 0, "SURVIVED": 0}`; wall 11.96 s |
| R4 parity | `python3 -I -B run_r4.py --check` | rc=0; `R4 check PASS (runs PASS, receipt match True, sums match True)`; wall 49.46 s; 3x parity across `-I -B`, `-I -O -B`, `-I -B -W error` for text and `--json` of both scripts |
| CLI probes | `--bogus` and `-h --bogus` on all 3 scripts | 6/6 rc=2, empty stderr, `usage:` on stdout |

Pinned per-check counts reproduced exactly (receipt `R4_RECEIPT.json` vs live run):
decode 167008, relabel 2048, partitions 1830, auxiliary 5783, binomial_sum 3075,
subdivision_power 216, closure 59, forest_bound 64, first_moment 296, case_one 32608,
case_two 3091, dyadic_sum 4005, edge_moments 518, traces 6420, upper_distinct 2368,
falling 2400, constants 3055, fixed_r_threshold 21943, branch_split 257036,
subprocess_rules 18. Sum = 513841 (independently re-added). Mutation kinds 53 semantic +
20 pinned_count + 1 manifest = 74 (receipt, live `--check` validation, and SEMANTIC list
count in mutate_szz_powers.py:35–140 all agree). AST hygiene live-scanned by `run_r4.py`:
0 asserts, 0 floats, 0 complex, 0 float/complex calls, 0 true division in all 3 scripts.

## 3. Mathematical proof audit

### 3.1 Proposition 9 (MANUSCRIPT.md:192–218) — SOUND, endpoint exact

Encoding (196–204): A = retained branch vertices, b full edges, bℓ+a ≤ N (6) holds because
inner vertices of distinct edges are disjoint. Deleting the û–first-inner edge of each full
edge (û = smaller label) makes F′ a forest: every maximal inner run touches A at most once
(two ends ⇒ full ⇒ one edge deleted); inner degree ≤ 2 and no shared inner vertices exclude
pure-inner cycles; any cycle through A would contain a run adjacent to two A-vertices.
Recovery F = F′ ∪ {{l, m(l)}} is exact; forests ≤ (N+1)^{N−1} via the Cayley injection
(add N+1 adjacent to each component minimum). Choices (A,L,m) ≤ C(N,a)·2^N·a^{⌊(N−a)/ℓ⌋}
for a ≥ 1 (a^b monotone since a ≥ 1); Σ_a C(N,a) ≤ 2^N gives (7) with 4^N; a=0 absorbed
since max_a ≥ N^0 = 1. **Independently brute-verified**: 101,155 embeddings over ALL hosts
J on ≤ N vertices (N=1..4, ℓ=1..3) each forest-encoded and recovered exactly; class sizes
≤ (7); forest counts ≤ (N+1)^{N−1} by exhaustive enumeration (check a6 below).

Elementary facts (206): (1+1/n)^n ≤ 3 via Σ1/k! < 3; N^N ≤ 3^N N! by induction using
N^N/(N−1)^{N−1} = N(1+1/(N−1))^{N−1} ≤ 3N; (N+1)^{N−1} ≤ 3N^{N−1}. No Stirling anywhere
in Prop 9 — no Stirling gap. Prefactor (8): 4^N(N+1)^{N−1} ≤ 3·4^N·N^{N−1} = (3/N)12^N N! ✓.

Case a ≤ N/M (212): needs N ≥ M (stated vacuous otherwise); a^{⌊(N−a)/ℓ⌋} ≤ (N/M)^{N/ℓ}
(base ≥ 1, exponent ≤ N/ℓ); (N/M)^{N/ℓ} ≤ (3/108)^N (N!)^{1/ℓ} since N^{N/ℓ} ≤ 3^N(N!)^{1/ℓ}
⟺ N^N ≤ 3^{Nℓ}N! (weaker than the elementary fact). Combined base 12·3/108 = 1/3 exactly;
contribution (3^{1−N}/N)(N!)^{1+1/ℓ} ≤ (N!)^{1+1/ℓ} since 3 ≤ N·3^N for N ≥ 1 ✓.

Case a > N/M (214): a ≥ ⌊N/M⌋+1 ⇒ N−a ≤ N−⌊N/M⌋−1 < N(1−1/M) (exact integer form
(N−a)M < N(M−1) ⟺ aM > N, checked for all a, N=2..400, ℓ=1..4). a^{⌊(N−a)/ℓ⌋} ≤ N^{(N−a)/ℓ}
< N^{N/ℓ}·N^{−N/(Mℓ)} ≤ 3^N·N^{−N/(Mℓ)}·(N!)^{1/ℓ}; N=1 trivial (|𝒮_ℓ|_1 = 1).
**No off-by-one**: N^{−N/(Mℓ)} = (N^{−1/(Mℓ)})^N exactly, so the combined per-N base is
36·N^{−1/(Mℓ)} ≤ 1/3 ⟺ N^{1/(Mℓ)} ≥ 108 ⟺ N ≥ 108^{Mℓ}. M = 108^ℓ absorbs 4 (encoding)
× 3 (forest prefactor) × 3 (N^N bound) = 36 with a full factor-3 margin in case 1 and the
N^{-1/(Mℓ)} damping in case 2. **No hidden exponential factor.** N₀(ℓ) = max{3, 108^{Mℓ}}
(216) is a valid sufficient threshold (conservative; the max{3,…} is harmless); smaller N
absorbed via 2^{N²}. Verified exactly: N₀ = M^M identity (ℓ=1,2 by direct big-int equality,
ℓ=3 via cached M^M, ℓ=4 via the exponent law checked on small instances); boundary
107^t < 108^t < 109^t at t = Mℓ for ℓ=1,2 and t=1..6; ℓ=4 case-1 reduces exactly to M ≤ N
(M^N has ~460 MB, so the exact monotone reduction is used instead of expansion).

Universality (194): dist_G(u,v) = (ℓ+1)dist_J(u,v) on branches (each J-hop costs ℓ+1; no
shortcuts); independently BFS-verified for all hosts h ≤ 4, ℓ=1..3, including unreachable
pairs; G^{(ℓ+1)}[V(J)] = J ⇒ closure contains every finite graph ✓. Quantifier order
∀δ>0 ∃r≥2 ∃𝒞 (218) with ℓ = ⌈1/δ⌉, r = ℓ+1 ✓.

### 3.2 Proposition 10 (MANUSCRIPT.md:220–240) — SOUND

Feasibility: b = ⌈m log m⌉ ≤ C(m,2) for large m; independently confirmed b=107 at m=31 and
b=60 at m=20 using rational e-bounds (e_hi^{106} < 31^{31} ≤ e_lo^{107}, etc.). Minimal
realization G_J: hereditary deletion preserves 𝒞-membership; distances only increase, so
minimality ⇒ every w ∈ S breaks some terminal pair (u,v) with dist ≤ r ⇒ w on EVERY
shortest u–v path (226) ✓. Rigidity: w is the unique vertex x with d(u,x)=i, d(x,v)=L−i
(any such x lies on a shortest path, which must contain w at position i) ⇒ terminal-fixing
automorphisms fix S pointwise ⇒ s! distinct labellings; different J disjoint (228) ✓.
Counting inequality and Stirling asymptotics (230–238): LHS = (1−o(1))b log b; at s=(r−1)b,
log RHS ≤ (1+δ)(r−1)b log b − (r−1)b log b + o(b log b) = δ(r−1)b log b + o(...) ⇒
δ ≥ 1/(r−1) ✓. The −s log s subtraction at the dominant term is essential and present.
Two implicit steps are correct but unstated (P2-2 below): V(G_J)=T_J∪S (else a deletable
vertex contradicts minimality), and monotonicity of (1+δ)(m+s)log(m+s) − s log s in s for
δ ≥ 0 (derivative (1+δ)log(m+s) − log s + δ ≥ δ log s + δ ≥ 0). Sharp threshold δ=1/(r−1)
(240) combining Props 9/10 ✓; r=2 ⇒ δ≥1 ⇒ (n!)^{3/2} impossible ✓.
Finite structural checks (deletion-minimality, essentiality, uniqueness-rigidity, s≤(r−1)b
with tight witness) replayed over all graphs ≤ 5 vertices, r ∈ {2,3,4}: 21,943 cases PASS.
Note: at m=20 the δ=0 inequality still HOLDS (finite-size effect; my independent computation
confirms) — the package correctly uses m=20 only as a monotonicity witness and m=31 for the
direction witness; no overclaim.

### 3.3 Remaining results — SOUND

- Lemma 2 (61–63): partition + injection φ + B₁-map encoding; B₂ pairs distinct (simple
  host); verified against direct generation N ≤ 4 (closure check, 59 cases) incl. the
  explicit B₁-map collision pair F1={(0,2),(0,3)}, F2={(0,2),(1,3)} (non-redundancy).
- Lemma 3 (65–67): union bound n^a p^b; exact n=4 check (296 cases).
- Lemma 4 (69–117): feasibility guard before (1) present (71); Case 1 deficit identity
  re-derived: true deficit − claimed RHS = τb − θ ≥ 0 exactly in Case 1; c₀ =
  2ε(1−ε)/(7−3ε) (91) re-derived and grid-checked (32,608 rational cases); Case 2 (95–113):
  a ≥ 2 guard present; log n ≤ (log a)(1+log₂ y) needs a ≥ 2 ✓; C₁ sup finite ✓;
  dyadic Σ y^{−τb/2} ≤ 1/(1−2^{−τ/2}) ✓; (5) re-derived exactly ((1+ε)(N−b)−u = εu);
  g(z) max M, γ choice, both b-regimes ✓; closing 4^N e^{−6N} e^{2N} = (4e^{−4})^N ≤ 4^{−N}
  since 16 < e⁴ ✓ (117).
- Lemma 5 (119–121): μ_n ≥ γ(n log n)^{1+ε}/4, Chebyshev 4/μ ≤ 16/(γn), dyadic sum
  32/(γ2^{i₀}) ≤ 1/4 ✓; exact binomial moments checked (518 cases).
- Theorem 1(a) (123–129): Markov 2^{−N}/4, union 1/4+1/4 ⇒ prob ≥ 1/2; trace count ≥ e(H_m);
  padding monotone; (γ/128) constant chain ✓ (m > n/2, log m ≥ (log n)/2, 4^{1+ε} ≤ 16).
  K=1 honesty (47): 7 bipartite labelled graphs on 3 vertices vs 6^{1+ε} < 7 — correct
  (8 graphs total, only K₃ non-bipartite; all 7 are induced subgraphs of 1-subdivisions).
- Theorem 1(b) (135–141): falling factorial (|B|/2)^t, N ≤ 3n log n, log N/log n ≤ 2+1/e,
  e^{2+1/e} < 11 (exact rational exp bounds, upper at 2+1/e_low with e_low < e — valid
  direction), |B| ≤ 2K(33 n log n)^{1+ε} ✓; 3,055 constant cases + 2,400 falling cases PASS.
- Lemma 6 (158–172): 𝒬 small via S(n,m)m! ≤ n!C(n−1,m−1) ≤ 2^n n! (1,830 cases n ≤ 60);
  K₂ collision for w ∈ A correctly handled (170), K = K₀r+1 (172); trace injectivity for
  w ∉ A and corrected bound checked (5,783 cases).
- Lemma 7 (174–184): W outside A, s ≤ Kn; d_{r+1} decode via d_r on A∪W (r ≥ 1 needed ✓);
  s! distinct labellings; Σ C(n+s,n)c^{n+s} ≤ (Kn+1)(2c)^{(K+1)n} (3,075 cases); decode
  checked on all graphs 3–5 vertices, r=1,2 (167,008 cases).
- Theorem 5 / Corollary 8 (149–156, 186–188): induction from 𝒟₁ small ✓; black-box use of
  [SZZ] main theorem disclosed (27, 252).

### 3.4 Citation integrity (primary sources)

- "We leave it as an open problem to close the gap between the upper and lower bounds."
  verbatim at sources/arxiv_2611.15299/tex/main.tex:184 ✓.
- Problem 8 statement verbatim: main.tex:317–319; compiled number confirmed p.txt:231 ✓.
- Propositions 2/3 statements: main.tex:172–180 (restatable); compiled numbers p.txt:107,
  p.txt:111/1334 ✓; shared theorem counter preamble.tex:127–134 ✓; [SZZ] Theorem 1
  (main theorem used as black box) p.txt:95 ✓.
- Hereditary-closure definition and "powers alone cannot increase the number of graphs":
  main.tex:311–314 ✓ matches MANUSCRIPT §1 / SUMMARY definition check.
- Metadata abs.html:39: title "Small classes have linear neighbourhood complexity",
  authors Sylvester/Zamaraev/Zhukovskii, date 2026/11/11, id 2611.15299, v1 ✓.
- rec.json: status 410, removal_reason "spam", removal_date 2026-12-18, citation
  "He, Z. (2026)... zenodo.25143900" ✓ matches MANUSCRIPT.md:11 and SUMMARY provenance;
  non-retrievability honestly disclosed.

### 3.5 Scope honesty

MANUSCRIPT.md:246 bold: "**These checks do not prove the asymptotic statements.**"
SUMMARY.md Limits repeat this; N0/N1/N2_provisional tags defined (25); Theorem 5 conditional
on [SZZ] preprint (27, 252); ε ≥ 1 lower bound not treated; FO-transform claim not assessed;
verifier docstrings disclose finite-grid limits (case_two constant chain NOT re-verified,
verify_szz_powers.py:392–393; branch_split asymptotic tail rests on written proof,
verify_szz_powers.py:757). No overclaiming found.

## 4. Independent zero-shared-code adversarial checks (all from scratch, /tmp only)

Script `/tmp/reaudit_indep.py` (pure stdlib, int/Fraction only, no bare asserts, no import of
any package code; final run rc=0, wall 28.8 s). Exact output:

```
PASS: a1 elementary facts n=1..600 (3 inequalities each)
PASS: a2 prefactor (8) N=1..600
PASS: a3 case a<=N/M exact forms ell=1..4 (ell=3 cached M^M; ell=4 exact M<=N)
PASS: a4 case a>N/M exponent drop + exact forms ell=1..4, N=2..400, all a
PASS: a5 closing constants, N0(ell)=max{3,108^(M ell)}=M^M, threshold boundaries
PASS: a6 brute-force (7) all hosts h<=N, ell=1..3, N=1..4; 101155 embeddings forest-encoded/recovered; forest counts <= (N+1)^(N-1)
PASS: a7 universality + exact branch distances ell=1..3, all hosts h<=4
PASS: a8 Prop10 b=ceil(m ln m) exact via rational e bounds; threshold directions
PASS: b1 (k+2)^48<=2^(256+k) and (1+j)^48<=2^(256+j) for k,j=0..5000
PASS: b2 turning point k0=67; ratio<=1 for all k>=k0 (monotone => all k>5000)
PASS: b3/b4/b5 boundaries, tail ratio, C1 role, exact maximizers j=68 / k=67
PASS: c0 independent judge rejects all synthetic false reports (13 cases)
  killed decode             rc=1 detail=decode mismatch
  killed branch_split       rc=1 detail=elementary (1+1/n)^n <= 3
  killed fixed_r_threshold  rc=1 detail=rigidity: path position not unique
  killed dyadic_sum         rc=1 detail=tail ratio
  killed subprocess_rules   rc=1 detail=subprocess rule: expected CRASHED, got KILLED
  killed closure            rc=1 detail=collision pair identical
PASS: c1 6/6 novel semantic mutants KILLED at assigned checks (independent judge)
PASS: c2 novel pinned-count mutant KILLED via case-count channel
PASS: c3 semantically equivalent rewrite SURVIVED (negative control)
PASS: c4 unmutated in-memory copy PASS rc=0, 20 checks / 513841 cases
INDEPENDENT CHECKS: ALL PASS (parts a, b, c)
```

(a) **Prop 9 a-split algebra & N₀(ℓ), ℓ=1..4** — independent ranges (n,N ≤ 600 vs package
400), independent exact integer forms, independent brute-force generation over ALL hosts
(not the package's clique shortcut), independent forest-encoding/recovery per embedding,
independent BFS universality, independent rational-e verification of b=⌈m ln m⌉ and the
Prop 10 direction witnesses. ℓ=3 handled via one cached 25.6-Mbit M^M anchor plus exact
monotonicity/product-law reductions (laws checked on small instances); ℓ=4 via the exact
M ≤ N reduction (M^N ≈ 460 MB not expanded). All PASS.

(b) **Non-dyadic (k+2)^48 ≤ 2^{256+k}** — recomputed k=0..5000 (package: 2000); exact
turning point k0=67 found by integer ratio test; tail ratio ≤ 1 for all k ≥ 67 up to 5000
plus exact monotonicity (k+3)(k+1) ≤ (k+2)² covering ALL k > 5000; proof role at ε=1/2
re-derived (τ=1/16, 32·(1+ε)=48, 32·8=256, C₁=2^8, reduction y ∈ [2^k,2^{k+1}));
boundaries j=70,71 and (72/71)^48 ≤ 2 re-verified. Exact maximizers: dyadic j=68,
non-dyadic k=67 (69^48 > 2·68^48 and 70^48 ≤ 2·69^48) — see P2-3. All PASS.

(c) **6 fresh novel semantic mutations + 1 novel pinned-count mutation**, injected into an
in-memory copy of verify_szz_powers.py, executed via stdin, judged by an independently
re-implemented strict judge (zero shared code). None of these replacements appears in the
package's SEMANTIC list:
1. decode witness radius `dr[u][w] <= 1` → `<= 2` (full-line anchor) — KILLED (decode).
2. branch_split elementary `(n+1)^n <= 3n^n` → `<= 2n^n` — KILLED at n=2 (9 > 8).
3. fixed_r_threshold rigidity `d[y][x] == L - i` → `== L - i + 1` — KILLED.
4. dyadic_sum tail ratio `Q(72,71)` → `Q(69,68)` ((69/68)^48 > 2 exactly) — KILLED.
5. subprocess_rules `rc not in (0,1)` → `(0,1,2)` (would false-KILL exit-2) — KILLED.
6. closure collision pair f2 → f1 (identical) — KILLED.
7. pinned `"decode": 167008` → `167009` — KILLED via case-count channel.
Negative controls: equivalent rewrite `hits = [0] * 7` → `[0] * (6+1)` SURVIVED (judge not
trigger-happy); unmutated in-memory copy PASS rc=0 with 20 checks / 513841 cases. My judge
also rejected all 13 synthetic false reports (exit-0-FAIL, exit-1-missing-status, malformed
JSON, null/array JSON, non-empty stderr, invalid UTF-8, bad rc, wrong name/channel).

**Direct probes of the package's own judging code** (`/tmp/reaudit_judge_probe.py`, rc=0):
25 extra adversarial cases beyond the built-in self-tests fed to `mutate_szz_powers.judge`
(12) and `run_r4.validate_child` (13): channel cross-contamination, empty detail, rc=-9,
nested-object status, UTF-8 BOM, trailing garbage, bool-as-int counts, float cases,
first_failure/detail set on PASS, self_test cases 17, results length 73, coverage flag false,
SURVIVED=1 tally — every bad case rejected, both positive controls clean, zero uncaught
exceptions. **No path to a false PASS or false KILLED found** in either judge: KILLED
requires rc=1 + empty stderr + strict-UTF-8 JSON object + status FAIL + first_failure ==
assigned check + kind-matching detail channel; SURVIVED requires rc=0 + PASS + counts dict;
validate_child additionally pins exact key sets, int types, and all pinned values.

## 5. Verifier / harness code audit

- verify_szz_powers.py: no bare asserts (need() raises Failure), no floats/complex/true
  division (live AST scan 0/0/0/0/0), exact `//` only where divisibility holds
  (factorial(m+s)//factorial(s)), exp_bounds tail = 2·term·x/terms valid for terms ≥ 2x
  with explicit guard and rejection tests; e^{2+1/e} < 11 via upper bound at 2+1/e_low
  (e_low < e ⇒ valid direction); N^N ≤ e_low^N N! stronger than claimed; case_two log₂
  proxy stronger than ln and disclosed as not re-verifying the γ,C₁,C₂,λ chain;
  fixed_r_threshold performs genuine vertex deletion + distance recomputation, uniqueness
  rigidity, greedy chosen paths, tight-witness requirement; branch_split grids exact;
  closure_count host K_{2N} sufficient (any F uses ≤ N branch vertices; S(J[retained])
  induces F) — cross-validated by my all-hosts brute force.
- mutate_szz_powers.py: anchor uniqueness enforced (BAD_ANCHOR), children via stdin only
  (no disk writes; verify script has no `__file__` dependency), flags propagated
  (-I -B, -O/-OO, -W error), timeout ⇒ CRASHED, kind inventory independently pinned and
  checked, coverage set-equality over all 20 checks, ok requires KILLED == 74 AND coverage
  AND kinds AND 18-case self-test.
- run_r4.py: 12 parity runs + 6 probes; byte-identical stdout across modes required;
  validate_child strict schema; receipt/sums text equality in --check; --write never
  invoked by this audit; hygiene scan + __pycache__ probe; deterministic output
  (sorted keys, ordered pool.map).

## 6. Release hygiene

- 0 personal home paths, 0 internal IDs/jargon in MANUSCRIPT.md/SUMMARY.md/scripts
  (grep for `/home/|shahid|aletheia|SOP-|szz_powers_reaudit`: only run_r4.py:259–260's own
  `__pycache__` detector strings). `#3658` is a public issue reference; N0/N1/N2_provisional
  are defined in-package tags.
- 0 `__pycache__`, 0 `*.pyc` (before and after all replays; `-B` everywhere).
- SHA256SUMS.txt covers exactly the 6 package files; third-party arXiv material stays under
  `sources/` (described honestly in MANUSCRIPT §0 / SUMMARY Files), not hashed or claimed
  for redistribution; inventory matches `find` exactly (incl. 5 tikz figures, 00README.json).
- Snapshot unmodified: final `sha256sum -c` 6/6 OK; no new files.

## 7. Findings

P0: NONE
P1: NONE

P2-1 — MANUSCRIPT.md:242 (remark "On a computation in the brief").
Evidence: "letting each of N−a others choose a pair gives about a^{2(N−a)} graphs up to
factors C^N". Independent choices may repeat a pair; two degree-2 vertices with identical
neighbourhoods cannot occur in an induced subgraph of a 1-subdivision of a SIMPLE graph
(they would force parallel edges), so only injective pair choices yield class members.
Impact: none on the conclusion — at a = N/log N the injective fraction is 1−o(1)
(exp(−O(log²N)), within C^N factors), so (N!)^{2−o(1)} and sharpness for ℓ=1 stand.
Fix: insert "distinct" ("letting each of N−a others choose a distinct pair") and one clause
noting repetitions leave the class and cost only a 1−o(1) factor at a = N/log N.

P2-2 — MANUSCRIPT.md:228 and 232 (Proposition 10 proof, two implicit steps).
Evidence: (i) "Each labelled realization has m+s vertices" (228) implicitly uses
V(G_J) = T_J ∪ S: any vertex outside T_J ∪ S lies on no chosen path, so deleting it
preserves all terminal distances ≤ r, contradicting minimality. (ii) "the dominant term is
at s = (r−1)b" (232) implicitly uses that h(s) = (1+δ)(m+s)log(m+s) − s log s is
nondecreasing for δ ≥ 0 (h′(s) = (1+δ)log(m+s) − log s + δ ≥ δ log s + δ ≥ 0 since
m+s ≥ s). Both steps are correct; the −s log s term at s=(r−1)b is essential (without it
r=2 would only give δ ≥ 0) and is present.
Fix: add one sentence for each (minimality ⇒ V = T ∪ S; h increasing for δ ≥ 0).

P2-3 — verify_szz_powers.py:459 (comment accuracy).
Evidence: comment "Inclusive vs strict boundary at the turning point j=70." The exact
maximizer of (1+j)^48/2^j is j=68 (69^48 > 2·68^48 and 70^48 ≤ 2·69^48, verified exactly),
and of (k+2)^48/2^k is k=67. All asserted inequalities (j=70,71 boundaries, tail ratio
(72/71)^48 ≤ 2, explicit k,j ≤ 2000) are TRUE and the tail coverage is valid, so this is
comment-only.
Fix: change the comment to "past the turning point (maximizer j=68; non-dyadic k=67)".

NEW P0/P1 DEFECTS: NONE.

## 8. Repair-verification matrix (package-declared repairs)

No prior-round finding list was supplied with this commission; the matrix below verifies the
repairs the package itself declares (SUMMARY.md "repaired proof", "corrected non-dyadic C1",
"repaired Lemma 6", feasibility guard) directly in the snapshot.

| Declared repair | Status | Evidence |
|---|---|---|
| Lemma 6 w∈A boundary, K = K₀r+1 | CLOSED | MANUSCRIPT.md:170–172 (K₂ example + corrected bound); verify_szz_powers.py check_auxiliary 5783 cases PASS; Lemma 7 uses W ⊆ V\A (176) |
| Case 2 feasibility guard before (1) | CLOSED | MANUSCRIPT.md:71, 95; check_case_two falling-factorial guard 160 cases PASS; closure/branch_split discard infeasible partitions |
| Non-dyadic C1 exponent (k+2)^48 ≤ 2^{256+k} | CLOSED | verify_szz_powers.py:456–463 (k ≤ 2000 + tail); independent k ≤ 5000 + exact monotone tail: ALL PASS |
| Prop 9 exact endpoint, no residual exponential | CLOSED | MANUSCRIPT.md:204–216; check_branch_split 257036 cases PASS; independent a-split/N₀ verification ℓ=1..4 ALL PASS |
| Prop 10 genuine minimal-realization checks | CLOSED | check_fixed_r_threshold 21943 cases PASS (deletion, essentiality, uniqueness rigidity, tight s=(r−1)b); independent b/direction witnesses PASS |
| Strict subprocess judging (no false PASS/KILLED) | CLOSED | judge_mutant/judge/validate_child code audit + 18/17-case self-tests replayed + 25 extra independent probes ALL PASS + 6 novel mutants KILLED |
| B1-map non-redundancy (closure) | CLOSED | collision pair F1/F2 at verify_szz_powers.py check_closure; factor effectiveness at N=4,6,7,8; my brute force confirms both graphs in class |

## 9. Conclusion

The two headline claims are mathematically sound as written: Proposition 9's elementary
branch-count a-split at M = 108^ℓ closes the endpoint O((N!)^{1+1/ℓ}) with no hidden
exponential, no Stirling, and no off-by-one (independently re-derived and brute-verified);
Proposition 10's deletion-minimality/rigidity counting gives the sharp fixed-r threshold
δ ≥ 1/(r−1). The exact suite is genuinely adversarial-resistant (74/74 package mutants plus
7/7 novel independent mutants killed, equivalent rewrite survives, all false-report paths
rejected), fully reproducible (SHA 6/6, 3-mode parity, receipt/sums match, clean CLI), and
honestly scoped. Only the three P2 polish items above remain; none affects soundness.

VERDICT: PASS_WITH_FIXES — P0: 0 | P1: 0 | P2: 3.
