# Independent Adversarial Audit — Lonely Runner Spectrum Study (n ≥ 5, L ≤ 1/4)

Auditor: independent skeptical referee (zero-trust, read-only replay + zero-shared-code oracle).
Package: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/opus67_lrs5_audit` (mounted read-only; no file inside it was created, modified, or deleted).
Date: 2026-12-30.

## 1. OVERALL VERDICT

**PASS_WITH_FIXES**

The mathematics, the certificate verifier, the mutation harness, the 3-mode reproducibility
seal, and the novelty accounting are all sound. Every computational claim was re-derived
independently and matched exactly. There are **zero** mathematical, soundness, or
reproducibility blockers. The single required fix is a bibliographic cross-reference
off-by-one (B1). The remaining items are non-blocking exposition/coverage warnings.

Severity counts: **P0: 0 | P1: 0 | P2: 1** (B1) plus 4 non-blocking warnings.

## 2. THEOREM-BY-THEOREM TABLE

| Item (MANUSCRIPT.md) | Status | Novelty tag check |
|---|---|---|
| Conventions / dimension indexing (l.17) | PASS | matches GK §1.4 (l.136–149); diff `∀ i, v i ≠ 0`, repetitions allowed, reflection def — all confirmed in `pr13236.diff` l.84/91–92 |
| Background theorem acc V_d(n) (l.21, N0) | PASS | GK Thms 1.3–1.4, §§5–6 correct |
| Lemma 2.1 coalescing (l.76, N0) | PASS | GK Lemma 3.3 (l.331) + YGKB §11 lem:coalesce (l.865) correct |
| Lemma 2.2 codim-2 ≥ 1/4 (N0) | PASS | 3-speed bound + support argument sound |
| Contact calculation (l.64, N0) | PASS (math) / DEFECT (citation) | content = YGKB lem:zon/prop:contact/lem:three; numbers off by one → B1 |
| Reduced-basis bound A≤16, s≥3, 3,276 pairs (§3) | PASS | independently re-enumerated = 3,276 exactly |
| Segment lemma / boxes / character census (§4) | PASS | facet inequalities sound; 492,793 leaves re-counted |
| 5 outcome branches (grid/improper/support/graph/point) | PASS | each criterion mathematically valid; no branch hides a proper L<1/4 subtorus |
| Lemma 5.1 triangle decomposition (l.183, N0) | PASS | YGKB Lemma 8.3 = lem:U2cells (l.520) correct; verifier certifies all 6 floor patterns |
| Lemma 5.2 unbounded graph family F_{p,q} (N2_provisional) | PASS | L=M/(4M+1) confirmed by independent exact oracle on 39 pairs; M≥2 proven; not in sources (YGKB only T⁴ mod-3) |
| Lemma 5.3 even/odd families, 3/14 absent (N0/N1) | PASS (math) | (1,2,3,4M)=M/(4M+1) exact M=1..8; Fan–Sun odd family exact; minor wording W1/W2 |
| Lemma 6.1 six-coordinate mod-2 (N2_provisional) | PASS | 1,218 spanning multisets, 0 survivors re-confirmed; not in sources |
| Lemma 7.1 explicit accumulation sequence (N1) | PASS | peak identities symbolically + independently checked |
| Lemma 7.2 acc V_d ⊆ V_{d+1} (l.256, N0) | PASS | GK Thm 1.4 correct |
| Theorem A codim-3 classification (N2_provisional) | PASS | beyond YGKB Thm 1.7 (planes <2/9 only); genuinely new |
| Theorem B order-(n−4) derivative on (0,1/4] (N2_provisional) | PASS | distinct from YGKB cor:acc3 (order n−3, full range); new |
| Prop 8.1 repeated-speed reduction (N1) | PASS | Bézout/order argument sound; separated-pair lemma checked |
| Prop 9.1 plane census 25,038 / 78 values (N1) | PASS | covering certificate sound; all P values ⊂ circle values |
| Final spectrum {1/4} ∪ {m/(4m+2): m≥2, m≠3} | PASS | m=2M embeds graph family; 3/14 genuinely absent; 1/4 attained in all three sets |
| Prior-art / N0–N2 accounting (§1, survey) | PASS | n≥5 Conj 1.5 open per survey; no N2 claim already proved in staged sources |

## 3. BLOCKERS

**B1 (P2, citation integrity — must fix before release).**
`MANUSCRIPT.md:64` cites "[YGKB, §12, **Lemma 12.3, Proposition 12.4 and Lemma 12.5**]" for the
zonotope/contact/three-runner calculation. In the staged source `sources/arxiv_2610_40694/barely_lonely_runners.tex`
the `remark` environment shares the theorem counter (preamble l.16), and §12 contains
`rem:distinct` (l.1001) between `thm:full` and `cor:full`. The actual numbers are therefore:
- `lem:zon` (l.1024) = **Lemma 12.4** (not 12.3),
- `prop:contact` (l.1039) = **Proposition 12.5** (not 12.4),
- `lem:three` (l.1075) = **Lemma 12.6** (not 12.5).

Fix: change the three numbers at `MANUSCRIPT.md:64` to 12.4 / 12.5 / 12.6. The mathematical
content cited is correct and present; only the cross-reference numbers are wrong. (The
"Lemma 8.3" citation at l.183 is correct: `lem:U2cells` at l.520 is Lemma 8.3.)

No other blockers. In particular: no mathematical gap, no false mathematical assertion,
no soundness flaw in any of the 5 outcome branches, no read-only violation, no
reproducibility failure.

## 4. WARNINGS (non-blocking)

**W1 (exposition).** `MANUSCRIPT.md:213` (Lemma 5.3, even family): "Thus $d\le t\le1/4$".
The upper bound `t ≤ 1/4` does not follow from the preceding lines (one gets `d ≤ 1/4` and
`t ≤ (1−d)/3`, and `t` can exceed 1/4, e.g. k=1, d=0.21, t=0.26 satisfies the first three
coordinate constraints). The *conclusion* `‖4kt‖ ≤ 4k(1/4−d) < d` is nevertheless correct
(it uses `3t ≤ 1−d`, which forces `4kt` within `4k(1/4−d)` of the integer k). Suggested fix:
replace "Thus d ≤ t ≤ 1/4" by "Thus d ≤ 1/4, and 4kt lies within 4k(1/4−d) of k". No
soundness impact.

**W2 (exposition).** `MANUSCRIPT.md:215`: "the ledger certifies (1,7,8,15) at 7/22". The
value is **5/22**; 7/22 is the maximizing *time* (`witnesses.txt:342` = `L 1 7 8 15 5 22 7 22`).
Correct if "at" denotes the time, but ambiguous; recommend "with value 5/22, attained at
time 7/22".

**W3 (citation scope).** `MANUSCRIPT.md:17`: "Its `derivedSet` uses ordinary accumulation of
distinct values." `derivedSet` is imported from `FormalConjecturesUtil` (`pr13236.diff:25`)
and its definition is **not staged** in the package, so this specific description cannot be
verified from the supplied sources. The reflection-equivalence lemma
(`derivedSet_lonelyRunnerSpectrum_iff`, diff l.128) is consistent with the standard derived
set. Recommend staging the util definition or softening the claim.

**W4 (mutation coverage).** Several natural mutations are *equivalent mutants* on the
certified data and are not negatively controlled by the existing suite (see §5.3): the
`is_graph` mod-4 constant (l.318), the redundant `segment-facets` validation (l.257), the
`witness` `==` vs `>=` (l.41), and the `interval` cover-continuity strictness (l.60). The
shipped checks are correct and each value is independently pinned by the covering checks,
so this is not a soundness gap; adding data-sensitive negative controls for these constants
would harden the suite.

## 5. INDEPENDENT CHECK RECEIPT

All commands run with `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` inside the read-only
directory. Independent oracles run fully in memory via `python3 -I -B - << 'PY'`.

### 5.1 Replayed package commands (exact exit codes)
| Command | Exit | Result |
|---|---|---|
| `sha256sum -c SHA256SUMS.txt` | 0 | 12/12 OK |
| `python3 -I -B verify_lonely_runner_spectrum.py --check` | 0 | transcript `88bfd0fc…7f21b` |
| `python3 -I -B mutate_lonely_runner_spectrum.py --check` | 0 | total 322, survivors 0, misattributed 0 |
| `python3 -I -B run_r4.py --check` | 0 | "PASS 3 modes, byte parity, checksums, 322 mutants rejected" |

Recomputed verifier counts (match manuscript §4 and R4_RECEIPT exactly):
- flags: parents **3,276**, grid **344,575**, improper **15,678**, support **53,494**, graph **136**, point **78,910** (sum of leaves = **492,793**).
- box: lines **1,745**, extras **24**, intervals **67,878**, planes **25,038**, values **78**, covers **797,767**.
- check-binding: **68** named sites, **1,185,527** successful invocations (sum of `HITS`), matching the manuscript §9 claim.

Seal cross-checks:
- verify stdout SHA-256 = `860b7b3e7afc3217bb13f2b5296f6614c51be8e76eeb6b77d472768d2f1f4763` = `R4_RECEIPT.output_hashes[0]`.
- mutate stdout SHA-256 = `70083c1334416c378764858a1899abfee5bde19e0c1f70c2be9299e039174fbc` = `R4_RECEIPT.output_hashes[1]`.
- `witnesses.txt` SHA-256 = `56d8240a…cbc23d` = verifier `BOX` constant.
- Direct 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`) verify stdout: **byte-identical** (PARITY_OK).
- Bytecode: `*.pyc` count = **0**; no `__pycache__` created (read-only respected).

### 5.2 Zero-shared-code independent oracle (pure stdlib, exact Fraction/integer)
- **M ≥ 2:** over all (p,q) ≠ (0,0) with |p|,|q| ≤ 30, min M = **2** (at (−1,−1)); **M = 1 never occurs**. Confirms Lemma 5.2.
- **Plane family formula:** independent exact maximizer (3-active-branch + half-integer vertex enumeration) on **39** (p,q) pairs (boundary, sign-flipped, collinear, M=2 and M≥2): L = M/(4M+1) on **39/39**, zero mismatches.
- **(1,2,3,4M):** exact rational-grid maximum = M/(4M+1) for **M = 1..8** (not strictly larger).
- **L ledger:** all **1,745** circles re-optimized exactly; claimed value AND witness time correct on **1,745/1,745** (0 bad).
- **E ledger:** all **24** extra circles correct on **24/24**.
- **P ledger:** all **25,038** plane points attain the claimed value exactly; every claimed value lies in the certified circle-value set; all row sets rank 2; no all-zero rows (**0** failures). Independent exact plane upper bound re-checked on a random sample of **25** P lines: **25/25** exact.
- **Parity census:** independently re-enumerated **1,218** spanning 6-multisets of F₂³; **0** pass the exception rule (matches Lemma 6.1 / verifier).
- **Reduced-basis count:** independent re-enumeration of parents = **3,276** exactly (with the K=0 sign tie-break; 3,591 without it, the 315 difference being the double-counted K=0 pairs). Confirms exhaustiveness of the normalization.
- The verifier **exhaustively re-reads and re-checks** `witnesses.txt` (regenerates all L/E/P keys, re-runs `interval`/`plane` covering, re-checks each grid witness against the actual rows, and binds the byte hash); it does not trust precomputed flags.

### 5.3 Extra adversarial mutations (in-memory, NOT in the existing suite)
Method: patch verifier source text, `exec` in isolated namespace, call `audit()`.
| Mutation | Outcome |
|---|---|
| M1 support threshold `>=3`→`>=4` (l.353) | **caught** — Invalid `flag-counts` |
| M4 drop saturation `gcd(*minors)!=1` (l.218) | **caught** — Invalid `pivot` |
| M6 special cap 30→29 (l.176) | **caught** — Invalid `ball-cutoff` |
| M7 parity allow 2 exceptions (l.487) | **caught** — Invalid `parity-elimination` |
| M8 cert formula `(c+m-1)//m`→`(c+m-2)//m` (l.288) | **caught** — Invalid `segment-facets` |
| M9 grid `all`→`any` (l.296) | **caught** — Invalid `grid-point` |
| M2 is_graph mod4→mod2 (l.318) | survived — **equivalent mutant** (output byte-identical; ordinary rows primitive ⇒ no both-even row) |
| M3 segment-facets `2*d`→`d` (l.257) | survived — **equivalent mutant** (cert value computed by separate formula; output identical) |
| M5 witness `==`→`>=` (l.41) | survived — **equivalent mutant** (covering checks pin exact value; output identical) |
| M10 interval cover `lo>right`→`lo>right+1` (l.60) | survived — **equivalent mutant** (no near-gaps in data; output identical) |

All survivors were verified to produce **byte-identical** output to baseline (hence semantically
inert on the certified data, not soundness holes). The detectable mutations confirm the
verifier's checks are non-vacuous: the redundant `segment-facets` and the independent
`grid-point` recheck both fire on real corruption.

### 5.4 CLI strictness (independent spot checks)
`verify --check --check`, `verify --bogus`, `verify --check=1`, `verify -c`,
`run_r4 --write --check`, `run_r4 --nope`, `mutate --check --check`, `search --zzz`:
**all exit 2, zero tracebacks**. `mutate` propagates `-O` and `-W error` to CLI children
(confirmed by source l.~ and by run_r4 3-mode parity).

### 5.5 Source / prior-art verification
- Read in full: `MANUSCRIPT.md` (319 l.), `verify_lonely_runner_spectrum.py` (607 l., in halves 1–320 / 321–607), `mutate_lonely_runner_spectrum.py`, `run_r4.py`, `search_lonely_runner_spectrum.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`, `sources/2304.01462.tex` (687 l.), `sources/arxiv_2610_40694/barely_lonely_runners.tex` (2,458 l.), `sources/pr13236.diff` (175 l.), `sources/PRIOR_ART_SURVEY.md`; sampled `witnesses.txt` head/tail + targeted lines.
- `pr13236.diff`: both `lonely_runner_spectrum_derivedSet_small` (l.160–162) and `lonely_runner_spectrum_derivedSet` (l.171–173) end in `sorry` — manuscript's "placeholders" claim accurate; no Lean verification claimed.
- YGKB Theorem 1.7 = five speeds <2/9 (l.154); Theorem 1.8 = codim-two / acc S(4)=S(3) (l.163); Theorems 1.1–1.2 = four-speed classification/values (l.79/96). Manuscript's N2_provisional claims (Theorem A, Theorem B, Lemma 5.2, Lemma 6.1) are **not** proved in the staged sources; YGKB rem:five (l.1269) explicitly states the codim-two method does not extend to T⁵, supporting novelty.
- GK Conjecture 1.5 = `conj:main-equality` (l.175); Lemma 3.3 = `lem:BHK` (l.331); Proposition 8.1 = `prop:0.14` (7/50). All manuscript GK citations verified accurate.

## 6. RELEASE RECOMMENDATION

**Release after applying B1** (correct the three §12 cross-reference numbers at
`MANUSCRIPT.md:64` to Lemma 12.4 / Proposition 12.5 / Lemma 12.6). Optionally address W1–W3
(exposition/citation scope) and consider W4 (extra negative controls) for hardening.

The core deliverables — the codimension-three classification below 1/4 (Theorem A), the
order-(n−4) derived-set identification on (0,1/4] (Theorem B), the exact graph-family
formula, the 492,793-character certificate census, and the standalone verifier with its
3-mode byte-parity seal — are mathematically sound, independently reproduced, and correctly
attributed. No mathematical or reproducibility defect was found.
