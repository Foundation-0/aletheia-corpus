ALETHEIA-SCOPE: pure-lean

# Task: Frontier Extremal Combinatorics Strike on Huang–Rao Question 5.1 All-Ranks Gap-of-Three (`1337isnot1337/solved-conjectures#3519`)

## Problem Statement (Verbatim Open Problem — `0` Comments, `0` Open PRs)
Let $[n] = \{1, \dots, n\}$ and $\binom{[n]}{k}$ be the family of all $k$-element subsets of $[n]$. A family $\mathcal{F} \subseteq \binom{[n]}{k}$ is **intersecting** if $A \cap B \neq \emptyset$ for all $A, B \in \mathcal{F}$. Write $d_i(\mathcal{F}) := |\{A \in \mathcal{F} : i \in A\}|$ and order the degrees $d_1(\mathcal{F}) \ge d_2(\mathcal{F}) \ge \dots \ge d_n(\mathcal{F})$.

**Huang–Rao Question 5.1 (all-ranks gap-of-three, `arXiv:2602.01692v3` p. 12, `#3519`):**
> Does every intersecting family $\mathcal{F} \subseteq \binom{[n]}{k}$ with $k \ge 2$ and $n \ge 2k+3$ satisfy
> $$d_{k+2}(\mathcal{F}) \le \binom{n-2}{k-2}$$
> (equivalently: at most $k+1$ vertices have degree strictly greater than $\binom{n-2}{k-2}$)?

## Exact Prior Context (Cached Verbatim on Disk — Read First!)
Read these `T^0` sources in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/`:
- `CONJECTURES_WAVE3_T0_DOSSIER.md` (Section 1.1: verbatim `#3519`, `#3494`, Huang–Rao `arXiv:2602.01692v3` Theorems 1.1–1.6 & Examples 5.2–5.4)
- `hr3519_sources/HR3494_PROOF.md` (merged `#3494` proof for sufficiently large $k$ and $n \ge 2k+2$ — NO explicit starting rank!)
- `hr3519_sources/HR3494_REVIEW.md`
- `hr3519_sources/HR3494_FORMALIZATION.md`

**Crucial Known Facts:**
1. **At $n = 2k+2$ ($M = 2$), the bound FAILS** for $(k,n) \in \{(4,10), (5,12), (7,16)\}$ (Huang–Rao Examples 5.2–5.4, built from the $2$-$(6,3,2)$ design and the Fano plane $2$-$(7,3,1)$!).
2. **At $n = 2k+1$ ($M = 1$), the bound FAILS** for every odd $k \ge 3$ (and all sufficiently large $k$ of both parities by `#3494`).
3. **For each fixed $k$,** Frankl–Wang Theorem 1.9 (`arXiv:2511.15508v1`) covers $n \ge 3k^2$, and Huang–Rao Theorem 1.4 covers $n > 12k$ for sufficiently large $k$.
4. **`#3494` proved** the bound for $n \ge 2k+2$ for every *sufficiently large* $k$, giving no explicit starting rank $k_0$.
5. **The exact open question (`#3519`):** Does $M = 3$ ($n \ge 2k+3$) work for **EVERY** rank $k \ge 2$ — OR is there a counterexample at $n \ge 2k+3$ (refuting $M = 3$ and forcing $M^* \ge 4$)?

---

## Two-Pronged Adversarial Research Strategy (Falsify First, Then Prove!)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus55_huang_rao_3519/`

### Phase 1 · Aggressive Counterexample Hunt at $n \ge 2k+3$ (DO NOT ASSUME TRUE!)
Before trying to prove $M = 3$, aggressively try to **DISPROVE** it!
Why did $M = 2$ fail at $(4,10)$, $(5,12)$, and $(7,16)$? Every single counterexample at $n = 2k+2$ came from a **symmetric intersecting core / block design on a small set $S$ of size $v \ge k+2$** extended by all $k$-subsets containing a core block!
Test EVERY structured candidate family at $n = 2k+3$ (and $n = 2k+4, 2k+5, \dots$) in exact integer Python (`int` / `fractions.Fraction`):
1. **Symmetric intersecting cores on $S = [v]$ ($v \ge k+2$) extended to $[n]$:**
   - Given ANY intersecting family $\mathcal{G} \subseteq 2^{[v]}$ (e.g., projective planes $PG(2,q)$ for $q = 2, 3, 4, 5, \dots$; symmetric $2$-designs / biplanes / Hadamard designs $2$-$(11,5,2)$, $2$-$(11,6,3)$, $2$-$(7,3,1)$, $2$-$(6,3,2)$, $2$-$(15,7,3)$, $2$-$(16,6,2)$, $2$-$(19,9,4)$, $2$-$(23,11,5)$; Steiner systems; Paley / difference-set intersecting families; majority / weighted-threshold intersecting families on $[v]$; Hilton–Milner / Frankl / Erdős–Ko–Rado junta cores!), take its **upward closure in $\binom{[n]}{k}$**:
     $$\mathcal{F}(\mathcal{G}; k, n) := \{A \in \binom{[n]}{k} : \exists B \in \mathcal{G},\, B \subseteq A\}.$$
   - Because $\mathcal{G}$ is intersecting, $\mathcal{F}(\mathcal{G}; k, n)$ is AUTOMATICALLY intersecting, and if $\mathcal{G}$ is vertex-transitive on $[v]$ with $v \ge k+2$, then $d_1 = \dots = d_v = d_{k+2}(\mathcal{F})$!
   - Compute the **EXACT** degree $d_1(\mathcal{F}(\mathcal{G}; k, n))$ vs $\binom{n-2}{k-2}$ across a broad sweep of $(k, n)$ ($k = 2..30$, $n = 2k+3..3k^2$) for:
     - All projective planes $PG(2,q)$ ($v = q^2+q+1$, lines of size $q+1$) — CHECK $q = 2, 3, 4, 5, 7$! (Wait: for $q=2$, Fano plane on $v=7$ has $7$ triples; for $q=3$, $PG(2,3)$ on $v=13$ has $13$ lines of size $4$; for $q=4$, $PG(2,4)$ on $v=21$ has $21$ lines of size $5$!)
     - All small symmetric $2$-designs, quadratic-residue intersecting sets, $r$-wise intersecting cores, intersecting subfamilies of $\binom{[v]}{r}$ for $r \le k$, and shifted / junta-type intersecting families!
     - Also check **non-transitive cores** on $[k+2]$ (exact symmetric-group-reduced LP / integer linear program / greedy + exact branch-and-bound on $k=2, 3, 4, 5$)!
2. **IF YOU FIND A COUNTEREXAMPLE AT $n \ge 2k+3$:**
   - STOP and CELEBRATE — you have **REFUTED** `#3519` (`M = 3`) unconditionally!
   - Minimize $k$ and maximize the gap $m = n - 2k$ where counterexamples occur! Find the **largest $m$** achieved by counterexamples across all designs/constructions, check exact integer intersection and exact degree $d_{k+2}(\mathcal{F}) > \binom{n-2}{k-2}$, write a zero-float pure-stdlib certificate + verifier + independent rechecker + mutation suite (`3x R4` parity!), and determine the sharpest lower bound on the true universal $M^*$!

### Phase 2 · If NO Counterexample Exists at $n \ge 2k+3$ — Push to Exact Proof!
If your Phase 1 sweep finds ZERO counterexamples at $n \ge 2k+3$ (and illuminates how tight the extremal families at $n = 2k+3$ really are!):
1. **Exact Small-$(k,n)$ Resolution (`k = 2, 3, 4, ...`):**
   - For $k = 2$: prove $d_4(\mathcal{F}) \le 1$ for all $n \ge 5$ (trivial — every intersecting 2-graph is a star or triangle! Verify $k=2, n \ge 4$ explicitly!).
   - For $k = 3$: resolve ALL $n \ge 9$ (`n = 9..26` vs Frankl–Wang $n \ge 27$, OR prove $d_5(\mathcal{F}) \le n-2$ for ALL $n \ge 7$ / $n \ge 8$ / $n \ge 9$ directly via Hilton–Milner / Frankl 3-uniform intersecting classification!). Wait — every intersecting 3-uniform family with covering number $\tau(\mathcal{F}) \in \{1, 2, 3\}$ has a COMPLETE finite structural classification (Hilton–Milner + Fano plane $\tau=3$)! Check what the EXACT sharp threshold $n_0(3)$ is for $k=3$!
   - For $k = 4$: check the EXACT threshold for $k=4$ (`n = 10` fails by Example 5.2; what about `n = 11`? And `n = 12..47`?!). Can exact rational LP / shadow / covering-number classification + deletion induction settle ALL $n \ge 11$ for $k = 4$ (and $k = 5$ for $n \ge 13$)?!
2. **All-Ranks Structural Proof Attack (Make `#3494` Explicit OR New Direct Proof for All $k \ge 2, n \ge 2k+3$!):**
   - Analyze WHY `#3494` needed "sufficiently large $k$" (from `HR3494_PROOF.md`: `n <= 12k`, deletion `s = 242`, O'Donnell–Wimmer Cor. 1.2, hypergeometric tail $\eta = 1/30$).
   - Can you either:
     - **(Route A — Direct Elementary / Covering-Number / Shifting Proof):** Prove an **EXACT unconditional theorem** settling `#3519` for ALL $k \ge 2, n \ge 2k+3$ (or for an entire infinite explicit range such as ALL $k \ge k_0$ with small explicit $k_0$ + ALL small $k < k_0$, closing `#3519` completely!)?
     - **(Route B — Sharp Unconditional Quantitative Improvement):** If a full all-ranks proof hits a genuine wall on intermediate $k$, prove the strongest possible **unconditional exact theorems** (e.g., exact closure of $k = 2, 3, 4, 5$ for ALL $n \ge 2k+3$ + exact explicit quantitative improvement on $n \ge c \cdot k$ or explicit starting rank $k_0$ in `#3494`, OR exact characterization of the exact threshold $n_0(k)$ for small $k$ with exact rational LP/SDP/combinatorial certificates!).

---

## Mandatory Verification & Anti-Hallucination Discipline (Laws 3 & 4)
1. **ZERO-FLOAT PURE-STDLIB PYTHON (`int`, `fractions.Fraction`, `math.comb`, `math.gcd`):**
   - Every certificate, exact LP/SDP dual, counterexample check, or small-case exhaustive/branch-and-bound proof MUST be verified by pure-stdlib zero-float Python (`0` bare `assert`s, `0` `numpy`/`scipy`, `0` float rounding).
   - Write BOTH a primary verifier (`verify_hr3519_exact.py`), a completely independent zero-shared-code rechecker (`independent_recheck.py`), AND an adversarial mutation suite (`mutate_hr3519_exact.py`, `>= 100` targeted mutations across all algebraic/combinatorial/certificate checks, `100%` kill rate, `0` survivors).
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`) on all three scripts: `0` stderr bytes, byte-identical stdout, `R4.json`, plus `SHA256SUMS` (`sha256sum -c SHA256SUMS` exit `0`).
2. **Brutal Law-4 Honesty:**
   - Do NOT claim a proof of all $k \ge 2$ unless EVERY single $(k, n)$ with $k \ge 2, n \ge 2k+3$ is covered with zero gaps and every algebraic inequality in the proof is verified rigorously (and checked numerically/symbolically across boundary cases!).
   - If you find a counterexample at $n \ge 2k+3$: double-check intersection pairwise on EVERY pair of $k$-sets in $\mathcal{F}$ (or prove pairwise intersection on the core $\mathcal{G}$ rigorously AND verify exact degree $d_{k+2}(\mathcal{F}) > \binom{n-2}{k-2}$ with exact `int` arithmetic!).
   - Explicitly record novelty tag (`N0` / `N1_provisional` / `N2_provisional`), exact prior-art check (`PRIOR_ART_HR3519.md`), and honest scope limits.
3. **Final Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus55_huang_rao_3519/OPUS55_HR3519_REPORT.md` with clear verdict (`REFUTED` with exact minimal counterexample + $M^*$ lower bound, OR `PROVED` all-ranks, OR `PARTIAL` with exact proved theorems + exact open residual gap), complete proof/counterexample details, exact tables, mutation & R4 parity receipts, and zero `/home/<user>` host paths in release artifacts.
