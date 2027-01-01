# Zenodo 25838980 Audit Harvest Receipt — Scout 7A

**Target:** Roy D. Herbert, "Continuity and the Birch–Swinnerton-Dyer Problem", Zenodo record 25838980 (DOI 10.5281/zenodo.25838980, CC-BY-4.0, preprint, published 2026-12-31, ORCID 0009-0001-2132-2194).
**Archive:** `scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_files/repro/` (extracted from `Continuity_BSD_Reproducibility.zip`).
**Environment:** g++ 16.2.1 (GCC), Python 3.14.8, Linux x86-64.
**Date of audit:** 2026-12-31 (session date). All work confined to the scratch directory; no git-tracked files touched.

---

## 1. SHA-256 manifest verification

`sha256sum -c SHA256SUMS.txt` run inside `zenodo_files/repro/`:

- **14 of 14 listed entries: OK. Zero mismatches.**
- Coverage gap (minor): `README.txt` and `SHA256SUMS.txt` itself are **not** listed in the manifest, so they are unverified by it.
- Provenance note: the record-level PDF (`zenodo_files/Continuity_and_the_BSD_Problem.pdf`, 494,083 B, md5 matches Zenodo record) differs from the zip-internal PDF (`repro/Continuity_and_the_BSD_Problem.pdf`, 437,626 B) covered by the manifest. Two distinct PDF builds ship in the same record; the manifest covers only the zip-internal one.

## 2. Document summaries

**README.txt** — States this is a pre-certification research manuscript; "general strong BSD is not proved here." Documents the 5 C++20 audits as unchanged, gives the reproduce loop (`c++ -std=c++20 -O2 -Wall -Wextra -pedantic`, diff against `.txt`), and points to checkpoint section J, which "distinguishes classical Sha finiteness of E5 from independent continuity-first recovery. Candidate intake is not a native Lean certification."

**BSD_CONTINUITY_RECOVERY_CHECKPOINT_20261231.md** (40 KB, sections A–J) — Research log for the "Continuity Model" applied to BSD. Key content:
- **A–B:** `End_cont(U(1)) ≅ Z` via path lifting; degree-n covers of a principal circle bundle compose globally (c1(P_n)=n·c1(P)); finite kernel exact sequences; Haar-pullback isometries U_n with Fourier action e_k ↦ e_(nk).
- **C–D:** Schur-complement Fredholm crossing criterion (det order = dim ker iff compressed derivative invertible); two-sided positivity forces B=0 (obstruction); one-sided "directed admissibility" repairs it.
- **G:** Two-isogeny descent for E_p: y²=x³−p²x (p≡3,5 mod 8) giving rank ≤ 1; for p=5 both Selmer groups equal rational images, rank = 1, Sha(E)[2^∞]=0. Analytic rank exactly 1 via L'(E,1) > 1/5 from explicit rational bounds (k=2π/√800, sign −1, conductor 800 admitted classically).
- **H:** Logarithmic duplication height with gcd(F,G) | 2500; telescoping error intervals; finite window |u|,v ≤ 39 proves P=(−4,6) is a primitive generator; E(Q) ≅ Z·P ⊕ (Z/2Z)²; local factors N=800, c₂=2, c₅=4, ∏c_l=8, real period Ω_E=(4/√5)∫₀¹(1−t⁴)^(−1/2)dt; C_arith = Ω_E·H(P)/2; certified 0 < L'/C_arith < 4 (not equality).
- **I:** Direct Frobenius-block operator is Schatten-m iff Re(s) > 1/2+1/m (obstruction at center); odd-mode projection identity log L = log B + A₁ + ½log M₂ + D_odd; exponentiated first-prime factor Q₁ has central order 2r−1 with explicit finite part κ_E.
- **J:** Editorial/mathematical audit; expressly notes classical Gross–Zagier–Kolyvagin implies finite Sha for E5 (classical consequence, not recovery from the current); claims all five programs rebuilt and matched byte-for-byte; native Lean review pending.
- **Standing (explicit):** proved candidate results on admitted parents only; strong BSD, all-prime Sha finiteness, and the arithmetic–analytic equality remain OPEN.

**BSD_MODEL_DGO_CANDIDATE_INTAKE_20261231.json** — `MODEL_DGO_CANDIDATE_INTAKE`, local key `bsd_circle_cover_fredholm_crossing_20261231`, `canonical_id: null`, `formal_lean_status: NOT_SUBMITTED_NOT_CERTIFIED`. Nine candidates (BSD-COVER-ARITH-A through BSD-ODD-FIRST-PRIME-I), all status `PROVED_CONDITIONAL_PENDING_FORMAL_REVIEW`, each listing admitted classical inputs. `global_arithmetic_closure: OPEN`, `strong_bsd: OPEN`, with promotion explicitly prohibited until independent same-parent operator construction, exact comparison, finiteness proof, and governed formal verification. Formalisation path: Model DGO canonical ID → F DGO intake → "native LeanBroker proof/receipt"; no edit of controller-owned CURRENT.json.

**ORCID sibling map** — 52 records under ORCID 0009-0001-2132-2194 (page 1 of 25 in `orcid_siblings.json`; page 2 fetched live from the Zenodo API). The corpus is the "Chronoflux"/temporal-continuity framework series (2026-07-13 → 2026-12-31): foundations (21491849 "The Full Recovery of Nature from Covariant Continuity"; 21519200 "The Descendancy of Physical Law"; 21519731 "Conservation, Admissibility and Recoverability"; 21519772 "The Emergence of Time from Conserved Continuity" — all fetched and read via Zenodo API, all CC-BY-4.0, PDF-only, no code), plus sector papers (cosmology, quantum, gravimetry, superfluid, black holes, Navier–Stokes–Voigt) and the BSD capstone 25838980.
- **Millennium-problem siblings:** 21385741 ("Chronoflux Projection Routes for Four Open Millennium Problems") carries keywords Yang–Mills mass gap, Birch and Swinnerton–Dyer, Hodge conjecture, P versus NP, Geometrization; 21386030 addresses the Navier–Stokes regularity boundary; 21356505 Navier–Stokes–Voigt regularisation.
- **Lean / GitHub / RH scan (all 52 records, titles + descriptions + keywords):** no GitHub repository is linked anywhere; no mention of the Lean proof assistant (raw "lean" matches are substrings of "cleanest"); two siblings (21348380, 21347182) mention the Riemann hypothesis **only to explicitly disavow it** ("No claim concerning the Riemann hypothesis"). No contact email or external formalisation preference appears in any Zenodo metadata. The only formalisation preferences stated anywhere are inside the BSD archive itself (checkpoint §E/§J, intake JSON): route through Model DGO → Formalisation DGO → native "LeanBroker" receipt, beginning with finite-dimensional/finite-cover statements; no native Lean result claimed; review pending.

## 3. C++20 audit reproduction and code audit

All five programs compiled independently with `g++ -std=c++20 -O2 -Wall -Wextra` into `/tmp/herbert_bsd_cpp_build/` (since removed), run, stdout captured to `cpp_repro/<name>.out.txt`, and diffed against the archive's expected `.txt`.

| Audit | Compile (required flags) | Strict flags (`-pedantic -Wconversion -Wsign-conversion`) | Runtime | Diff vs expected `.txt` | Numeric precision |
|---|---|---|---|---|---|
| BSD_COVER_COMPOSITION_AUDIT | rc=0, **0 warnings** | 6 warnings (benign int→size_t) | 41.4 ms | **byte-identical** | `uint64_t` counters, `int` index math; no float; max counter 7,020,000 — no overflow risk |
| BSD_TWO_ISOGENY_DESCENT_AUDIT | rc=0, **0 warnings** | 2 warnings (benign int→size_t) | 12.6 ms | **byte-identical** | `int`/`int64_t` mod-125 table; no float; all intermediates < 8000 |
| BSD_RANK_ONE_ANALYTIC_BOUND_AUDIT | rc=0, **0 warnings** | **0 warnings** | 11.0 ms | **byte-identical** | `int64_t` exact rational arithmetic + compile-time `static_assert`; no float anywhere; max intermediate ≈ 1.2×10¹³ ≪ 2⁶³ |
| BSD_E5_HEIGHT_SATURATION_AUDIT | rc=0, **0 warnings** | 9 warnings (benign limb/sign conversions) | 11.1 ms | **byte-identical** | Custom arbitrary-precision `Big` (base-10⁹ `uint32_t` limbs); **no float, no `__int128`**; products ≤ (10⁹−1)² + carries < 2⁶⁴ |
| BSD_ODD_PRIME_PROJECTION_AUDIT | rc=0, **0 warnings** | 10 warnings (benign int→size_t) | 11.5 ms | **byte-identical** | `int64_t` formal power series, degree ≤ 12; no float; worst-case residual bound ≈ 1.6×10¹⁷ < 2⁶³ (verified) |

Strict-flag warnings are all benign (non-negative `int` indices widened to `size_t`; `Big` limb values < 10⁹ < 2³²). Strict-built binaries also reproduce byte-identical output. An independent Python exact-arithmetic cross-check (`cpp_repro/independent_crosscheck.py`, Fractions/bigints, not a re-run of their code) reproduced every numeric claim: 576/7,200/7,020,000 counts; 15,000 pairs and 0 mod-125 survivors for d=2,10; all rational inequalities (log lower bound 1.454046 > 29/20; exp(1.98) 7-term sum 7.2116 > 50/7; 1−e^−.22 = 0.19627 > 0.19; tail = 2800/1881 ≈ 1.48857 < 3/2; E₁ bound 0.865942 > 0.85; L′ > 1/5); M₃(P) = 62425319345774489875576913540908007654663493663770881 (53 digits, consistent with the text's M₃ > 10⁵²); exactly 3 window candidates (−4/1, 25/4, −5/9) each satisfying M_Q¹² > 2500⁴·676·M_P³; #E(F₃)=4, #E(F₇)=8; 601 Hasse pairs and 23 E₅ good-prime counts; gcd(F,G) | 2500 spot-checked on 3,000 random coprime pairs (0 violations).

### Per-program findings (bugs, gaps, weaknesses)

1. **Cover composition — tautological.** All three checks are identities that hold by construction: `(k%(m·n))%n == k%n` for every k because n | m·n; the kernel count m and the sum identities follow directly from the loop structure. The program never models U(1) elements or bundle transition functions; it verifies loop mechanics, not the covering-composition theorem (χ_m∘χ_n = χ_mn, cocycle compatibility). It certifies the *counts* in Table 3, not the mathematics behind them.
2. **Two-isogeny descent — sound but partial.** The mod-125 exclusion is logically valid in the direction used (no primitive mod-125 solution ⇒ no primitive Z₅ solution). The modulus is load-bearing and matches the prose valuation proof: independently measured, d=2 still has 4 soluble primitive pairs mod 5 and 100 mod 25 — only mod 125 excludes it; d=10 is already excluded mod 25. Gaps: the claimed Selmer equalities α_E(E(Q))={1,−1,5,−5}, α_E′(E′(Q))={1,5} are **not** verified (only 3 witness points are checked); the "kernel size 8 / dimension 3" is a bit-count of the same mask used to define it; the printed "rank … = 1" is asserted in output text, not derived in code.
3. **Rank-one analytic bound — exact rational rigor, one unverified input.** Every inequality is proved in exact `int64_t` rational arithmetic at compile time (`static_assert`) and independently confirmed. Gap: the conclusion L′(E,1) > 1/5 requires a₂=…=a₈=0; the code verifies only a₃=a₇=0 (point counts) — a₂=a₅=0 (additive reduction at 2,5) and hence a₄=a₆=a₈=0 rest on the text's classical claims plus multiplicativity, not on code (the source comment says so itself). The Mellin split and k∈(.22,.23) are admitted inputs, not verified.
4. **E5 height saturation — genuine multiprecision, assert-dependent.** The custom `Big` class is correct for these uses (independently reproduced M₃ and all comparisons in Python bigints). Weaknesses: (a) all verification power lives in `assert()`, which is compiled out under `-DNDEBUG` (not defined in our build, so active here) — an `NDEBUG` build would silently "pass" anything; (b) `double_x` computes d = gcd(2500, F mod 2500, G mod 2500), which always divides F and G (the `divide` assert would catch otherwise) but would *silently under-reduce* if the prose proof gcd(F,G) | 2500 were false — correctness of the reduction rests on the text, not the code; (c) `Big::operator<` compares limb counts without normalizing — safe only because every producer calls `norm()`; (d) canonical-height quadraticity, torsion invariance, and the limit definition of H are admitted classical inputs.
5. **Odd prime projection — genuine exact local identity.** The formal-series identity z·d/dz log[(1+az+pz²)/(1−az+pz²)] = 2az(1−pz²)/(1+(2p−a²)z²+p²z⁴) was independently re-derived and verified for all 601 Hasse-admissible (p,a) pairs through p=97 and all 23 E₅ good primes, through degree 12, in exact integer arithmetic; a_p=0 for p≡3 mod 4 holds. Scope limit (disclaimed by the code itself): this certifies only the local algebraic identity; the global analytic claims (Schatten threshold, convergence for σ>5/6, meromorphic continuation, central order 2r−1) are not finite-checkable and are not certified.

### Does the code certify Table 3 (`tab:audit`)?

**Byte-for-byte yes; mathematically only in the finite-computational sense.** Every row of Table 3 reproduces exactly (576/7,200/7,020,000; 15,000×2 with zero mod-125 solutions; rational inequalities + good-prime counts pass; three abscissae all excluded; 601 pairs degree 12 + 23 counts). But row-level caveats apply as detailed above: row 1 is tautological, row 2 omits the Selmer equalities, row 3 omits the a₂/a₅ vanishing, row 4 depends on a prose gcd bound and live asserts, row 5 is a real but purely local identity check. None of the five programs certifies any global BSD claim — which is consistent with the paper's own declared standing (strong BSD OPEN, no Lean certification).

## 4. SOP-19 bare-operator interposition

Tool: `tools/portal_ingest_interpose.py` (SOP-19 / CS-28). Flag correction: the requested `--text-file` does not exist; the tool accepts `--file` (chunked to a 20k-char stratified budget) or `--text` (inline, unchunked).

- **Primary run (canonical artifact `SOP19_HERBERT_BSD.json`):** full document body extracted from the `.tex`, LaTeX/figure/table noise stripped (27,084 chars, saved as `zenodo_files/repro/Continuity_and_the_BSD_Problem.cleantext.txt`), passed via `--text` for complete coverage. Title: "Herbert Zenodo 25838980 Continuity BSD E5 Schur-Fredholm Schatten".
- **Secondary run (`SOP19_HERBERT_BSD_rawtex.json`):** raw `.tex` via `--file` (20k stratified chunk of 42 KB) — kept for transparency; same 5/7 pillars with slightly lower scores due to truncation.

**Result: 5 of 7 pillars hit.**

| Pillar | Score | Matched primitives (top terms) |
|---|---|---|
| pure_math_formal | 6 | spectral_inertia_duality (divisor, mellin, self-adjoint); formal_lean_certificate (certificate); symbolic_analytic_verification; asymptotic_complexity_constructivity (lower bound) |
| optimization_quantization | 5 | convex_covering_packing (cover, covering, lattice); minimax_lp_chebyshev (chebyshev — from the Conrad "Chebyshev's Bias" citation, a bibliography artifact); asymptotic_crossover_finite_regime |
| architecture_silicon | 2 | fast_transform_fourier_hadamard (kernel); recurrent_loop_state_transport (contraction) |
| verification_swarm | 2 | eval_governance_efficiency (audit, benchmark) |
| historical_heritage | 1 | classical_exact_operators (divisor) |
| bio_connectome | 0 | miss |
| physical_engineering | 0 | miss |

**Top RAG interposition hits (8):** track-s40-mozart-perfect-numbers-bridge (exact Z/Q/F₂[x] operator bridge); track-s22b-odd-perfect-cyclotomic-spoofs; track-s166-aletheia-cs27-cs29-hardening; track-s237-f0-ramsey-psd; track-s59-exact-e8-vs-a16-hadamard-law; track-s85-mesh-transformations-unlock; track-s22a-perfect-quasi-modular-e2-e4-bridge; track-s83-all-to-all-epistemic-mesh. The collision surface is concentrated in the exact-operator pure-math tracks (perfect-number/quasi-modular/Hadamard kernel-checked theories) — the same primitive family (exact finite operator identities, divisor/Mellin/self-adjoint spectral duality) as this submission. Law-5 guard applies: Turn-0 candidates only; exact-operator proof or obstruction required.

## 5. Artifacts written (all inside scratch)

- `cpp_repro/BSD_*_AUDIT.out.txt` — captured stdout of all 5 runs (byte-identical to archive `.txt`)
- `cpp_repro/independent_crosscheck.py` — independent Python exact-arithmetic verification (all checks PASS)
- `zenodo_files/repro/Continuity_and_the_BSD_Problem.cleantext.txt` — LaTeX-stripped body text used for SOP-19
- `SOP19_HERBERT_BSD.json` — primary SOP-19 interposition output (clean full text)
- `SOP19_HERBERT_BSD_rawtex.json` — secondary SOP-19 output (raw .tex, chunked)
- This receipt: `ZENODO_AUDIT_HARVEST_RECEIPT.md`
- `/tmp/herbert_bsd_cpp_build/` and `/tmp/herbert_bsd_strict/` — **removed** after the audit, as instructed.

## 6. Verdict summary

- Manifest: 14/14 SHA-256 entries verify; README and the manifest itself uncovered.
- Reproduction: 5/5 programs compile warning-free under the required flags, run clean (rc=0), and reproduce the archived expected outputs **byte-for-byte**; an independent Python exact-arithmetic cross-check confirms every numeric claim.
- Rigor: no floating point anywhere in the five programs; exact `int64_t` rational arithmetic (audits 2, 3, 5) and a correct custom multiprecision class (audit 4). No overflow paths found; worst-case bounds verified well inside 2⁶³/2⁶⁴.
- Weaknesses found: tautological cover-composition checks; unverified Selmer equalities and a₂/a₅ vanishing; assert-dependent and prose-dependent height reduction; local-only scope of the odd-prime identity. None contradicts the paper's own claims; all are consistent with its declared candidate-only, strong-BSD-OPEN standing.
- SOP-19: 5/7 pillars hit, led by pure_math_formal (6) and optimization_quantization (5); no bio/physical-engineering collision.
