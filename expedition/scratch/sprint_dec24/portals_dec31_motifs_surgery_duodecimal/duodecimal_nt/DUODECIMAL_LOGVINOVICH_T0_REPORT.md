# DUODECIMAL_LOGVINOVICH_T0_REPORT.md

**T0 excavation, exact audit & generalization analysis — 2026-12-31**
Target: `Dr-Logvinovich/solved-number-theory-problems`, Problem 04 (`04_duodecimal_all_powers_digit_sum_4`)
Workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_motifs_surgery_duodecimal/duodecimal_nt/`

---

## 1. Lossless T0 harvest

| Artifact | Result |
|---|---|
| `[REDACTED_SECRET:unix_home_path]/Downloads/duodecimal_all_powers_digit_sum4_proof.pdf` | SHA-256 `664205c33b996b80a4279dcb5e61f3d4544d7f4eb810280cd55eb2ea2cee7e8f` (493,507 B) |
| Raw text extraction | `duodecimal_pdf_t0.txt` via `pdftotext -layout` (31,316 B, 466 lines) |
| Repo clone | `logvinovich_repo/` — HEAD `fa0c3bd`, 15 commits, `main` only |
| **PDF vs repo verdict** | **IDENTICAL.** Repo PDF has the same SHA-256 `664205c3...`; `pdftotext` outputs diff-clean (0 lines). 31/31 core claim tokens (K0=7367, q≥7369, 934, 4749, 4752, 6344, switch points 18715/18716 & 11285/11286, q_crit=226726090, all bound decimals, both SHA receipts, Remark-1 primes) present in **both** PDF text and `.tex` after normalization. |
| Extraction caveat | `pdftotext` flattens superscripts: tex `$12^7-1$` renders as "127 − 1" in the text layer. The underlying identities are **exact** (verified: 12^7−1 = 35,831,807 = 11·659·4943, all factors prime; 12^13−1 = 106,993,205,379,071 = 11·477,517·20,369,233, all factors prime). Extraction artifact, **not** a source defect. |

## 2. Repo inventory (SOP-9 / SOP-10) — full details in `LOGVINOVICH_REPO_INVENTORY.md`

- **SOP-9:** branches = `main` only; **0 pull requests** (open or closed). Nothing hidden.
- **SOP-10:** 19/19 public repos of `Dr-Logvinovich` enumerated (`isPrivate=false` for all). Exactly **one** pure number-theory repo (the target, 4 problems); **one adjacent NT portal**: `klein-v4-mirror-primes` (sparse binary primes, carry-free Goldbach to 2^6665/2,007 digits, Pocklington/Morrison/Proth/Riesel cubic-band certificates, covering-system dead-floor theorems — same machinery family as BBM few-digit perfect powers and this torus program); `round-square` (Lean 4 zero-axiom infrastructure — note: target repo *advertises* Lean 4 but ships **zero** `.lean` files); `IT3-Solar-System-Quantum-Architecture` (reuses Q(√2,√3,√5)); remaining 15 are Klein-V4 codon-torus genomics repos.
- **Problem inventory count: 4** — 01 (base-10 fourth powers, 5-prime cover on (Z/24Z)³), 02 (base-10, 3≤k≤18 + Galois over Q(√2,√3,√5)), 03 (base-10 all k≥3, K0(10)=7725, 973-prime registry), 04 (base-12 all k≥3, K0(12)=7367, 934-prime registry). No Lean certificates anywhere in the tree despite metadata.

## 3. Independent exact-arithmetic audit — `verify_duodecimal_audit.py`

**Design:** zero shared code with the repo's verifier/auditors; stdlib `int`/`Fraction` only; **zero floats**; **zero bare asserts**; deterministic output (sorted sets, no time/float/id printing). Independent methods throughout: own Eratosthenes sieve vs their trial division; generator-based power-residue sets vs their Euler criterion; brute-force ordered triples vs their inverse-map; 80-digit rigorous Fraction-bracket log/exp (artanh series with proven remainder bounds) vs their 60-digit `Decimal`.

**3-mode verification (all executed):**

| Mode | RC | stderr | stdout |
|---|---|---|---|
| `python3 -I -B` | 0 | 0 B | 12,582 B |
| `python3 -I -O -B` | 0 | 0 B | byte-identical to mode 1 |
| `python3 -I -B -W error` | 0 | 0 B | byte-identical to mode 1 |

No `__pycache__`/`.pyc` created (PYCACHE=0). Verifier SHA-256: **`e06db97604e888bb213c56b99b5ac92d25bf0414c09281c57d5cf595f405b70f`**. Full output archived in `audit_output_3mode_verified.txt`.

**Result: 89/89 checks PASS, 0 FAIL, 9 findings.**

### What was re-derived independently (highlights)

- **Pillar I:** carry-free bijection s₁₂(N)=4 ⟺ N = sum of 4 powers of 12 (all 1820 multisets with a≤12 verified; max digit 4 < 12 ⇒ **no carrying automaton is active at s=4, b=12** — carries only enter for s ≥ b); constructive decomposition for all 70 N < 12⁵ with s₁₂=4; stabilization 12^a ≡ 0 (mod 216) for a≥3 making the [0,5]² exhaustive valuation check complete for all exponents; invariants {2,1,−2,0} exact; mod-11 dichotomy (period 10, {r⁵}={0,1,10}); Branch-4 death (12^a+1)^q > 3·12^a+1; unit-group automorphism x→x^q on (Z/4^c)×,(Z/3^c)× verified by exhaustive unit enumeration (c≤6, q prime ≤97) plus gcd(q,φ)=1; case dichotomy for all k ∈ [3,300000] via own SPF sieve; Lemma 1(2) valuation chain on grid; exponent-divisor reduction identity.
- **Pillar II:** both 5-prime coverings fully re-enumerated with generator-based residue sets: k=3 (M=18, 5,832 cells → **0 survivors**, drop-one {19:48, 37:102, 157:69, 1801:36, 80749:12} exact match); k=4 (M=8, 512 cells → **0**, drop-one 12×5 exact); Lucas primitive roots match cert; |{x^k mod p}| = (p−1)/k+1 verified; total 6,344 cells.
- **Pillar III (80-digit rigorous rational brackets, not Decimal):** θ₁₂(7369) = 0.849891765663 < 0.849892; Branch-5 bound 0.000135714 < 0.000136, sum 0.850027479 < 0.850028; β₁(7369) = 0.149722978953 < 0.149723; β₂(7369,c=2) = 0.145383194281 < 0.145384 (max at c=2 confirmed for c=2..60); **SUM(c=1) = 0.999614744616 and SUM(c≥2) = 0.995274959944 — both match the cert's 12-digit strings exactly**; margin 1−SUM = **3.85255384×10⁻⁴** (thin, strictly positive); switch points exact: H crosses 10 in [18715,18716], M̃₁ crosses 4·log12 in [11285,11286] (paper (q+1)-version) / [11286,11287] (verifier q-version); floor(e^{8·log12−0.64}) = 226726090 exact; large-q c≥2 bound 4.725033×10⁻⁶ < 4.73×10⁻⁶ < 10⁻⁵; **junction strict-decrease verified** (θ: 0.334628583 → 0.334613791 across 18715→18716; β₁: 0.097765224 → 0.097758069 across 11285→11286); all 8 checkpoints (7369…10¹²) SUM < 1 with disjoint brackets (strictly decreasing); no primes in [7352,7368], 7351 & 7369 prime; Branch 6/7 ν-identities on grids; branches 4–7 partition verified; g=1 preconditions (ν₂(12^c)=2c, ν₃(12^c)=c, 4|12).
- **Pillar IV:** CSV SHA-256 `e3d4139b...` exact; 934 rows = own-sieve primes in [7,7351] (0 gaps/dups); 4,752 entries / 4,749 distinct; **all 4,749 witness primes re-certified by own exact trial division AND own Lucas primitive-root search**; ord_p(12) via own factor-and-reduce; M = lcm(ords) for all 934 rows; extremes exact (min p=23@q11, max p=5,248,816,753@q6961, isqrt 72,448, max M=7,281,414,000@q6421); histogram, median 4, mean 4752/934 = 5.087794… (≈5.09), min 1, max 21 all match; single-prime rows exactly {(47,659,7),(353,4943,7),(3061,477517,13)}; double-appearance primes exactly {659,4943,477517}; Remark-1 identities all exact; **3/3 single-prime knockouts re-verified 0 survivors by brute force over all ordered triples**; **8/8 progressive-lifting spot audits (q ∈ {7,11,13,17,19,23,29,43}) → 0 survivors with M matching CSV**; clean-room log SHA `c507f315...` + PASSED strings present; cert internal SHA (canonical-body hash) recomputes to `a8740585...` exactly; cert pillar-3/pillar-4 fields match independently computed values.

## 4. Findings (F1–F9) — gaps, hidden assumptions, tightenings

| ID | Severity | Finding |
|---|---|---|
| F1 | info | Cert **file** SHA (`1cceef1b...`) ≠ internal `sha256_certificate` (`a8740585...`) — by design (hash of canonical JSON body excluding the hash key); recomputation matches exactly. |
| F2 | cosmetic | Switch-point convention mismatch: paper/cert report Bugeaud c=1 crossing in **[11285,11286]** ((q+1)-version) while the repo verifier asserts the **q-version** crossing in [11286,11287]. Both inequality directions verified true; junction strict-decrease verified separately — no mathematical impact. |
| F3 | info | pdftotext flattens superscripts (12^7→"127"); PDF-vs-tex text diffs must normalize. PDFs byte-identical; all Remark-1 identities exact. |
| F4 | **external dependency** | Pillar III rests on published constants (Laurent Table 1 rows m=10…30; Bugeaud C=66.8, g=1). Internal arithmetic fully verified; **row applicability is not re-derivable here**. Verifier minimizes θ over all 11 rows; optimal row **varies with q: m_opt = 10 (q≤50000) → 12, 14, 18, 28 (q=10⁵…10¹²)** while the paper fixes m=10. They agree at the critical q=7369. |
| F5 | **residual risk** | Full 934/934 0-survivor torus refutation **not re-executed** (~4.5 h C11 run). Verified instead: full CSV structural integrity + all 4,749 primality/Lucas/ord/M=lcm + 3/3 single-prime knockouts + 8/8 spot audits + log SHA. Residual risk concentrated in the **923 non-spot multi-prime rows**. |
| F6 | sharp tightening | Analytical margin at q=7369 is only **3.85×10⁻⁴** — thin but strictly positive, now verified with 80-digit rigorous rational brackets (stronger than the paper's 60-digit Decimal). Any improvement in Laurent/Bugeaud constants lowers K0(12) below 7367 and shrinks future registries. |
| F7 | info | Repo metadata advertises Lean 4; tree contains **zero** `.lean` files (author's Lean work lives in `round-square`). |
| F8 | **math finding** | The k=2 exception set is **infinite** with (at least) three families below 10⁶: n = 2·12^j, n = 42·12^j, and **n = (12^m+1)·12^j** (since (12^m+1)² = 12^{2m}+2·12^m+1 always has digit sum 4). Distinct bases found: {2, 13, 42, 145, 1729, **20737**, **248833**} = {2, 12¹+1, 42, 12²+1, 12³+1, 12⁴+1, 12⁵+1}. The paper's 5 examples are representatives, **not a classification** — no gap for the k≥3 theorem, but "sharp at k=2" is far from exhaustive. |
| F9 | cosmetic | Paper Theorem 2 proof claims ord_p(12) ∈ {6,9,18} for P3; actual orders are **{6,9,3,18,9}** (ord₁₅₇(12)=3). Load-bearing claim ord|M=18 holds; proof-text inaccuracy only. |

**Verdict on hidden gaps:** no unverified finite gap found in Pillars I, II, IV (all finite claims re-derived exactly). Pillar III's finite/numeric claims all verified with rigorous brackets; its two external theorem applications (Laurent Cor. 2 Table 1 row choice; Bugeaud Thm. 2 with g=1, C=66.8) remain published-constant dependencies (F4) — internally consistent everywhere checked.

## 5. Stage A→B bare-operator interposition (SOP-19)

Ran `portal_ingest_interpose.py` with the domain-stripped operator summary (carry-free reduction for s<b; v2/α−v3/β valuation splitting for composite b=2^α3^β; mod-(b−1) cyclotomic dichotomy; S-unit reduction y^q = b^a+b^b+b^c+1 with b^c | y−1 via unit automorphism; Laurent Archimedean + Bugeaud composite-m-adic g=1 closure when 4|b; progressive 3D torus coverings with Lucas witnesses and 0-retention). Output saved to **`interpose_LPI459.json`**:

- `pillars_hit: 1/7` — **pure_math_formal** (Foundation-0/math0, quotient-lp-bounds, point-charges, incentre-lattices; tracks S204/S21h/S21d/S105), action `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION`.
- `law5_guard: TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.
- 8 RAG hits, all `gate_status: EXACT_OPERATOR_VERIFIED`, incl. `repo:Foundation-0/ramanujan`, `track-s90-heritage-exact-operators-lean4`, `repo:Foundation-0/cave-expedition`.
- Cross-check vs math0 Witt-carry / metallic clocks / cubic-S-unit tracks: the carry-free observation (F: s<b ⇒ no carrying automaton) is the key transferable operator — Witt-carry machinery only activates for s ≥ b; the v2/α−v3/β invariant is a p-adic valuation-splitting operator directly analogous to the S-unit/cubic tracks.

## 6. TOP-3 highest-EV breakthrough extensions (SOP-22) — ready for `gpt-6.3-astra --thinking ultra`

1. **Higher digit sums in base 12: s₁₂(n^k) = 5 and 6 for all k ≥ 3.** Still carry-free (5,6 < 12, per audit B01); the v2−2v3 invariant generalizes to the enlarged degenerate-branch set (S = 5, 12^a+12^b+12^c+2, 12^a+12^b+3, 12^a+4, …); k∈{3,4} need **4D torus coverings (Z/MZ)⁴**; K0 recomputation with the 4-term equation. Direct extension of the fully audited pipeline.
2. **Composite-base family b ∈ {18, 20, 24, 30, 36, 48, 72}.** Generalize the invariant to v2/α − v3/β for b = 2^α·3^β (b=24: v2−3v3; b=18: 2v2−v3); the **g=1 Bugeaud trick applies whenever 4|b** (b ∈ {20,24,36,48,…}) giving independence-free C=66.8; squarefree-ish bases (6, 15, 30) force the multiplicative-independence case analysis the duodecimal paper avoided — a good contrast target. Each base = fresh K0(b) + registry via the verified pipeline; per-base mod-(b−1) dichotomies.
3. **Complete k=2 classification in base 12 (missing case across the problem list) + K0 sharpening.** The audit proved the k=2 exception set is infinite with families {2·12^j}, {42·12^j}, {(12^m+1)·12^j} and sporadic bases 20737, 248833 below 10⁶ — a full classification of all n with s₁₂(n²)=4 requires closing **q=2**, which the paper's q≥7 machinery explicitly does not cover (mod-11 squares include 4; the v2−2v3 invariant permits k=2). Concrete attack: exhaustive search + q=2-specific torus/bounds proof of completeness. Runner-up on the bounds track: sharpen K0(12) below 7367 via per-q optimal Laurent rows (F4: m_opt reaches 28 at q=10¹²) — margin is only 3.85×10⁻⁴ (F6).

## 7. Files in this directory

- `duodecimal_pdf_t0.txt` — raw PDF text (T0 harvest)
- `logvinovich_repo/` — full clone (main only, 15 commits)
- `LOGVINOVICH_REPO_INVENTORY.md` — link DAG / repo inventory / claim catalog
- `verify_duodecimal_audit.py` — zero-shared-code exact audit (SHA-256 `e06db976...`)
- `audit_output_3mode_verified.txt` — byte-identical 3-mode audit output (89/89 PASS)
- `interpose_LPI459.json` — SOP-19 interposition result
- `DUODECIMAL_LOGVINOVICH_T0_REPORT.md` — this report
- `DUODECIMAL_LOGVINOVICH_RECEIPT.md` — ≤12-line receipt
