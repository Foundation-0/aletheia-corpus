# Blinded audit verdict: CANDIDATE-FA exact-rational flag-algebra certificates

Audit date: 30 December 2026. Python 3.14.8, CPU only (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).
Snapshot: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/flag_algebras_blinded_r1/` (read-only; not modified).

## 1. Executive verdict

**`PASS_WITH_FIXES` — 6 findings (F1–F6). None is critical, high or medium.**

* **No soundness defect was found in any certificate, any theorem or any lower-bound witness.**
* All **12/12 certificates were re-verified by zero-shared-code exact arithmetic**. Every value matches the candidate's report exactly: U, L, tight count, min slack, rank/dim and all 456 slack receipts.
* **Theorem 1 holds as stated**: I(G3) = 7/64, with quantitative stability and convergence to the carousel limit. Three points are confirmed:
  * G3 is exactly Sikora–Kuc's G₃ = H_{(RB)³} (§5.5).
  * The 10 tight models are exactly the 10 locally transitive 7-tournaments.
  * Coregliano's Lemma 3.2 says exactly what is used.
* **Novelty tags**: no located source (as of 30 Dec 2026) beats or pre-empts any of the 4× N2 / 1× N1 claims. The E7 N2 tag needs a disclosure (F5).

The six findings break down as follows:

* **F1–F4: guard and hygiene defects in the verifier.**
  * They are fail-closed or unreachable for the registered problems.
  * They are demonstrated by `check_boundaries.py` (10 deviations on the original snapshot) and fixed by `candidate_hardening.patch` (0 deviations).
* **F5–F6: documentation items**, also fixed by the patch.

## 2. Snapshot integrity and independent recheck

### 2.1 Snapshot integrity

`(cd …/flag_algebras_blinded_r1 && sha256sum -c SHA256SUMS)` gives all 21 entries `OK` (`snapshot_integrity.log`).

### 2.2 Independent recheck (`independent_flag_algebras_recheck.py`)

The recheck is pure stdlib and has no candidate imports. It reads only the raw JSON, plus the candidate's `verification.txt` as plain data for the match column.

**Self-audit at start-up.** It rejects float literals, `/`, `**`, `assert`, non-allowlisted imports, and any `math.*` other than `factorial/comb/gcd/prod`.

**Methods** (each differs from the candidate's):

* **Enumeration.** 7-tournaments are built by one-vertex augmentation of the 6-vertex classes, with an invariant-refined canonical form. Completeness is certified by the orbit-stabilizer sum.
  * Tournament class counts for n = 1..7: 1, 1, 2, 4, 12, 56, **456**.
  * Σ N!/|Aut| = 2^C(n,2), including **Σ 7!/|Aut| = 2,097,152**.
  * Direct orbit sweeps confirm graphs 4/11/34/156, 3-graphs 2/5/34 and triangle-free 3/7.
* **Model receipts.** Each receipt mask is decoded and matched to a class by isomorphism. The match is a bijection with equal |Aut|.
* **Products.** Each ⟦F_a·F_b⟧ is counted over (ordered root tuple, unordered extension subset) and then multiplied by ((ℓ−t)!)². The candidate instead sums over N! relabellings.
* **PSD.** Exact `Fraction` LDLᵀ (not Bareiss).
* **Slacks.** Recomputed for every model and compared with the receipts: all 12 × (456 or 5 or 3 or 2) rows are equal.
* **Lower bounds.** All are recomputed by generic exact engines, not the candidate's closed forms:
  * substitution blow-ups over isomorphism-class distributions;
  * recursive top/bottom splits;
  * the balanced iterated blow-up for P7/other7;
  * sign-word carousel sampling for G3/Reg7.

| Certificate | Exact L | Exact U | Tight models | Independent verdict | Candidate match |
|---|---|---|---:|---|---|
| G3 | 7/64 | 7/64 | 10 | PASS (sharp) | MATCH |
| E7 | 56108202426326324953064665589091669/3200000000000000000000000000000000000 | 29677956948497/1008000000000000 | 0 | PASS | MATCH |
| P7 | 5/817 | 30844564081627/5040000000000000 | 0 | PASS | MATCH |
| other7 | 5/817 | 3710977427979/560000000000000 | 0 | PASS | MATCH |
| E5 | 12529952703340036510511/128000000000000000000000 | 493500608922449/5040000000000000 | 0 | PASS | MATCH |
| sandwich | 11781140603512632422150921/128000000000000000000000000 | 92820251231759/1008000000000000 | 0 | PASS | MATCH |
| twotop | 369040361812831384245/2852440135683721049728 | 652060840317319/5040000000000000 | 0 | PASS | MATCH |
| cone | 32010290058005404885595/156250067313584594045762 | 1037171102205593/5040000000000000 | 0 | PASS | MATCH |
| Reg7 | 1/64 | 1/64 | 26 | PASS (sharp) | MATCH |
| C3 | 1/4 | 1/4 | 2 | PASS (sharp) | MATCH |
| Mantel | 1/2 | 1/2 | 2 | PASS (sharp) | MATCH |
| two_triples | 3/4 | 3/4 | 3 | PASS (sharp) | MATCH |

* **Ranks.** All rank/dim strings match. G3 is 8/12, 46/64, 46/64, then 23 for the 5-root types 0, 64, 72, 200 and 32 otherwise. Reg7 additionally has rank 29 for types 8, 65, 66, 81.
* **Min slack.** It is 1/5040000000000000 for all seven strict certificates.
* **Report mask table reproduced.** G3 = 99328; sandwich/twotop/cone = 9/2/8; E5 = {9, 200}; the 12 E7 masks; P7/carousel/other = 238754/232512/232706.
* **Decimals.** All 9-decimal rounded-up U values and the 12-decimal L₅…L_D values in the report are correct.

### 2.3 G3 definition, stability and uniqueness

* **Definition.** SK v3 §5.5 defines H_γ: x_i → v if γ_i = B, v → x_i if γ_i = R, and for i < j, x_i → x_j iff γ_i = γ_j. G_k = H_{(RB)^k} (Prop. 5.10(c)).
  * The candidate's G3 is exactly H_{(RB)³}.
  * Scores are [2,2,2,3,4,4,4], it is self-converse, and v is the unique pivot.
  * **Sensitivity check:** the "blue-first" and "pivot-beats-blue" variants are *not* isomorphic to G3; both equal the carousel R7, as SK Prop. 5.10(a) predicts. So the convention matters, and the candidate's matches SK.
* **Upper bound.** 7/64 is certified: the minimum model slack is exactly 0, and all 15 blocks are PSD.
* **Lower bound.** Exactly 14/128 sign words give G3, so the carousel density is 7/64. This equals SK's κ_H·2^{−m} = 7·2^{−6}.
  * Sanity checks of the sign-word model: the carousel gives d(C3) = 1/4 and d(R4) = 1/2 (Coregliano / BLPP).
  * The support of the carousel on 7 points is exactly the 10 locally transitive classes.
* **Tight set.** Exactly 10 of the 456 models are tight. They are precisely the 10 locally transitive 7-tournaments. "Diamond-free ⇔ locally transitive" was checked on all 456 models.
* **Diamond penalty 1/125.** Every non-locally-transitive model has slack ≥ 66534694309/7257600000000 ≈ 0.0091676 > 1/125. Slack ≥ d_◇(M)/125 was also checked pointwise with the true diamond density.
* **Rank-one weight 1/1000.** With w_F = 3 if the root out-degree is 0 or 3, and −1 otherwise, the matrix 1000·Z₁ − D·wwᵀ is PSD (rank 8/12). The expected contrast is 4(p³+(1−p)³) − 1 = 12(p−½)²; this was checked as an exact cubic identity. Squaring it gives the stated 144/(1000n)·Σ(p_v−½)⁴ term. The derivation in report §4 is correct.
* **Uniqueness.** Coregliano, arXiv:1503.04124v2 ("Quasi-Carousel Tournaments"), Lemma 3.2 states **S1 ⇔ S2: φ = φ_R iff φ is balanced and locally transitive**.
  * "Locally transitive" means φ(W₄ + L₄) = 0, where W₄ and L₄ are exactly the candidate's diamonds.
  * "Balanced" means φ¹(α) = ½ a.s., or equivalently φ(C₃) = ¼.
  * Vanishing d_◇ plus (1/n)Σ(p_v−½)⁴ → 0 give exactly these hypotheses. Compactness then gives convergence of the whole sequence. The invocation is correct.
* **Lower-bound witnesses.** All were re-derived generically.
  * 5/817 for P7 and other7 comes from the iterated blow-up recursion. It equals 7!/(7⁷−7) without assuming primality, and primality was checked too.
  * L₅ (> SK's 717435971/(16·458066416)), L₇ (> 71/4096), L_S, L_T and L_D were recomputed. L_D equals the closed form 5x(1−x)⁴/(2(1−x⁵)).

### 2.4 3× R4 parity (stdout byte-identical, stderr 0 bytes in `-I -B`, `-I -O -B`, `-I -B -W error`)

| Program | stdout SHA-256 (all 3 modes) |
|---|---|
| `independent_flag_algebras_recheck.py` | `338d8dc1ee6faeff16ac130d50e052f8e0b38dc70237efd2c0cb05e1e44f5d19` |
| `check_boundaries.py` (vs original snapshot) | `29e7f4a4c81e0e9ee8d63484c3bd4e4dd45fcc0eb98ddd7d8ec9ff52d81438da` |
| candidate `verify_flag_algebras.py` (reproduced) | `307ae4965196eacc2b5113e58fd4573bb5cbac802d68d3e34f4d98345e5fa2ae` (= report) |
| candidate `mutate_flag_algebras.py` (reproduced, 1547/1547 killed) | `b4579c9ab099ae9e1611ca4ca70837f7c280bc9d29e96e22e69aadf361a1b47f` (= report) |

## 3. Verifier soundness and boundary audit

### 3.1 Line-by-line review: what is sound

* **Exact arithmetic.**
  * There are no float literals, `/`, `**` or `assert`.
  * The `math.*` calls are only `factorial/gcd/comb/prod`, all exact on int and `Fraction`.
  * Types are checked with `type(x) is int`, so bools are rejected.
* **JSON parsing.**
  * `object_pairs_hook` rejects duplicate keys at every depth.
  * `parse_float` and `parse_constant` reject floats, `NaN` and `Infinity`.
  * Exact key sets are enforced everywhere.
* **Encoding and canonical forms.** The XOR-flip relabelling in `orbit_function` is correct for ≤ 21 slots. `space()` enforces orbit·stabilizer = N! and exact coverage.
* **Products.** The normalization is correct: an ordered root, two disjoint batches, C/N!, and no division by type density. The quadratic form of a PSD Q is ≥ −O(1/n) in any host.
* **Bareiss PSD.** The fraction-free check is correct, including singular blocks. Skipping a zero pivot with a dead row preserves the Sylvester minors. A 3000-matrix differential fuzz against an independent LDLᵀ produced **0 disagreements** (P13).
* **Cross-checks against the candidate's own claims.** `stability()`, `lower()` and `comparisons()` were re-derived independently above and are correct.

### 3.2 Findings

| ID | Severity | Location | Minimal failing input (repro) | Effect | Fix (in `candidate_hardening.patch`) |
|---|---|---|---|---|---|
| **F1** | Low (guard gap) | `verify_flag_algebras.py:20-40` `audit()` | Append dead code `return math.sqrt(2)` / `math.pow(2,3)` / `math.e` / `(7).__truediv__(2)` to a copy; `audit()` still prints `AST OK` (H04–H07) | The advertised "floats=0 true_div=0" AST guarantee can be bypassed through attribute access. The current code has no actual leak. | Allowlist `math.{comb,factorial,gcd,prod}` and reject `__truediv__/__rtruediv__/__float__/__pow__/__rpow__` attributes |
| **F2** | Low (latent, unreachable) | `:144-152` `orbit_function.orbit` | `orbit_function("3graph",7)(1<<30)` returns all-zero words instead of the 35 images (H09) | More than 3 seven-bit chunks (> 21 slots) silently drops the high chunks, giving a wrong orbit. `space()` would fail closed via `min(orbit)==x`. Registered problems need ≤ 21 slots. | Fold all chunks generically and add a `word range` check |
| **F3** | Info | `:639` `read()` | `runpy.run_path("verify_flag_algebras.py")` from the package directory, then `read("C3")` opens `/certificates/C3.json` (H08) | A relative `__file__` resolves to the filesystem root. | `(__file__.rpartition("/")[0] or ".")` |
| **F4** | Info (fail-closed) | `:55-58` `parse()` | A 5000-digit integer, truncated JSON, 200 000-deep nesting, or invalid UTF-8 raises `ValueError`, `JSONDecodeError`, `RecursionError` or `UnicodeDecodeError` instead of `Rejected` (C46–C49) | The input is still not accepted (non-zero exit), but it breaks the "every mutant fails with a `Rejected` reason" contract. | Re-raise `Rejected`; map other `ValueError`/`RecursionError` to `Rejected("malformed JSON")` |
| **F5** | Low (novelty disclosure) | `CANDIDATE_REPORT.md:36` and the E7 row | 64·U_E7 ≈ **1.8843**. SK v3 App. B: "In all our computations with odd m, the normalised E_m-density stayed below 1.7" (uncertified). | The E7 N2 tag rests solely on the rigorous comparator C₇, which the candidate derived itself (correctly; see §4). The report does not say that its certified value is above SK's numerical evidence. | Add a disclosure sentence (patch). The tag can stay N2 under the report's own definition, since no rigorous stronger bound exists. |
| **F6** | Nit (doc) | `CANDIDATE_REPORT.md:148` | Link `1503.04124v2#page=14`; the Lemma 3.2 statement is on PDF p. 13 and the proof continues on p. 14 | Imprecise citation anchor | `#page=13` |

### 3.3 Boundary-condition tests (`check_boundaries.py`, 97 tests)

Logs: `boundaries_original.log` for the original snapshot (87 as expected, 10 deviations, all F1–F4) and `patched_boundaries.log` for the patched copy (97/97).

**Notes on how to read the table:**

* "Safe expectation" is the behaviour a sound verifier must show.
* C45 checks completeness rather than safety: an equivalently rescaled sharp certificate is accepted, as it should be.
* C18 is conservative: the verifier rejects U − 1/(D·7!) on strict certificates through `slack mismatch` / `bound normalization`. That bound is mathematically still valid, so this costs completeness, not soundness.
* The witness tests (W01–W06) monkeypatch the candidate's hard-coded `lower()` / `specification()`, because the lower-bound witnesses are not part of the JSON.

| ID | Edge case | Safe expectation | Original candidate | Patched copy |
|---|---|---|---|---|
| O-Mant | original certificate Mantel | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-C3 | original certificate C3 | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-two_ | original certificate two_triples | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-E5 | original certificate E5 | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-E7 | original certificate E7 | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-G3 | original certificate G3 | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-P7 | original certificate P7 | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-othe | original certificate other7 | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-sand | original certificate sandwich | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-twot | original certificate twotop | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-cone | original certificate cone | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| O-Reg7 | original certificate Reg7 | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| P01 | psd [[0,1],[1,0]] zero diagonal, live off-diagonal | `REJECT` | `REJECT(zero pivot with live row)` ✅ | `REJECT(zero pivot with live row)` ✅ |
| P02 | psd [[0,0],[0,1]] singular PSD | `ACCEPT(1)` | `ACCEPT(1)` ✅ | `ACCEPT(1)` ✅ |
| P03 | psd [[1,2],[2,4]] rank-one PSD | `ACCEPT(1)` | `ACCEPT(1)` ✅ | `ACCEPT(1)` ✅ |
| P04 | psd [[1,2],[2,3]] indefinite, positive diagonal | `REJECT` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| P05 | psd 3x3 indefinite: zero Schur pivot with live row | `REJECT` | `REJECT(zero pivot with live row)` ✅ | `REJECT(zero pivot with live row)` ✅ |
| P06 | psd all-ones 3x3 (rank 1) | `ACCEPT(1)` | `ACCEPT(1)` ✅ | `ACCEPT(1)` ✅ |
| P07 | psd [[-1]] | `REJECT` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| P08 | psd [[0]] | `ACCEPT(0)` | `ACCEPT(0)` ✅ | `ACCEPT(0)` ✅ |
| P09 | psd tridiag(-1,2,-1) 3x3 | `ACCEPT(3)` | `ACCEPT(3)` ✅ | `ACCEPT(3)` ✅ |
| P10 | psd [[4,2,2],[2,1,1],[2,1,0]] negative Schur pivot | `REJECT` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| P11 | psd leading zero row then PSD tail | `ACCEPT(1)` | `ACCEPT(1)` ✅ | `ACCEPT(1)` ✅ |
| P12 | psd zero diagonal deep inside (row 2) with live entry | `REJECT` | `REJECT(zero pivot with live row)` ✅ | `REJECT(zero pivot with live row)` ✅ |
| P13 | fuzz 3000 matrices: candidate psd == independent LDL (rank) | `ACCEPT(0)` | `ACCEPT(0)` ✅ | `ACCEPT(0)` ✅ |
| C01 | G3 block0 lambda*Q - x x^T, x in kernel (indefinite, diag>0) | `REJECT` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| C02 | G3 5-root type-0 block (rank 23) null-direction attack | `REJECT` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| C03 | Reg7 block (rank 29) null-direction attack | `REJECT` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| C04 | E5 block1: zero diagonal with nonzero off-diagonal | `REJECT` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| C05 | duplicate top-level key U | `REJECT(duplicate key)` | `REJECT(duplicate key)` ✅ | `REJECT(duplicate key)` ✅ |
| C06 | duplicate key inside a block type | `REJECT(duplicate key)` | `REJECT(duplicate key)` ✅ | `REJECT(duplicate key)` ✅ |
| C07 | duplicate key inside an H pattern | `REJECT(duplicate key)` | `REJECT(duplicate key)` ✅ | `REJECT(duplicate key)` ✅ |
| C08 | bool vertex index True in H edge | `REJECT(integer required)` | `REJECT(integer required)` ✅ | `REJECT(integer required)` ✅ |
| C09 | bool Q entry False | `REJECT(integer required)` | `REJECT(integer required)` ✅ | `REJECT(integer required)` ✅ |
| C10 | bool automorphism count True | `REJECT(integer required)` | `REJECT(integer required)` ✅ | `REJECT(integer required)` ✅ |
| C11 | bool type order n=True | `REJECT(integer required)` | `REJECT(integer required)` ✅ | `REJECT(integer required)` ✅ |
| C12 | bool U numerator | `REJECT(integer required)` | `REJECT(integer required)` ✅ | `REJECT(integer required)` ✅ |
| C13 | missing N-vertex model (drop last receipt) | `REJECT` | `REJECT(array size)` ✅ | `REJECT(array size)` ✅ |
| C14 | two model receipts swapped | `REJECT(model mismatch)` | `REJECT(model mismatch)` ✅ | `REJECT(model mismatch)` ✅ |
| C15 | model receipt duplicated over another | `REJECT(model mismatch)` | `REJECT(model mismatch)` ✅ | `REJECT(model mismatch)` ✅ |
| C16 | G3 sharp: U - 1/(D*7!) | `REJECT(inequality)` | `REJECT(inequality)` ✅ | `REJECT(inequality)` ✅ |
| C17 | E5 strict: U - 2/(D*7!) | `REJECT(inequality)` | `REJECT(inequality)` ✅ | `REJECT(inequality)` ✅ |
| C18 | E5 strict: U - 1/(D*7!) (receipts stale) | `REJECT` | `REJECT(slack mismatch)` ✅ | `REJECT(slack mismatch)` ✅ |
| C19 | asymmetric Q (G3 5-root block [0][1]+1) | `REJECT(asymmetric matrix)` | `REJECT(asymmetric matrix)` ✅ | `REJECT(asymmetric matrix)` ✅ |
| C20 | swapped orientation of one arc in G3 target | `REJECT(target mismatch)` | `REJECT(target mismatch)` ✅ | `REJECT(target mismatch)` ✅ |
| C21 | full converse labelling of G3 target (G3 is self-converse) | `REJECT(target mismatch)` | `REJECT(target mismatch)` ✅ | `REJECT(target mismatch)` ✅ |
| C22 | isomorphic non-canonical relabelling of G3 target | `REJECT(target mismatch)` | `REJECT(target mismatch)` ✅ | `REJECT(target mismatch)` ✅ |
| C23 | swapped orientation of an arc in a root type | `REJECT(type mismatch)` | `REJECT(type mismatch)` ✅ | `REJECT(type mismatch)` ✅ |
| C24 | two blocks swapped | `REJECT(type mismatch)` | `REJECT(type mismatch)` ✅ | `REJECT(type mismatch)` ✅ |
| C25 | Q padded with an extra zero row/column | `REJECT(array size)` | `REJECT(array size)` ✅ | `REJECT(array size)` ✅ |
| C26 | U > 1 | `REJECT` | `REJECT(bound range)` ✅ | `REJECT(bound range)` ✅ |
| C27 | U not in lowest terms | `REJECT(fraction)` | `REJECT(fraction)` ✅ | `REJECT(fraction)` ✅ |
| C28 | U negative denominator | `REJECT(fraction)` | `REJECT(fraction)` ✅ | `REJECT(fraction)` ✅ |
| C29 | D = 0 | `REJECT(matrix denominator)` | `REJECT(matrix denominator)` ✅ | `REJECT(matrix denominator)` ✅ |
| C30 | D negative | `REJECT(matrix denominator)` | `REJECT(matrix denominator)` ✅ | `REJECT(matrix denominator)` ✅ |
| C31 | float token in U | `REJECT(noninteger number)` | `REJECT(noninteger number)` ✅ | `REJECT(noninteger number)` ✅ |
| C32 | NaN token | `REJECT(noninteger number)` | `REJECT(noninteger number)` ✅ | `REJECT(noninteger number)` ✅ |
| C33 | exponent token 4e0 | `REJECT(noninteger number)` | `REJECT(noninteger number)` ✅ | `REJECT(noninteger number)` ✅ |
| C34 | top-level JSON array | `REJECT` | `REJECT(object keys)` ✅ | `REJECT(object keys)` ✅ |
| C35 | string "3" for N | `REJECT` | `REJECT(integer required)` ✅ | `REJECT(integer required)` ✅ |
| C36 | G3 certificate presented as P7 | `REJECT` | `REJECT(identity)` ✅ | `REJECT(identity)` ✅ |
| C37 | unregistered problem name | `REJECT(unregistered problem)` | `REJECT(unregistered problem)` ✅ | `REJECT(unregistered problem)` ✅ |
| C38 | extra element in a model receipt row | `REJECT(array size)` | `REJECT(array size)` ✅ | `REJECT(array size)` ✅ |
| C39 | extra unknown top-level key | `REJECT(object keys)` | `REJECT(object keys)` ✅ | `REJECT(object keys)` ✅ |
| C40 | Mantel: forbidden K3 weakened to a path | `REJECT(forbidden mismatch)` | `REJECT(forbidden mismatch)` ✅ | `REJECT(forbidden mismatch)` ✅ |
| C41 | Mantel: forbidden family removed | `REJECT(array size)` | `REJECT(array size)` ✅ | `REJECT(array size)` ✅ |
| C42 | two_triples: target with three triples | `REJECT` | `REJECT(target mismatch)` ✅ | `REJECT(target mismatch)` ✅ |
| C43 | self-loop arc [0,0] in tournament target | `REJECT` | `REJECT(invalid edge)` ✅ | `REJECT(invalid edge)` ✅ |
| C44 | out-of-range vertex in a type | `REJECT(vertex range)` | `REJECT(vertex range)` ✅ | `REJECT(vertex range)` ✅ |
| C45 | G3 equivalently rescaled (D,Q,receipts x2) - sound | `ACCEPT` | `ACCEPT(G3 U=7/64 L=7/64 tight=10)` ✅ | `ACCEPT(G3 U=7/64 L=7/64 tight=10)` ✅ |
| C46 | integer with 5000 digits in Q | `REJECT` | `CRASH(ValueError)` ❌ | `REJECT(malformed JSON)` ✅ |
| C47 | truncated JSON | `REJECT` | `CRASH(JSONDecodeError)` ❌ | `REJECT(malformed JSON)` ✅ |
| C48 | deeply nested JSON (200000 levels) | `REJECT` | `CRASH(RecursionError)` ❌ | `REJECT(malformed JSON)` ✅ |
| C49 | invalid UTF-8 byte | `REJECT` | `CRASH(UnicodeDecodeError)` ❌ | `REJECT(malformed JSON)` ✅ |
| W01 | E5 witness corrupted to exceed U | `REJECT(construction)` | `REJECT(construction)` ✅ | `REJECT(construction)` ✅ |
| W02 | G3 sharp witness corrupted to 7/64 - 1e-12 | `REJECT(construction)` | `REJECT(construction)` ✅ | `REJECT(construction)` ✅ |
| W03 | E7 witness replaced by SK two-part example (71/4096) | `REJECT(seven-set witness)` | `REJECT(seven-set witness)` ✅ | `REJECT(seven-set witness)` ✅ |
| W04 | P7 witness corrupted to 120/19607 (> U) | `REJECT(construction)` | `REJECT(construction)` ✅ | `REJECT(construction)` ✅ |
| W05 | E5 witness weakened to SK five-part value (not > SK) | `REJECT(five-set witness)` | `REJECT(five-set witness)` ✅ | `REJECT(five-set witness)` ✅ |
| W06 | G3 definition swapped to pivot-beats-blue variant | `REJECT(target mismatch)` | `REJECT(target mismatch)` ✅ | `REJECT(target mismatch)` ✅ |
| W07 | G3 stability: control (original data) | `ACCEPT` | `ACCEPT` ✅ | `ACCEPT` ✅ |
| W08 | G3 stability: first block replaced by 0 matrix | `REJECT(negative pivot)` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| W09 | G3 stability: a non-locally-transitive model made tight | `REJECT(local transitivity)` | `REJECT(local transitivity)` ✅ | `REJECT(local transitivity)` ✅ |
| W10 | G3 stability: non-LT slack just below 1/125 | `REJECT(stability slack)` | `REJECT(stability slack)` ✅ | `REJECT(stability slack)` ✅ |
| W11 | G3 stability: rank-one weight 1/1000 -> D scaled x1000 fails | `REJECT(negative pivot)` | `REJECT(negative pivot)` ✅ | `REJECT(negative pivot)` ✅ |
| W12 | comparison: P7 U above 120/19607 | `REJECT(deletion bound)` | `REJECT(deletion bound)` ✅ | `REJECT(deletion bound)` ✅ |
| W13 | comparison: G3 U = 7/64 + 1e-9 | `REJECT(pivot bound)` | `REJECT(pivot bound)` ✅ | `REJECT(pivot bound)` ✅ |
| W14 | comparison: twotop U at 5B/2 lower enclosure | `REJECT(diamond deletion bound)` | `REJECT(diamond deletion bound)` ✅ | `REJECT(diamond deletion bound)` ✅ |
| H01 | AST audit control: injected '1/2' (true division) | `REJECT(unsafe syntax)` | `REJECT(unsafe syntax)` ✅ | `REJECT(unsafe syntax)` ✅ |
| H02 | AST audit control: injected float('1') | `REJECT(unsafe call)` | `REJECT(unsafe call)` ✅ | `REJECT(unsafe call)` ✅ |
| H03 | AST audit control: injected 'import os' | `REJECT(foreign import)` | `REJECT(foreign import)` ✅ | `REJECT(foreign import)` ✅ |
| H04 | AST audit: injected math.sqrt(2) (inexact float) | `REJECT` | `ACCEPT` ❌ | `REJECT(inexact math attribute)` ✅ |
| H05 | AST audit: injected math.pow(2, 3) (float pow) | `REJECT` | `ACCEPT` ❌ | `REJECT(inexact math attribute)` ✅ |
| H06 | AST audit: injected math.e (float constant) | `REJECT` | `ACCEPT` ❌ | `REJECT(inexact math attribute)` ✅ |
| H07 | AST audit: injected (7).__truediv__(2) | `REJECT` | `ACCEPT` ❌ | `REJECT(unsafe attribute)` ✅ |
| H08 | read() when loaded via a relative path (finds ./certificates) | `ACCEPT` | `CRASH(FileNotFoundError)` ❌ | `ACCEPT` ✅ |
| H09 | orbit_function on >21 slots (3-graphs, n=7) | `ACCEPT` | `WRONG_RESULT` ❌ | `ACCEPT` ✅ |

## 4. Literature and novelty-tag audit

### 4.1 Sources and how they were checked

Full texts were obtained as PDFs and read with `pdftotext`:

* SK arXiv:2612.14000 v3 and v4;
* Coregliano 1503.04124v2;
* Coregliano–Razborov 1501.04074;
* BLPP 2103.07047v2;
* Falgas-Ravry–Vaughan (FRV) 1201.4326;
* Schubr (Zenodo 25640335, ed. 8);
* Besevic hexagonmath 2612.01058v1 and 2612.00910v1.

AFTD OP-3410, OP-3412 and OP-4571 were read as HTML. Extended web searches found no newer competing bound.

### 4.2 Checks against the cited statements

| Item | Cited source statement (verified) | Status |
|---|---|---|
| G3 definition | SK v3 §5.5 / Prop 5.10(c): G_k = H_{(RB)^k}, v beats red, same colour forward, opposite colour backward; unique pivot | ✅ identical to candidate (and ≠ the other orientation conventions) |
| 7/64 and 5040(e/12)^6 | SK v3 Cor 1.8(b): (2k+1)4^{−k} ≤ I(G_k) ≤ (2k+1)(2k)!(e/4k)^{2k}; equality is not claimed for k = 3 (Remark 5.11: only G₂ ≅ T₅⁷ is sharp, via CPS) | ✅ |
| 7/32 rooting bound | Schubr Thm 3.3: 32·alt₆(T,c) ≤ n⁶+3n⁵, where alt counts both colour words. With SK Lemma 5.9 (ν = \|A\| = 1) this gives I(G3) ≤ 7·(1/32) = 7/32. AFTD OP-3412 gives the same 2^{1−m}. | ✅ derivation correct |
| C_m = m!/(2m)^m (e^m−e^{−m}−2m) | SK v3 ineq. (12) (= v4 eq. (11)): F^odd(t) ≤ λ(t)^n − λ(t)^{−n}. Drop the other odd sizes, subtract the singletons (nt = 2m), put t = 2m/n, and use λ(2m/n)^n → e^m. | ✅ valid specialisation. C₅ = 0.166087705387 and C₇ = 0.051762500207 (12 d.p., enclosure of e); C_m < A_m = m!(e/2m)^m. |
| 1.5668/16 | SK v3 App. B: "a flag-algebra computation on 7-vertex tournaments, carried out with a floating-point solver and not rounded to an exact certificate, suggests the upper bound 1.5668 for m = 5". The construction is 717435971/458066416 with weights (1,6,48,6,1)/62. | ✅ |
| 120/19607 | Besevic 2612.01058v1 Thm 1.1: 16806·count_{T6(P7)} ≤ n⁶ + 24·10¹⁵n⁵, so I(P7−v) ≤ 720/16806 = 120/2801. The Cauchy step I(P7) ≤ I(P7−v)/7 was re-proved by the auditor and is valid: P7 is vertex-transitive, and regularity stops a single outside vertex from replacing two different vertices. | ✅ (the comparator relies on an AI-assisted Lean preprint; the new U does not) |
| 1/64 regular-set bound | AFTD OP-3410: N(R_m,T) ≤ A_m(T) ≤ C(⌊(n+m)/2⌋,m) + C(⌊(n+m−1)/2⌋,m) → 4^{−k}. Its discussion says I(H) ≤ 4^{−k} for any regular H (prose inference). Schubr Thm 3.1 gives I(R₇) = 1/64. | ✅ |
| Carousel uniqueness | Coregliano Lemma 3.2: φ = φ_R ⇔ φ balanced and locally transitive | ✅ |
| B | BLPP Thm 4: i(C₃⁺) = (8 − 9∛3 + 3∛9)/8 ≈ 0.157500667. Claim 4.1 interval (0.157500667, 0.157500672) contains the auditor's enclosure. | ✅ |
| Controls | CR Thm 2.1: φ(Tr_k) ≥ k!/2^{C(k,2)}, so the cyclic triangle maximum is 1/4. FRV Thm 18: π_{4.2}(∅) = 3/4. Mantel gives 1/2. | ✅ |

### 4.3 Exact comparison inequalities

All were re-verified in `Fraction` (`independent_recheck.log`, CMP lines):

* G3: 7/32 − U = 7/64.
* E7: C₇ − U > 0.02232008.
* E5:
  * C₅ − U > 0.06817091;
  * 1.5668/16 − U = 41391077551/5040000000000000 > 8.21·10⁻⁶;
  * 16U = 493500608922449/315000000000000 < 1.5668.
* sandwich: C₅ − U > 0.07400412.
* P7:
  * 120/19607 − U = 4376007362773/14117040000000000000 > 3.099·10⁻⁷;
  * U − 5/817 = 8854689259/4117680000000000000 < 2.151·10⁻⁹;
  * 64U < 1 (also for other7).
* other7: 1/64 − U = 5039022572021/560000000000000.
* twotop and cone: 5B/2 − U > 0.26437451 and > 0.18796375 (∛3 bracketed at 10⁻¹³).
* All twelve 9-decimal rounded-up U values in the report are correct.

### 4.4 Per-target tag verdict

| Target | Claimed tag | Strongest located rigorous comparator | Exact gain | Auditor verdict |
|---|---|---|---|---|
| G3 | N2 | 7/32 (Schubr Thm 3.3 + SK Lemma 5.9) | 7/64; exact value closed | **N2 confirmed.** No source proves I(G3) = 7/64, or the one-colour-word alternating 6-set bound 2^{−6} that would imply it. The Lean4Human D256 page lists only the combined question as open. |
| E7 | N2 | C₇ (≈ 0.0518; candidate's own valid specialisation of SK (12)) | > 0.02232008 | **N2 retained under the stated definition, with F5 disclosure.** The certified 64U ≈ 1.884 is above SK's uncertified "< 1.7" remark. |
| P7 | N2 | 120/19607 (via Besevic Thm 1.1) | 4376007362773/14117040000000000000 | **N2 confirmed** (gap to 5/817 below 2.151·10⁻⁹) |
| other7 | N2 | 1/64 (all regular types) | 5039022572021/560000000000000 | **N2 confirmed.** No individual-type bound located. |
| E5 | N1 | 1.5668/16 (numerical); C₅ (rigorous) | 41391077551/5040000000000000 vs numerical | **N1 confirmed.** First exact certificate below SK's floating value. |
| sandwich, twotop, cone | N0 | C₅; 5B/2 (BLPP + deletion) | large | **N0 confirmed** (conservative, as the candidate states) |
| Reg7, C3, Mantel, two_triples | N0 | AFTD/Schubr 1/64; CR 1/4; Mantel 1/2; FRV 3/4 | 0 | **N0 confirmed** |

**Not independently verified:**

* The claim that Besevic's cited arXiv:2602.18625 is an unrelated solar-cycle paper. Besevic's reference [3] does cite that ID for "Inducibility of 5-vertex tournaments".
* Wall's repository, and Coregliano–Parente–Sato.

None of these affects any tag.

## 5. Patch verification (`candidate_hardening.patch`)

The patch is a unified diff over `verify_flag_algebras.py` (F1–F4) and `CANDIDATE_REPORT.md` (F5–F6). It applies with `patch -p1` from the package root.

On a temporary writable copy of the full snapshot (`patch_verification.log`):

1. **Patch applies.** `patch -p1 --dry-run` and `patch -p1` both apply cleanly.
2. **Candidate audit script, all 3 modes.** The candidate's own `./audit_flag_algebras.sh` runs verify and mutate in each mode.
   * Verifier: **PASS 12 certificates**, stdout SHA-256 `307ae496…fa2ae` in all 3 modes.
   * Mutation suite: **1547/1547 killed**, `b4579c9a…71f` in all 3 modes.
   * stderr is 0 bytes everywhere.
   * The outputs are **byte-identical to the unpatched snapshot**: `verification.txt` and `mutation_audit.txt` both compare equal.
3. **Boundary suite.** `check_boundaries.py <patched copy>` gives **97/97 as expected, 0 deviations**; F1–F4 are closed.
4. **Certificates unchanged.** The certificates are untouched, so the independent recheck (12/12 PASS, 3× R4 `338d8dc1…5d19`) applies unchanged.

The temporary copies were deleted.

## 6. Files in this directory

| File | Purpose |
|---|---|
| `BLINDED_AUDIT_VERDICT.md` | This verdict |
| `independent_flag_algebras_recheck.py` | Zero-shared-code exact recheck (pure stdlib, self-audited: no floats, `/`, `**` or `assert`) |
| `check_boundaries.py` | 97 boundary-condition tests against the candidate verifier (optional arg: a patched copy) |
| `candidate_hardening.patch` | Fixes F1–F6 (`patch -p1`) |
| `independent_recheck.log` | Full recheck stdout |
| `R4_parity.log` | 3-mode digests for the recheck and the boundary suite |
| `boundaries_original.log`, `patched_boundaries.log` | Boundary-suite runs on the original snapshot and the patched copy |
| `snapshot_integrity.log`, `candidate_parity_repro.log`, `patch_verification.log` | Integrity, candidate reproduction and patch evidence |
| `BRIEF_BLINDED_FLAG_ALGEBRAS_AUDIT.md`, `claude_opus_35_audit.log` | Pre-existing (task brief, session transcript); left untouched |
