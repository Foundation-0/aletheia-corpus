# Blinded audit verdict: classical-code exact-rational Terwilliger SDP suite

**Verdict: `PASS_WITH_FIXES`**

The mathematics checks out. All 101 upper-bound certificates are sound and reproduce exactly under a zero-shared-code first-principles recheck. The Delsarte LP optima, the 20 sharp witnesses and the distance-6 lower bounds are all correct, and every release count matches. The `N0` tags are accurate. No adversarial probe escaped either candidate verifier. There are **no blockers**.

The "fixes" are two robustness defects in the verifiers (N1, N2), corrected by `candidate_hardening.patch`, plus some documentation and citation precision items (N3–N7). None of them affects any proved bound.

- Snapshot: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/classical_terwilliger_blinded_r1/`. This audit opened it read-only and never wrote to it.
- Manifest SHA-256: `f52091f8807cf3a58ecbf3b5077527ae3566871362e9b41eae98cde6de78ecbd`.
- Interpreter: CPython 3.14.8. Audit date: 2026-12-30.

## Audited counts (all recomputed independently)

| Quantity | Claimed | Recomputed | Match |
|---|---:|---:|:-:|
| Certificates | 101 | 101 | ✓ |
| Parameter sets | 71 | 71 | ✓ |
| Parameter sets with integer gain over Delsarte LP, base proofs | 46 | 46 | ✓ |
| Parameter sets with integer gain, any proof | 53 | 53 | ✓ |
| Certificates with integer gain | 75 | 75 | ✓ |
| Sharp witnesses (code size = certified floor) | 20 | 20 | ✓ |
| Witness codewords checked | 13,747 | 13,747 | ✓ |
| Dual PSD blocks | 4,828 | 4,828 | ✓ |
| Free orbits (one dual inequality each) | 10,464 | 10,464 | ✓ |
| Pivot positions | 25,710 | 25,710 | ✓ |
| Positive pivots (total rank) | 17,990 | 17,990 | ✓ |
| Cut multipliers re-derived | — | 5,660 | — |

The certificates split by family as 38 binary (H2), 27 constant-weight (J), 20 ternary (H3) and 16 quaternary (H4). The rank total of 17,990 was reached with a third pivot order: primitive-part Schur complements, taking the last positive pivot first. Rank does not depend on pivot order, so this independently confirms both candidate eliminations.

## 1. Snapshot integrity and candidate suite execution

- **Integrity.** `sha256sum -c SHA256SUMS` gives 113/113 OK. The list covers every file exactly, with nothing missing and nothing extra. The blinded recheck repeats this in Python.
- **The candidate scripts cannot run in place.** Both verifiers write their report next to themselves, and the snapshot is read-only (see N1). They were therefore run on writable copies under `work/`, with `TMPDIR` pointed inside the working directory.
- **Results in each of `-I -B`, `-I -O -B` and `-I -B -W error`:**
  - `verify_classical_terwilliger.py` exits 0 with 0 stderr bytes. It prints "Verified 101 certificates, 4828 dual blocks, 10464 free orbits, 20 sharp witnesses".
  - `independent_recheck.py` exits 0 with 0 stderr bytes. It reports 101 proofs and 13,747 witness words.
  - `mutate_classical_terwilliger.py` exits 0 with 0 stderr bytes. It kills 608 of 608 mutations.
  - Across the three modes, stdout is byte-identical. The three generated reports are byte-identical to the snapshot's copies.
  - `run_r4.py` reports 9/9 executions, zero stderr and identical outputs.
- **Static scan (AST).** Neither checker contains float literals, `float`, `complex`, `sqrt`, numpy, scipy or bare `assert`. Every `open()` is inside a `with` block. Both checkers pass under `-X dev -W error`, which shows no `ResourceWarning`.
  - The only `/` operators in the primary checker are `pathlib` joins.
  - `math.floor` is applied only to a `Fraction`, which is exact.
  - The generator (`generate_classical_terwilliger.py`) uses floats, NumPy, SciPy and Clarabel, as disclosed. It is outside the proof.

## 2. Zero-shared-code first-principles recheck (`blinded_recheck_classical_terwilliger.py`)

The recheck is pure standard library and uses only `int` and `Fraction`. It has zero float literals and imports nothing from the snapshot. It produced `blinded_recheck_report.json` (SHA-256 `1b20a9ec…cd86fd`).

**R4 parity.** Under `-I -B`, `-I -O -B` and `-I -B -W error` it exits 0 with 0 stderr bytes. Stdout is byte-identical across modes (SHA-256 prefix `587a0d27…`), and so is the JSON report.

### 2.1 Block algebra, derived from scratch and validated by brute force

**Model.** A code is moved by a uniformly random automorphism. Write `x` for Pr[triple ⊂ image]/ρ. This depends only on the orbit label (sorted distances, `h`). Two matrices are PSD by construction:

- `E[z_o z zᵀ]/ρ`, with entries `x`;
- `E[(1−z_o) z zᵀ]/ρ`, with entries `p_{d(u,v)} − x`.

Every block entry is `b_iᵀ(·)b_j` for explicit signed-transversal vectors:

- **Binary Hamming H(n,2)** (Schrijver 2005): `k` marked coordinate pairs, with signs from which element of each pair is chosen.
- **Johnson J(n,w)** (Schrijver 2005): `a` pairs inside the anchor and `b` pairs outside it, acting on the removed and added sets.
- **Nonbinary H(n,q), q = 3, 4** (Gijswijt–Schrijver–Tanaka 2006): `a` contrast coordinates carry a sum-zero symbol function φ, and the other coordinates use the constant function. The `h` invariant appears through `[X^h](1−X)^a(1+(q−2)X)^{t−a}`.

My closed forms come from counting sign agreements: `sig(N,k,i,j,t)` times the colour polynomial. They were checked against **explicit vector constructions** over all words, for binary n ≤ 7, ternary n ≤ 5, quaternary n ≤ 4 and six small Johnson spaces. That is 821 block entries, and every one matches exactly.

Every PSD block was also checked on 56 actual codes, 1,352 block instances in all.

**Entry-by-entry agreement with the candidate.** This comparison is in `blinded_adversarial_probes.py`, which may load candidate code; the recheck itself never does. Over all 101 (parameter set, level) model instances and all 4,828 blocks, the following are **identical** to my derivation, with zero mismatches:

- every one of the primary checker's 124,186 block-entry linear forms;
- every one of the second checker's 222,662 forms;
- all 10,565 orbit multiplicities;
- all 1,237 Delsarte rows.

### 2.2 Dual feasibility and exact PSD for all 4,828 blocks

Each block passes these checks:

- symmetric integer matrix, exact dimension, and exact block inventory;
- exact PSD by primitive-part Schur complement;
- any zero diagonal forces its whole Schur row and column to be zero. This catches a nonzero Schur row hidden behind a zero pivot.

The dual objective is accumulated over the full double sum `Σ_{u,v} Y_uv B_uv`, plus the nonnegative Delsarte and cut multipliers. On top of that:

- **Inequalities.** Every free orbit satisfies its exact dual inequality: pair orbits `−F ≥ D·v_i`, triple orbits `−F ≥ 0`.
- **Slacks.** All 10,464 advertised slack strings are **reproduced exactly**.
- **Bounds.** Each bound `1 + F₀/D` equals the claimed `bound`, and `upper = ⌊bound⌋`.
- **Delsarte rows.** These are justified independently as `fᵀ(Σ p_i A_i)f ≥ 0` for explicit common eigenvectors `f`. The Krawtchouk and Eberlein eigenvalues were confirmed by computing `A_i f` over every word: 118 checks.

### 2.3 Strengthened certificates: every cut is sound

Each cut row was rebuilt from its combinatorial argument with my own enumerators and cap bound. All 27,100 rows that the checkers can generate are identical across all three implementations. The cut inventories agree once rows that are identically zero are excluded, which both candidates already do and my checker now refuses.

- **`T` (conditional triple), `g·x ≤ c·p_i`.** Given codewords `o` and `u`, the possible third words of a fixed shape form a constant-composition code with coordinate groups. For q-ary codes these are `supp(u)` split into o-symbol / u-symbol / other(q−2), and the complement split into 0 / nonzero(q−1). For Johnson codes they are the four Venn blocks. `c` is a valid upper bound on that code. Base proofs use `c = g`, which is triple-by-pair domination.
- **`S` (shell), `v_i p_i ≤ C`.** `C` bounds the number of codewords at distance `i` from a codeword.
- **`D` (Johnson degree).** Codewords containing each `t`-subset of the anchor number at most `C`, so `Σ_i C(w−i,t) v_i p_i ≤ C(w,t)·C`.
- **`B` (local packing, q ≥ 3, d ∈ {4,5,6}).** About any centre:
  - for `d = 2b`, at most one word lies within distance `< b` and it excludes shell `b`, whose words must have disjoint supports;
  - for `d = 2b+1`, at most one word lies within distance `≤ b`; mode 1 additionally uses that shell `b+1` must avoid the support of a word at distance `b`.

  Multiplying by the pair event and averaging gives a valid row for every centre profile. My shell enumerator (multinomial) was checked against explicit word enumeration in 784 cases.
- **Cap bound.** The argument uses the word count, then integer Plotkin (balanced bin squares, with Cauchy as the continuous bound), then pigeonhole on the busiest coordinate-symbol bin, recursively. I re-implemented it independently. It gives identical values on all 1,011 distinct cap instances used by the certificates. For the 142 instances small enough for exact maximum-clique search, the cap **equals** the true maximum, so the bound is tight and sound there.
- **Odd-size step, `A(17,6) ≤ 340`.** Assume a code of size ≥ 341 and take a subcode of exactly 341 words. For each character χ, `Σ_c χ(c)` is a sum of an odd number of ±1, so its square is at least 1. Averaging over weight-`k` characters gives `341·L_k − 1 ≥ 0`. With these `O` rows the dual proves `M ≤ 1135625667…/3333333330… < 341`, a contradiction, so `A(17,6) ≤ 340`. The `O` rows were also confirmed on 47 actual codes of odd size.
- **Soundness tests on codes.** Every row of every family, base and strengthened, was evaluated on 56 greedy and random codes across 14 small spaces. That is 5,092 evaluations, with no violations.

### 2.4 Delsarte LP exactness and sharp witnesses

- **LP optimality.** For all 71 parameter sets (all 101 certificates), the primal is feasible and nonnegative and satisfies every Delsarte row. The dual is nonnegative and feasible, and the primal value equals `1 + Σy` and the stated `lp` field. Weak duality then certifies optimality.
- **Witnesses.** All 13,747 words of the 20 witnesses were checked for alphabet, length, constant weight where relevant, distinctness, cardinality equal to `U`, and exact pairwise minimum distance. The minimum distances are:
  - Golay codes 7 and 8; Nordstrom–Robinson 6; ternary Golay codes 5 and 6; hexacode 4;
  - Steiner systems S(3,4,10), S(3,6,22), S(4,7,23), S(5,8,24); weight-11 Golay words, 1,288 of them at distance 8.

  So each `U` is exact for the 20 sharp cases.

### 2.5 Distance-6 disproof (quadratic-residue colouring)

Label the coordinates by distinct residues mod `p` and class each `w`-subset by (Σ labels, Σ labels²) mod `p`. Exchanging one or two points cannot preserve both sums, so each class has minimum distance at least 6.

| Case | p | Pigeonhole ⌈C(n,w)/p²⌉ | Largest class found | Min distance in that class | Certified upper |
|---|---:|---:|---:|---:|---:|
| A(22,6,6) | 23 | **142** | 145 | 6 | 462 |
| A(23,6,7) | 23 | **464** | 465 | 6 | 1518 |
| A(24,6,8) | 29 | **875** | 886 | 6 | 4554 |

The claimed bounds 142, 464 and 875 are correct. Each largest class was verified exhaustively, as were 41 further classes per case.

## 3. Adversarial attack and hardening probes (`blinded_adversarial_probes.py`)

The probes ran against disposable copies of both candidate checkers. Original-tree results are in `blinded_adversarial_probes_results.json`; patched-tree results are in `blinded_adversarial_probes_results_patched.json`.

**Overall:** 601 in-process probes and 18 file-level probes. 592 must be rejected and 27 are valid controls. **Escapes on the original candidate checkers: 0.**

| Category | Probes | Must reject | Escapes (primary / second / blinded) |
|---|---:|---:|:-:|
| Parser literals: `-0`, floats, NaN/Inf, booleans, null, 1001/4301-digit ints, lone surrogates in values and keys, `\n`, NUL, DEL, non-ASCII, BOM, duplicate (escaped) keys, trailing data, deep nesting | 35 | 29 | 0/0/0 |
| Regex anchors: trailing `\n`, leading space, `+`, `-0\n`, `1/1`, `07` in id, bound, lp, tag, level and lp_dual | 70 | 70 | 0/0/0 |
| Type confusion: `true`/`false` as integers, strings and floats as integers | 30 | 30 | 0/0/0 |
| Statement binding: payload/statement swap, sibling transplant, `upper ±1`, weaker valid bound claim, inflated `lp`, strengthened payload relabelled base, witness flag flip | 39 | 39 | 0/0/0 |
| Manifest: omitted, extra or duplicate record; re-serialised manifest | 5 | 4 | 0/–/– |
| PSD forgeries, fully re-forged (slacks, bound and statement made consistent): non-PSD origin entry, zero pivot with coupled row, Schur-hidden coupled zero pivots, indefinite minor, asymmetry | 66 | 66 | 0/0/0 |
| Negative Delsarte or cut multipliers (re-forged) | 18 | 18 | 0/0/0 |
| Foreign or malformed cut names, including vacuous `B.0.0.0.0.0` (re-forged) | 132 | 132 | 0/0/0 |
| Slack inventory and values, plus a PSD-preserving tamper that drives an orbit negative | 44 | 44 | 0/0/0 |
| LP forgeries | 33 | 33 | 0/0/0 |
| Witnesses: duplicate, wrong alphabet, `9`, short/long/newline words, missing/extra word, distance and weight violations | 47 | 47 | 0/0/0 |
| Odd-size misuse: even hypothesis size, `O` cut outside the odd level | 11 | 11 | 0/0/0 |
| Structure: extra or missing block, ragged row, zero denominator, unknown field | 55 | 55 | 0/0/0 |
| Valid controls: unmodified certificates, all multipliers ×3 | 16 | 0 | no false rejects |
| File level: symlinked certificate, manifest or directory; extra hidden file; missing file; subdirectory; one-byte tamper | 14 | 14 | 0 / 0 |

**File-level and resource probes:**

- **Read-only release (valid control):** both candidates **crash** with `PermissionError`; see N1.
- **`-X dev -W error`:** both pass, so no unclosed handles were found.

**Crash-rejects on the original tree** are inputs rejected only by an uncaught non-`ValueError`. There were two:

- depth-100,000 JSON in both checkers (`RecursionError`);
- depth-3,000 JSON in the primary, because its `visit()` is recursive.

These are not escapes; see N2.

**After `candidate_hardening.patch`** (verified on a fresh patched copy):

- 0 escapes, 0 false rejects and 0 crash-rejects. The read-only control passes in both checkers with the report argument `-`.
- Patched `SHA256SUMS` passes 113/113.
- Both checkers still verify all 101 certificates, and their reports are byte-identical to the snapshot's.
- The mutation suite still kills 608/608, and `run_r4.py` passes 9/9.
- The blinded recheck passes against the patched tree.

## 4. Prior-art and scope audit (`PRIOR_ART_CLASSICAL_CODES.md`)

Brouwer's live tables B2, BJ, B3 and B4 were fetched on 2026-12-30 and compared cell by cell with the candidate's "Brouwer" column for all 71 parameter sets. **Every cell matches.**

The `N0` tag is **correct for all 101 certificates**:

- No certified floor is below the best published upper bound.
- Every binary and constant-weight floor equals or exceeds the B2/BJ upper bound. The literature results cited for these all check out against their abstracts:
  - A(17,6) ≤ 340 (the AVZ odd-size line on Brouwer's `lpdetail.html`);
  - GMS 673, 1237, =256, 47, 84;
  - Polak's A(22,8,10) = 616 and A(22,8,11) = 672;
  - LPS A₄(7,4) ≤ 155;
  - Polak's A₄(9,6) ≤ 120 and A₄(10,6) ≤ 480.
- The four strengthened nonbinary floors **do** improve Brouwer: 2513 < 2561, 1553 < 1557, 2044 < 2045 and 1760 < 1780. However, the K26 values (2489, 1542, 2015, 1653) are lower in all four cases, as the candidate states.

The values in the Schrijver (2005) tables (142, 274, 228) were not re-fetched; they are consistent with the base floors recomputed here.

## Findings

### Blockers

None.

### Non-blockers

- **N1 (hardening; fixed by patch). The verifiers fail on read-only release media.**
  - Both verifiers check all 101 certificates and then crash with `PermissionError` while writing their report into the release directory, exiting 1 with a traceback.
  - The documented reproduction ("Run these commands in the release directory") therefore fails on a read-only snapshot like the one supplied.
  - The patch adds an optional single argument: a writable report path, or `-` to skip the report. Default behaviour and R4 are unchanged.
- **N2 (hardening; fixed by patch). Adversarially deep JSON crashes the parsers.**
  - It raises `RecursionError`, not the clean `ValueError` path: in both checkers via `json.loads`, and in the primary already at about 1,000 levels via the recursive `visit()`.
  - Nothing is ever accepted. The manifest is parsed before its pin is checked, and certificates are parsed only after their digest check.
  - The patch catches `RecursionError` and makes `visit()` iterative.
- **N3 (diagnostics; not patched).** `independent_recheck.py` reports almost every failure as `malformed proof`, which makes triage harder. No security impact.
- **N4 (documentation). The "proposed distance-6 equalities" are never stated.**
  - The release calls them false but never says what values were proposed, or by whom.
  - What can be verified is the lower bounds: 142/464/875 (largest classes 145/465/886). Whether they refute the proposal cannot be checked from the release itself, so the proposed values should be quoted.
- **N5 (citation precision). Chang's arXiv:2611.00173 v1 is dated 30 October 2026.** The release cites it as "November 2026". Its abstract states 673, improving the 693 then listed in Brouwer's table. The BJ cell now shows 667, attributed to "Cha"; the release's statement about that is consistent.
- **N6 (citation precision). The K26 version and earlier December releases.**
  - The four K26 values appear in the Benchmarque comparison article, which refers to release **v1.0.1**. The cited v1.0.0 release page does not list the cell values, and Zenodo shows a newer version exists.
  - The same article gives earlier December values: Hashimoto (Dec 7) and Vander Galien (Dec 13) give 2524, 1545, 2043 and 1754. Those already beat three of the four strengthened floors (1553, 2044, 1760).
  - `N0` is unaffected, but the comparison text should cite v1.0.1 and the earlier releases' values.
- **N7 (scope note). The checkers' trust root is their own source.** The checkers authenticate a fixed release through the embedded manifest pin. As the release itself states, this does not authenticate a wholesale replacement of release plus checker. This is expected and documented.

## Limits of this audit

- **Cap bounds.** Soundness for the larger cap instances rests on the re-derived proof (Plotkin, balanced squares and bin pigeonhole) and an independent implementation that agrees exactly. Exact maximum-clique search was feasible only for 142 of the 1,011 instances, and all 142 are tight.
- **Block closed forms.** These were brute-force validated for small n. For n up to 24 they are the proved signed-transversal identity.
- **Prior art.** This compared live tables and abstracts. It is not a full literature survey, and no external certificates were executed.
- **Process notes.**
  - Public web pages were fetched for the prior-art audit only, and no private data was sent.
  - At the very start, two scratch file lists were written briefly to `/tmp` for the checksum-coverage diff and deleted immediately. Every later run used `work/` only, with `TMPDIR` set there.
  - The snapshot was never written to.

## Deliverables

| File | Purpose |
|---|---|
| `blinded_recheck_classical_terwilliger.py` | Zero-shared-code exact recheck (int/Fraction only) |
| `blinded_recheck_report.json` | Its report: per-certificate results, cap instances, colouring data, claim comparison |
| `blinded_adversarial_probes.py` | Attack suite plus three-way derivation agreement |
| `blinded_adversarial_probes_results.json` | Original candidate checkers: 0 escapes |
| `blinded_adversarial_probes_results_patched.json` | Patched checkers: 0 escapes, 0 crashes, 0 false rejects |
| `candidate_hardening.patch` | Unified diff against the snapshot root, applied with `patch -p1` |
| `reproduce_audit.sh` | End-to-end reproduction |

## Reproduction

```sh
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/classical_terwilliger_blinded_audit_r1
./reproduce_audit.sh        # about 7 minutes; never writes into the snapshot

# individual steps
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C TMPDIR=$PWD/work/tmp
SNAP=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/classical_terwilliger_blinded_r1
(cd "$SNAP" && sha256sum -c SHA256SUMS)
for m in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $m blinded_recheck_classical_terwilliger.py "$SNAP" work/r4/blinded_$(echo $m | tr -d ' -').json
done
python3 -B blinded_adversarial_probes.py "$SNAP"
cp -a "$SNAP" work/patched_release && chmod -R u+w work/patched_release
(cd work/patched_release && patch -p1 < ../../candidate_hardening.patch && sha256sum -c SHA256SUMS \
  && python3 -I -B verify_classical_terwilliger.py && python3 -I -B independent_recheck.py \
  && python3 -I -B mutate_classical_terwilliger.py && python3 -I -B run_r4.py)
```

Artifact SHA-256 values:

| File | SHA-256 |
|---|---|
| `blinded_recheck_classical_terwilliger.py` | `f52f27b4aaa8a6ab0046f7e191817e3c3bd7ccd023617fab2dc1d27bcddfa2f2` |
| `blinded_recheck_report.json` | `1b20a9ec2fa58c44a4a4902456ca91318760acebbb3c575713cd0ba671cd86fd` |
| `blinded_adversarial_probes.py` | `83c469350fb2ee5da7f99cf80034bac5edf91c70a5b29f77c999b44dc8d1acb3` |
| `candidate_hardening.patch` | `f0190afb791b2c8c47888062f6cf6ac2fb22d7c6697ddea809ee1e7b24207343` |
