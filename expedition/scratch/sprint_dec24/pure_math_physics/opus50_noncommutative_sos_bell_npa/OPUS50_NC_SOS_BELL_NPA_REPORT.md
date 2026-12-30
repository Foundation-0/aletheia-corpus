# OPUS50 — Exact-Rational Noncommutative SOS Certificates for Bell / Contextuality / NPA / DI-Randomness

**Status: SEALED.** 24 of 24 certificates are VERIFIED by the trusted zero-float verifier and RECHECKED by an
independent zero-shared-code checker. The mutation suite kills **1140/1140** mutants (202 classes, 0
survivors, 0 crashes, 0 wrong-reason kills). **3x R4** parity holds for all three scripts. `SHA256SUMS`
verifies.

## 0. What a certificate proves

Each certificate is a polynomial identity in a quotient \*-algebra. The letters are Hermitian, either
involutions X²=1 or projectors P²=P, with orthogonality PQ=0 and commutation between compatible letters:

  U·1 − B + Σᵢ μᵢ (Cᵢ − cᵢ·1) + Σᵢ (fᵢ Cᵢ + Cᵢ fᵢ†) = Σ_{a,b} Q_ab · red(m_a† m_b),  with Q = Qᵀ ⪰ 0 rational.

The identity is checked coefficient by coefficient after reduction to normal form. Q ⪰ 0 is checked by
exact fraction-free LDLᵀ (Bareiss): every pivot is ≥ 0, and every zero pivot must have an identically
zero remaining Schur row/column. Together these prove ⟨B⟩ ≤ U for every state and every operator
representation of the relations, in a Hilbert space of any dimension, whenever ⟨Cᵢ⟩ = cᵢ.

The ideal terms fᵢCᵢ + Cᵢfᵢ† are allowed only when Cᵢ is a Hermitian projector with cᵢ = 0. They are used
only by A10 (Hardy). Each certificate also carries an exact Gaussian-rational finite-dimensional
realization (ρ, operators) that attains L = Tr(ρB) ≤ U. So the true quantum value (at that NPA level) lies
in [L, U], and **sharp** means U = L exactly.

## 1. Certificate table (all 24)

The pivot counts come from the verifier's exact Bareiss LDLᵀ on the integer-scaled Gram matrix:
**+** = positive pivots (= Gram rank), **0** = zero pivots, each with a verified identically-zero remaining
Schur row, **−** = negative pivots (any negative pivot is a rejection).

Long rationals are abbreviated here. The full exact values are in `verification_report.json`, the
certificates, and the pinned `STATEMENTS` table in `verify_nc_sos_bell.py`.

| ID | Family | NPA level | Exact rational U (decimal, truncated) | Witness L | Gap U−L | Sharp | Classical | Basis | Pivots +/0/− | dim | Novelty | Status |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| A01_CHSH | Bell | 1 | `141421356237477/50000000000000` (2.828427124749540) | 2.828427124745073 | 4.466e-12 | no | 2 | 5 | 5/0/0 | 4 | `N0` | VERIFIED |
| A02_tilted_CHSH_alpha_2_7 | Bell | 1+AB | `20/7` | 20/7 | 0 | **yes** | 16/7 | 9 | 5/4/0 | 8 | `N0` | VERIFIED |
| A03_tilted_CHSH_alpha_14_17 | Bell | 1+AB | `52/17` | 52/17 | 0 | **yes** | 48/17 | 9 | 5/4/0 | 8 | `N0` | VERIFIED |
| A04_Mermin3 | Bell | 1+ABC_terms | `4` | 4 | 0 | **yes** | 2 | 5 | 4/1/0 | 8 | `N0` | VERIFIED |
| A05_Svetlichny3 | Bell | 1+AB+AC+BC | (5.656854249500120) | 5.656854249485087 | 1.503e-11 | no | 4 | 19 | 19/0/0 | 8 | `N0` | VERIFIED |
| A06_GYNI_3party | Bell | 1+AB+AC+BC+ABC | `1/4` | 1/4 | 0 | **yes** | 1/4 | 27 | 1/26/0 | 1 | `N0` | VERIFIED |
| A07_Peres_Mermin | Contextuality | 1+contexts | `6` | 6 | 0 | **yes** | 4 | 7 | 6/1/0 | 4 | `N0` | VERIFIED |
| A08_KCBS_pentagon | Contextuality | 1 | (2.236067977500830) | 2.236067977499779 | 1.050e-12 | no | 2 | 6 | 6/0/0 | 3 | `N0` | VERIFIED |
| A09_Elegance_Gisin | Bell | 1 | (6.928203230299170) | 6.928203230271057 | 2.811e-11 | no | 6 | 8 | 8/0/0 | 4 | `N0` | VERIFIED |
| A10_Hardy_paradox | Bell (constrained) | 1+AB | (0.090169943799420) | 0.090169943749465 | 4.995e-11 | no | 0 | 9 | 9/0/0 | 4 | `N0` | VERIFIED |
| A11_BC3_chained | Bell | 1 | (5.196152422745330) | 5.196152422702226 | 4.310e-11 | no | 4 | 7 | 7/0/0 | 4 | `N0` | VERIFIED |
| A12_BC4_chained | Bell | 1 | (7.391036260150370) | 7.391036260085495 | 6.487e-11 | no | 6 | 9 | 9/0/0 | 4 | `N0` | VERIFIED |
| B01_I3322_L1AB | NPA Level | 1+AB | `6286774943697/25000000000000` (0.251470997747880) | 1/4 | 1.471e-3 | no | 0 | 16 | 16/0/0 | 16 | `N0` | VERIFIED |
| B02_I3322_L2 | NPA Level | 2 | `12546986569639/50000000000000` (0.250939731392780) | 1/4 | 9.397e-4 | no | 0 | 28 | 28/0/0 | 16 | `N0` | VERIFIED |
| B03_I3322_L3 | NPA Level | 3 | `1254427955181/5000000000000` (0.250885591036200) | 1/4 | 8.856e-4 | no | 0 | 88 | 88/0/0 | 16 | `N0` | VERIFIED |
| B04_CGLMP3_L1AB | NPA Level | 1+AB | (2.914854216012710) | 2.914854215507134 | 5.056e-10 | no | 2 | 25 | 25/0/0 | 9 | `N1_provisional` | VERIFIED |
| B05_CGLMP3_L2 | NPA Level | 2 | (2.914854215612620) | 2.914854215507134 | 1.055e-10 | no | 2 | 41 | 41/0/0 | 9 | `N1_provisional` | VERIFIED |
| B06_CGLMP4_L1AB | NPA Level | 1+AB | (2.972698267223650) | 2.972698267094636 | 1.290e-10 | no | 2 | 49 | 49/0/0 | 16 | `N1_provisional` | VERIFIED |
| B07_CGLMP4_L2 | NPA Level | 2 | (2.972698267598940) | 2.972698267094636 | 5.043e-10 | no | 2 | 85 | 85/0/0 | 16 | `N1_provisional` | VERIFIED |
| B08_I4422_L1AB | NPA Level | 1+AB | `14700898234977/50000000000000` (0.294017964699540) | 0.287868304531956 | 6.150e-3 | no | 0 | 25 | 25/0/0 | 9 | `N0` | VERIFIED |
| B09_I4422_L2 | NPA Level | 2 | `28826698193287/100000000000000` (0.288266981932870) | 0.287868304531956 | 3.987e-4 | no | 0 | 49 | 49/0/0 | 9 | `N0` | VERIFIED |
| C01_DI_randomness_CHSH_s46_17 | DI-Randomness | 1+AB+E | `12/17` | 12/17 | 0 | **yes** | 2 (CHSH) | 18 | 10/8/0 | 16 | `N0` | VERIFIED |
| C02_DI_randomness_CHSH_s14_5 | DI-Randomness | 1+AB+E | `3/5` | 3/5 | 0 | **yes** | 2 (CHSH) | 18 | 10/8/0 | 16 | `N0` | VERIFIED |
| C03_DI_randomness_CHSH_s82_29 | DI-Randomness | 1+AB+E | `15/29` | 15/29 | 0 | **yes** | 2 (CHSH) | 18 | 10/8/0 | 16 | `N0` | VERIFIED |

**Sharp certificates (zero gap): 8** — A02, A03, A04, A06, A07, C01, C02, C03. Every other
certificate is within the exactly checked analytic reference tolerance
(`L ≤ ref ≤ U ≤ ref + tol`) where a closed-form reference exists. That covers A01, A05, A08–A12 with
tol = 10⁻¹⁰, and B04/B05 with tol = 10⁻⁷ against 1 + √(11/3). The comparisons with surds are exact
rational squaring comparisons; no floats are involved.

### Honest notes on the table

- **I3322 (B01–B03): the witness is the qubit value 1/4, not the quantum supremum.** The gap U − L is
  dominated by L. The I3322 maximum ≈ 0.2508753845 is not attained in finite dimension
  (Pauwels; Coladangelo; see the ledger). We do not claim a d = 3 violation of 1/4.
- **B03 carries rounding slack.** U(B03) = 0.250885591 is about **1.0 × 10⁻⁵ above** the floating-point
  NPA level-3 value 0.25087556 (Tavakoli et al. RMP 2024, Table II). Exact rounding of the level-3 Gram
  matrix only succeeded with PSD margin δ = 10⁻⁵ (`generation_log.txt`). B03 is still strictly tighter
  than B02 (0.250939731). It is **looser** than the published exact I3322 bounds of Mghirbi
  (0.2508753855) and Douglas (0.250875388108…).
- **B01/B02 slack** relative to the published float NPA values (0.25147090 / 0.25093972) is about
  10⁻⁷ / 10⁻⁸.
- **B07 is not tighter than B06.** Exact NPA level 2 ⊇ 1+AB for CGLMP, so the true level-2 value is ≤ the
  1+AB value. Our certified U(B07) = 2.972698267599 is 3.8 × 10⁻¹⁰ *above* U(B06), purely from rounding
  slack. Both are within 5.1 × 10⁻¹⁰ of the exact realization L. The same remark applies, in principle,
  to every non-sharp pair. B05 < B04 and B09 < B08 do hold.
- **I4422 (B08/B09):** L = 0.287868304531956 is an exact rational real-qutrit see-saw realization,
  matching Pál–Vértesi's 0.2878683. B09's U is 3.99 × 10⁻⁴ above it. The level that closes this gap
  (Pál–Vértesi's 2+aa′b, planned as `B10_I4422_L2AAB`) **was never produced**; see §6.
- **C01–C03 scope.** Eve is a single binary projector E commuting with Alice's and Bob's observables, and
  the constraint is ⟨CHSH⟩ = s exactly. This is the standard NPA formulation of the guessing probability
  of A0. The certificates give P_guess ≤ 12/17, 3/5, 15/29 at s = 46/17, 14/5, 82/29. These equal the
  analytic Pironio et al. (2010) / Masanes–Pironio–Acín (2011) curve ½ + ½√(2 − s²/4) at Pythagorean
  points, so H_min(A0|E) ≥ −log₂ U at those exact s. "Classical 2" in the table is the local CHSH
  maximum, i.e. every s > 2 is nonlocal.

## 2. Trusted verifier — `verify_nc_sos_bell.py` (zero-float, zero-trust)

`python3 -I -B verify_nc_sos_bell.py` → exit 0, `ALL_PASS: true`, `n_verified: 24/24`, `manifest: OK`,
self-audit violations `[]`.

Input checks enforced (each one is exercised by the mutation suite, §4):

- **Strict JSON.** The input must be pure-ASCII bytes. `object_pairs_hook` rejects duplicate keys at every
  depth. `parse_float` raises on any float literal, including `1.0` and `1e3`. `parse_constant` raises on
  `NaN` / `Infinity` / `-Infinity`. The file must be byte-identical to its canonical re-serialisation, so
  leading/trailing whitespace, pretty-printing and key order are all rejected.
- **String walk (new in this session).** Every decoded string, keys included, must be printable ASCII
  0x20–0x7e. This rejects control characters and **escaped unpaired UTF-16 surrogates**
  (`"\ud800"`, `"\udfff"`). Before this fix, such escapes passed both the ASCII byte check and the
  canonical round-trip.
- **Rationals.** `RAT_RE.fullmatch` with `re.ASCII` (`-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?`) is followed by
  a lowest-terms canonicality check. This rejects `-0`, `-0\n`, `1\n`, `\n1`, `' 1'`, `+1`, `01`, `2/4`,
  `3/1`, `1/0`, `1/`, `1//2`, `1.0`, `1e3`, `1_000`, Unicode digits, and non-string rationals. There are
  **0** uses of `re.match` / `re.search`.
- **IDs (new).** `ID_RE.fullmatch` (`[ABC][0-9]{2}_[A-Za-z0-9_]{1,60}`). The id must be in the built-in
  registry and match the file name.
- **Integers.** `type(v) is int` everywhere, so **booleans are rejected where ints are expected**: Gram
  indices, `gram.size`, `realization.dim`, and the integer claims.
- **Problem binding.** Letters, relations, objective and constraints are rebuilt from the built-in
  registry keyed by id, and must coincide term by term.
- **Exact LDLᵀ PSD.** Bareiss on the integer-scaled Gram matrix. It checks symmetry, every pivot ≥ 0,
  and that **every zero pivot has an identically-zero remaining Schur row/column**. The same kernel
  checks ρ ⪰ 0 via the real embedding [[R, −I], [I, R]].
- **Statement binding (new).** A `STATEMENTS` table pins the exact proven (U, L) for each of the 24 ids.
  A fully valid certificate that proves a *weaker* bound is rejected, and so is a certificate swapped
  in from another id.
- **Inventory / manifest binding (new).** `MANIFEST.json` must be strict canonical JSON listing exactly
  the 24 registry ids in sorted order. Each entry pins the file name, the SHA-256 of the certificate
  bytes, the family, the NPA level and the (U, L) statement. Missing, unexpected or swapped files fail
  the run. `make_manifest.py` writes it, and lists only certificates that fully verify.
- **Static self-audit** (AST walk of its own source, run before anything else): no float/complex
  literals, no `float()` / `eval` / `exec` / `compile` / `__import__` / `pow`, no `/` or `**` operators,
  no `__float__` / `__truediv__`, no relative or non-allowlisted imports, **0 `assert`s**. There are no
  bare `open()` calls; all I/O uses `Path.read_bytes()`.

An independent AST count confirms 0 `assert`, 0 float literals, and 0 uses of the name `float` in both
`verify_nc_sos_bell.py` and `independent_recheck.py`.

## 3. Independent recheck — `independent_recheck.py`

`independent_recheck_report.json`: `ALL_PASS: true`, `n_rechecked: 24` of `n_inventory: 24`,
`failures: []`, `manifest: OK`, `inventory_missing: []`, `inventory_unexpected: []`,
`self_audit_violations: []`, `selftest_ldl_ok: true`.

- **Zero shared code.** It imports only stdlib (`ast, fractions, hashlib, itertools, json, os, sys`) and
  nothing from the verifier, generator, or `nc_*` modules.
- **Different algorithms throughout:**
  - normal forms by breadth-first search over the whole commutation class;
  - independently re-typed polynomials;
  - Gram PSD by Fraction LDLᵀ in **reverse** index order, with the same zero-pivot Schur-row rule;
  - ρ PSD by complex Hermitian LDL\* on Gaussian rationals;
  - classical bounds by its own enumeration;
  - a hand-written rational scanner instead of a regex;
  - its own strict JSON loader (duplicate keys, float, NaN/Infinity, non-printable/surrogate strings);
  - `type(x) is int` checks;
  - an independently typed 24-id inventory;
  - an independent check of the `MANIFEST.json` SHA-256 and (U, L).
- **Complete coverage.** No skip cutoffs: every certificate is checked in full, B03 (basis 88) and B07
  (basis 85) included. A full run takes about 9.5 s.
- **Clean I/O.** All file reads now use `with open(...)`; two leaked file handles were fixed this
  session.
- **Hardening this session:** strict parser, bool-as-int rejection, inventory and manifest binding, and
  catch-all fail-closed handling.
- **Ad-hoc spot checks** on a scratch copy outside the package. With the manifest hash also rewritten
  by the attacker, the recheck rejected: a Gram entry +10⁻³⁰ ("identity residual nonzero"), U −10⁻¹²,
  a zero-pivot Schur tamper ("Gram not PSD (reverse LDL)"), a lone surrogate, a duplicate key, `-0\n`,
  and `dim: true`. These are not part of the sealed mutation counts.

## 4. Mutation suite — `mutate_nc_sos_bell.py`

`mutation_report.json`:

- **`kill_rate: 1140/1140`** over **202 classes**;
- `survivors: []`, `crashes: []`, `killed_wrong_reason: []`;
- `baseline_all_pass: true`, `ALL_KILLED: true`;
- the suite's own self-audit is clean;
- kernel known-answer controls: **12/12** pass.

Each mutant must be rejected **for the reason its class targets**. A rejection for any other reason
counts as a failure, not a kill.

Exact mutant counts by class prefix: gram 252, json 169, claim 128, rational 106, U 56, basis 49,
parser-kernel 47, operator(s) 47, objective 39, reference 27, id 24, manifest 24, rho 22, problem 16,
statement 16, witness 13, audit 12, ideal 10, multiplier 10, nc 10, psd-kernel 8, dimension 8,
family 8, notes 8, novelty 8, npa-level 8, schema 8, constraint 4, realization 2, projectors 1
(total 1140).

Coverage by group:

- **Semantic SOS / NPA tampering:**
  - U lowered/raised;
  - U and Q₀₀ lowered consistently (identity-preserving, PSD must catch it);
  - multipliers, ideal multipliers, objective coefficients, dropped terms, constraint polynomials and values;
  - Gram entry ±10⁻³⁰, off-diagonal sign flips, size/order/duplicate/zero/out-of-range entries;
  - basis duplicates, unknown letters, non-normal forms, zero words, swaps.
- **PSD tampering:**
  - identity-preserving diagonal and off-diagonal PSD breaks;
  - **`gram_zero_pivot_nonzero_schur_row`** (8): Q₀₀ is moved onto Q₁₁ so the identity still holds
    exactly, pivot 0 is exactly 0 and row 0 stays nonzero. All 8 are killed by
    `zero pivot with nonzero row at index 0`;
  - **8 adversarial non-PSD matrices fed straight to the LDLᵀ kernel**, 4 of them zero-pivot cases with
    a nonzero remaining Schur row.
- **Noncommutative structure:**
  - `nc_basis_commutator_swap` on all 5 level-2/3 certificates (xy ↔ yx basis positions), killed by
    identity failure;
  - `nc_objective_commutator_term` (xy − yx added);
  - operator relation, Hermiticity, commutation and orthogonality breaks;
  - 7 NC-kernel known-answer controls (same-party letters do not commute; cross-party letters commute;
    X² = 1; P² = P; exclusive projectors annihilate; cancellation only through commuting letters).
- **Exact witness violations:** ρ non-Hermitian / trace ≠ 1 / not PSD / scaled ×2, realization
  constraint violated, operator sign flip, dimension mismatch, claims mismatches (all 14 claim keys).
- **Statement binding:** `statement_valid_but_weaker_bound` (16 certificates). U and Q₀₀ are both raised
  by 10⁻¹⁶ and all claims recomputed. Each mutant was **first shown to be a fully valid certificate** when
  its own weaker statement is pinned; only the pinned `STATEMENTS` table rejects it.
- **Strict-parser attacks:**
  - pretty-printing, trailing space, top-level and nested duplicate keys;
  - float literal, exponent float, `NaN`, `Infinity`, `-Infinity`;
  - bool-as-int (size, dim, Gram index, claim);
  - non-ASCII, lone high/low surrogates, control characters, truncation;
  - unknown/missing keys;
  - rationals: non-lowest, `+`, leading 0, `/1`, whitespace, json-int, zero denominator, decimal, `-0`,
    **`-0\n`**, trailing/leading newline, empty denominator, double slash;
  - **id swap / relabel / trailing newline / malformed prefix**;
  - 47 direct parser-kernel attacks on `rat()`, `ID_RE.fullmatch` and `an_int()`. These exercise the
    `fullmatch` layer by itself: inside a certificate, the string walk catches the newline first.
- **Manifest / inventory tampering (24):** missing, unexpected or swapped certificate; manifest absent;
  sha256 flipped, uppercase or boolean; U/L changed; entries reordered, dropped or duplicated; schema;
  family / level / file-name swap; id with newline; `-0\n` bound; duplicate key; float literal; lone
  surrogate; non-canonical form. Also certificate bytes edited in a math-neutral field (`notes`) and
  certificate bytes replaced. Both of the last two are killed only by the manifest SHA-256.
- **Verifier self-audit (12):** injected float literal, `/`, `**`, `assert`, `import math`, numpy,
  `float()`, `eval`, `1j`, `/=`, `__float__`, relative import.

## 5. 3x R4 parity — `R4.json` (`R4_pass: true`)

Environment: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `LC_ALL=C`, `/usr/bin/python3`
3.14.8.

| Script | `-I -B` | `-I -O -B` | `-I -B -W error` | stdout SHA-256 (identical in all 3 modes) |
|---|---|---|---|---|
| `verify_nc_sos_bell.py` | exit 0, 0 B stderr | exit 0, 0 B stderr | exit 0, 0 B stderr | `b7e5be1a4f2fe4a91a5204d2545cf75eeb51cbc6685e6546c113881d86dd4157` |
| `independent_recheck.py` | exit 0, 0 B stderr | exit 0, 0 B stderr | exit 0, 0 B stderr | `65c690451eb0ed0a86f468de4be3db7e7deb78e16197281564b1a33254ea0454` |
| `mutate_nc_sos_bell.py` | exit 0, 0 B stderr | exit 0, 0 B stderr | exit 0, 0 B stderr | `628a6fe598743e55639ffcdbeaf1d7f9b419cdf7c93f57bd4f659648a87cb2be` |

`-W error` turns every `ResourceWarning` into a failure. Getting 0 stderr bytes there confirms that no
file handle is leaked. `run_r4.sh` was run twice, and both runs gave identical stdout digests. Wall
times: verify about 4.7 s, recheck about 9.5 s, mutate about 51 s.

**Runtime floats: 0** in the trusted path. The verifier, the independent recheck and the mutation suite
all pass their AST self-audits: no float literals, no `float()`, no `/`, no `**`. All arithmetic is
`int` / `fractions.Fraction`.

The *generator* (`generate_nc_sos_bell.py`, `nc_sdp_core.py`, `nc_realize.py`) uses floating-point SDP
solvers (cvxpy/SCS/numpy) by design. It is untrusted: nothing it computes is believed until the exact
verifier accepts it.

## 6. Session log: what changed vs. the timed-out run

1. **Inventory.** The disk holds **24** certificates (A01–A12, B01–B09, C01–C03), not the 23 the
   resume brief mentions. B03 and all three C-family certificates were already complete and
   verified, not pending. The verifier registry also listed a 25th entry, `B10_I4422_L2AAB`, which was
   never generated, so the verifier exited 1 (`missing: [B10…]`). Per the brief, no certificate was
   regenerated. B10 was **removed from the registry** (an optional stretch target), and its absence is
   recorded in §1. **No certificate file was modified;** all 24 SHA-256s are pinned in `MANIFEST.json`.
2. **Verifier hardening:** printable-ASCII string walk (lone surrogates and control characters),
   `ID_RE.fullmatch`, the `STATEMENTS` table, `MANIFEST.json` binding (new `make_manifest.py`), and
   docstring item 8.
3. **Independent recheck hardening:** strict JSON, hand-written rational scanner, bool rejection,
   independent inventory, manifest cross-check, `with open`, fail-closed catch-all.
4. **Mutation suite completed:** grew from 887 mutants / 102 classes to 1140 / 202. New classes: the
   zero-pivot Schur tamper, the PSD kernel, NC commutator swaps, valid-but-weaker statements, parser
   kernel, manifest tampering, witness violations, and further strict-parser attacks. Known-answer
   controls are reported separately and not counted as kills.
5. **`run_r4.sh`** now runs all three scripts × 3 modes and writes `R4.json`. Sealing moved to
   `seal_sha256sums.sh`.

## 7. Prior-art verification (`PRIOR_ART_NC_SOS_BELL.md`)

The ledger was re-read against the certificates. Its tags agree exactly with the `novelty` field of every
certificate (the verifier also checks each tag against the allowed set):

- 20 × `N0`: A01–A12, B01–B03, B08–B09, C01–C03;
- 4 × `N1_provisional`: B04–B07, CGLMP-3/4;
- 0 × `N2`.

**No overclaimed priority:**

- **Method:** no novelty claimed. Rounding NPA numerics to rational NC-SOS certificates is established.
  Naceur–Wang–Magron–Acín (arXiv:2512.17713, Quantum 2026) is the general pipeline. Peyrl–Parrilo 2008 is
  the commutative analogue. Cafuta–Klep–Povh 2015 covers the free algebra.
- **I3322 / I4422:** `N0`. Exact certificates were already published, and the I3322 ones (Mghirbi:
  0.2508753855; Douglas: 0.250875388108…) are **tighter than ours** (B03 = 0.250885591).
- **All A-family and C-family bounds are classical analytic results:** Tsirelson; Acín–Massar–Pironio
  plus Bamps–Pironio's closed-form 1+AB SOS for tilted CHSH; Mermin; Mitchell–Popescu–Roberts;
  Almeida et al. GYNI rational SOS; Cabello; KCBS / Lovász θ; Gisin; Rabelo–Zhi–Scarani; Wehner;
  Pironio et al. 2010 and Masanes–Pironio–Acín 2011 for DI guessing. The *rationality* of the sharp
  values at our chosen parameters (α = 2/7, 14/17; Pythagorean s) is an elementary observation, not a
  new result.
- **CGLMP-3/4 `N1_provisional`** means only this: the published NPA bounds (NPA 2008 Table 1) are
  floating-point, and the literature check found no exact rational CGLMP certificate (the ledger's
  full-text search of Naceur et al. found no CGLMP / multi-outcome example). That absence is **not proven**, so the tag stays provisional.
  For d = 3 the optimal value 1 + √(11/3) is known analytically for qutrits (Acín–Durt–Gisin–Latorre
  2002). What B04/B05 add is a dimension-free exact NPA upper bound within 10⁻⁷ (exactly checked; the
  actual U − (1 + √(11/3)) is about 5.0 × 10⁻¹⁰ for B04 and 1.0 × 10⁻¹⁰ for B05).
- **Exact vs. floating-point is kept separate.** In the ledger, every published value is labelled by
  arithmetic type: analytic, float-SDP, exact-rational or interval. In this report, "certified" always
  means exact rational and zero-float verified. Float NPA values (Tavakoli et al. Table II; NPA 2008;
  Pál–Vértesi CSDP) are quoted only as comparison points.
- **Caveat:** the literature check in the ledger was done in the earlier run (2026-12-30). It was **not
  re-fetched** in this sealing session. Items the ledger marks **UNCONFIRMED** stay unconfirmed:
  per-inequality numbers in Naceur et al. figures, the Mghirbi PDF, the Cafuta–Klep–Povh full text, and
  the MPA 2011 appendix extraction.

The ledger also records convention corrections to the original brief: I3322 sign pattern, NPA level
labels, the GYNI level, the absence of a qutrit I3322 violation, the qubit obstruction for the
tilted-CHSH rational realization, and the Hardy ideal form. These are reflected in the verifier's
built-in problem definitions.

## 8. Reproduce

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
python3 -I -B verify_nc_sos_bell.py      # exit 0, ALL_PASS true, 24/24
python3 -I -B independent_recheck.py     # exit 0, ALL_PASS true, 24/24
python3 -I -B mutate_nc_sos_bell.py      # exit 0, 1140/1140 killed
./run_r4.sh                              # 3 scripts x 3 modes -> R4.json (R4_pass true)
./seal_sha256sums.sh                     # LC_ALL=C SHA256SUMS + sha256sum -c
sha256sum -c SHA256SUMS
```

`SHA256SUMS` covers every release file except `SHA256SUMS` itself, `BRIEF_*` and `*.log`: scripts, the
24 certificates, `MANIFEST.json`, all reports, `R4.json`, `PRIOR_ART_NC_SOS_BELL.md`, this report and
`generation_log.txt`. Nothing was pushed to any external service.
