# DOOR 78 — Coding Theory Covering Wave 2: Rescue, Verification & Audit Report

**Workspace:** `door78_coding_theory_covering_wave2/` (rescued from a quota-interrupted frontier session; session log `astra_ultra_door78.log` ends with a usage-limit error mid-turn).
**Rescue/verification date:** 2026-12-29 (UTC). **Verifier:** Mistral Vibe (flash rescue session).

## 1. Verification summary

| Check | Result |
|---|---|
| `check_johnson.py` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) | **PASS 3/3**, byte-identical stdout (sha256 `662d9596…h1854`), rc=0 each |
| `check_linear.py` R4 parity (same 3 modes) | **PASS 3/3**, byte-identical stdout (sha256 `b1b890cd…c9ef7`), rc=0 each |
| Johnson certificate mutations | **10/10 rejected** (PSD pivot, split cap, dual sign, margin, size, prior) |
| `CodingTheoryCert.lean` under Lean 4.37.1 via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900` | **PASS** (rc=0, `lean -j1 -M 1500 -DwarningAsError=true`; needed 3 attempts due to lean-pool contention from concurrent sessions, not due to the file) |
| `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` in Lean file | **0 / 0 / 0 / 0 / 0** (grep-verified); `import Init` only |
| Brouwer table snapshot pin | `sources/Andw.html` sha256 `cef981d8ded2d2444e625c9f0a1cbc010db4782a8d43f75e1d7debe6ba07cd55` **matches** the checker's pinned hash; fetched 2026-12-29T22:06:02Z (status 200) — i.e. the comparison table is **current**, not stale |
| Bare `assert` / floats in certification paths | none (`require()` raising `ValueError`; all-integer arithmetic) |

## 2. What the workspace contains

- **`CodingTheoryCert.lean`** (14 KB, 374 lines, three namespaces): generic certification *framework* — `CodingBZ` (Brouwer–Zimmermann residual bound over systematic windows), `CodingPauli` (Hermitian/stabilizer commutation abstractly + a concrete quaternary θ²=θ+1 instance over `Bool` vectors), `CodingDual` (coefficientwise LP/SDP weak duality with denominator-cleared LDLᵀ Gram pairings + a `round_down` lemma). It compiles clean but **instantiates no concrete bound** — it is framework, not a certificate of any table entry.
- **`johnson/`**: 18 exact-integer SDP dual certificates `A<n>_<d>_<w>.json` for constant-weight codes, plus the discovery stack (`model.py`, `solve.py` (clarabel LP), `certify.py` rationalization) and logs. `check_johnson.py` is the independent exact checker: it re-derives every orbit coefficient from scratch (Eberlein-type kernels, oriented triple feasibility region, PSD blocks via fraction-free LDL elimination, split caps via a **second, separately written** recursive product-bound implementation) and requires the dual residual to be strictly negative on the diagonal orbit and nonpositive everywhere else.
- **`linear/`**: `quantum.jsonl` with 10 generator matrices over GF(16); `check_linear.py` verifies each is a Hermitian self-orthogonal rank-5 code (⇒ `[[n, n−10, ≥5]]₄` stabilizer code), that any 4 columns are independent (⇒ d ≥ 5), and exhibits a weight-5 logical operator (⇒ d = 5 exactly).
- **`covering/`**: only `list.py` (an analyzer of Östergård's mixed K(t,b,R) table `sources/mixed.txt`). **No mixed-covering certificate exists.**
- **`sources/`**: pinned fetches with sha256 metadata — Brouwer `Andw.html`, codetables.de (Grassl) QECC/BKLC pages, Kéri covering index, Östergård `mixed.txt`, and papers (octacode `K₄(8,2) ≤ 256`, van Wee, Gijswijt–Polak, quasi-twisted quantum codes, Kéri 2/3/4-5 tables).
- Junk not fit for shipping: `BZ.part` (duplicate fragment of the Lean BZ namespace), `johnson/pkgs/` + `johnson/cache/` (365 MB vendored wheels), logs, `tmp/` binaries.

## 3. Law 4 bound audit (N0 vs N1)

### 3.1 Johnson constant-weight upper bounds — 18/18 verify, all strict vs current Brouwer table

`check_johnson.py` enforces `lower < M ≤ old` against the sha256-pinned, same-day Brouwer snapshot and reports the certified claim `A(n,d,w) ≤ M−1`. Hand-audit of the table parser confirmed correct cell extraction (e.g. `A(31,10,7)` raw cell `62–109`, `A(34,10,8)` raw `187–620`). Every certificate also satisfies `M−1 ≥` table lower bound, so no claim contradicts a known construction.

| A(n,d,w) | Brouwer (current) | Certified | Δ |
|---|---|---|---|
| A(22,6,9) | 1829–3736 | ≤ 3734 | −2 |
| A(23,6,9) | 2331–5819 | ≤ 5802 | −17 |
| A(24,8,10) | —–1551 | ≤ 1546 | −5 |
| A(25,12,10) | 28–36 | ≤ 35 | −1 |
| A(25,8,10) | —–2333 | ≤ 2332 | −1 |
| A(26,8,10) | —–3496 | ≤ 3495 | −1 |
| A(27,10,12) | —–1190 | ≤ 1188 | −2 |
| A(28,10,11) | 308–1351 | ≤ 1344 | −7 |
| A(28,10,12) | —–1977 | ≤ 1976 | −1 |
| A(29,14,12) | 31–47 | ≤ 45 | −2 |
| A(31,10,7) | 62–109 | ≤ 102 | −7 |
| A(31,14,13) | —–129 | ≤ 128 | −1 |
| A(31,14,14) | —–167 | ≤ 166 | −1 |
| A(32,10,7) | —–124 | ≤ 122 | −2 |
| A(32,14,12) | —–118 | ≤ 117 | −1 |
| A(33,10,7) | —–146 | ≤ 136 | −10 |
| A(33,10,8) | 166–511 | ≤ 503 | −8 |
| A(34,10,8) | 187–620 | ≤ 580 | −40 |

**N1 status: all 18 are strict improvements over the current Brouwer table — provisional with respect to publication priority** (an unindexed recent result cannot be excluded). Honest caveat: the LP model (`model.py`) and the checker (`check_johnson.py`) are single-author derivations; the float-LP solve and the exact rational dual check are two independent *computational* paths, and the split-cap bound is implemented twice independently with agreement, but the underlying harmonic analysis (Eberlein kernels, Schrijver-style triple PSD blocks) has not had an independent mathematical review. **Recommended before upstream submission to Brouwer: independent re-derivation review.** No certified bound falls below any table lower bound (checker-enforced), which rules out the catastrophic failure mode.

### 3.2 Quantum `[[n, n−10, 5]]₄` constructions — 10/10 verify; 8 N1, 2 N0

Against codetables.de QECC pages fetched the same day (`QECC.php?q=16&n=…&k=…`, additive `[[n,k]]₄` bounds):

| Code | codetables.de LB–UB | Verified d | Tag |
|---|---|---|---|
| [[20,10]]₄ | 4–6 | 5 | **N1** (LB 4→5) |
| [[21,11]]₄ | 5–5 | 5 | N0 (already optimal) |
| [[22,12]]₄ | 5–5 | 5 | N0 (already optimal) |
| [[23,13]]₄ | 4–5 | 5 | **N1**, reaches UB (optimal) |
| [[24,14]]₄ | 4–5 | 5 | **N1**, optimal |
| [[25,15]]₄ | 4–5 | 5 | **N1**, optimal |
| [[26,16]]₄ | 4–5 | 5 | **N1**, optimal |
| [[27,17]]₄ | 4–5 | 5 | **N1**, optimal |
| [[28,18]]₄ | 4–5 | 5 | **N1**, optimal |
| [[29,19]]₄ | 4–5 | 5 | **N1**, optimal |

These are existence certificates (explicit generator matrices over GF(16) with exact rank/Hermitian-Gram/column-independence checks) — the most easily independently reproducible results in the workspace. N1 tags are provisional w.r.t. publication priority (codetables.de can lag the literature).

### 3.3 Mixed covering K(7,7,2) — claim exists only as log prose; NOT verified

The interrupted session's log states a derived lower bound `K(7,7,2) ≥ 1279` vs the `1245–2302` range in Östergård/Kéri's `mixed.txt` (row t=7, b=7, R=2), with the note *"I'll check the proof against van Lint and van Wee's stronger formula and formalize the counting argument in Lean"* — then quota hit. **No certificate file, no checker, no Lean formalization exists** (`covering/` contains only `list.py`). This claim is excluded from all shipped material and recorded as an open gap (Section 5).

## 4. Honest weaknesses

1. **Lean file is framework-only.** `CodingTheoryCert.lean` proves general lemmas (BZ residual bound, Pauli commutation, LP/SDP weak duality) but certifies no concrete table entry. The 18 Johnson bounds and 10 quantum codes are certified by the Python exact checkers, not by Lean.
2. **Single-author mathematics on the Johnson SDP.** See 3.1 caveat.
3. **Grassl/Keri/Östergård cross-check coverage is partial.** The Johnson audit is against Brouwer (the canonical A(n,d,w) reference, current-day snapshot). Grassl's codetables.de BKLC tables cover *linear* codes, not constant-weight; Kéri/Östergård cover *covering* codes — neither is a direct comparator for A(n,d,w). The quantum audit is against codetables.de QECC (current-day). No exhaustive literature search beyond these tables was performed.
4. **Discovery artifacts are not reproducible from scratch in-repo**: `johnson/solve.py` depends on vendored `pkgs/` (clarabel/numpy/scipy) and multi-hour LP solves; only the *certificates + checkers* are cheap to re-verify (seconds).

## 5. Gap spec for the next ping-pong round (Opus 5.6 / post-reset Astra)

1. **K(7,7,2) ≥ 1279 mixed-covering lower bound**: finish the multiple-coverage counting proof, check it against van Lint–van Wee, emit an exact-integer certificate + independent checker (Door 69 `verify_cover.py` pattern), and only then claim N1 vs the 1245 table value.
2. **Instantiate `CodingTheoryCert.lean`**: prove at least one concrete bound end-to-end in Lean (e.g. one quantum `[[n,n−10,5]]₄` distance verification, or one small Johnson dual residual), closing the framework-to-certificate gap.
3. **Independent mathematical review** of the Johnson-scheme harmonic analysis (kernels + PSD block derivation) before any upstream submission of the 18 A(n,d,w) improvements.
4. **Literature sweep** for the 8 quantum N1 candidates ([[20,10,5]]₄ and the seven optimal [[23..29, k, 5]]₄) beyond codetables.de.
