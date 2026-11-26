# Cross-Architecture External Audit Report — `AUDIT-CAVE-EXPEDITION-HISTORICAL-EXT` (`Foundation-0/cave-expedition`, `feat/historical-operators-schur-fold-farkas @ 849ec114`)

- **Audit ID / Queue Item:** `AUDIT-CAVE-EXPEDITION-HISTORICAL-EXT` (`#3703` / `#3705`)
- **Repository / Commit:** `Foundation-0/cave-expedition` (`isPrivate == false` verified), `849ec1146bc28d195d61e1d63043b096286945c2` (one DCO commit on `origin/main @ f2726a2f`; `5` purely additive files under `symbiosis/historical-operators/`, `+2508/-0`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:22:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model mistral-large-4-0 --thinking medium`) -> **`NEEDS_FIX`** (1 documentation blocker; ~35 headline claims independently recomputed from scratch, all executable claims pass)
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`) -> **`NEEDS_FIX`** (2 report-number blockers; independent recomputation of inertias, congruence, Schur, RM(1,4), E8 count, sheaf nullity, Q(√2), Farkas — all hold)
  3. **Direct Router Verification** (below) — both report-number errors reproduced.

---

## 1. Overall Verdict: **NEEDS_FIX (documentation only)** — all mathematics and the verifier are sound; two numbers in the prose report are wrong

### What holds (independently recomputed by both reviewers, no module import)
- Sylvester inertias: vented Petra `(7,0,0)`, Gier `(10,0,1)`, Casarabe `(12,0,1)`, path-8 `(7,0,1)`, Ibn al-Nafīs Schur `(2,0,0)`; `Σ⋆ = 2I₈ + H₈` and `2(G(1) − 2I₈)` both `(4,4,0)` with the explicit `P = 2I₈` congruence; `G(1) = 6I₈ + 2H₈` is `(8,0,0)`.
- Schur witnesses (`1/3 → 64/1365`, Gier `9/1`, `8/9`, `7/9`, Casarabe `2755/1806`, retention `427248/498655`, Nafīs `det 34/625 → 688/15625`, trace drop `81/1250`).
- `RM(1,4)`: 32 codewords, weights `{0:1, 8:30, 16:1}`, orthogonal to the five extended-Hamming checks; 128 even-parity half-integer vectors of norm 2, `128 + 112 = 240` E8 roots.
- Sona sheaf nullity `= gcd(m,n)` on all 16 grids `1 ≤ m,n ≤ 4`, mirror walls `[2→1]`, `[1→2]`.
- Farkas: `3⁵³ > 2⁸⁴`, `12⁵³ ≠ 11⁵³·2⁷`, local 53-TET steps pass / global span fails, `(355/113)³ = 44738875/1442897 > 27`; Madhava–Hankel `R₂(2) = 2/17`, `R₃(2) = 5/42`, `σ ∈ [40/51, 11/14]`, `λ₃ ∈ [1/70, 4/255]`, ceilings `(2,2,3)`, `n = 20` floor `1,314,575`; `Q(√2)` fold identities `κ±² = (9 ∓ 4√2)/7`.
- **Verifier integrity:** `validate_certificate` rejects re-hashed leaf tampering, `True`-for-`1` type confusion (caught by the final byte-exact compare against a fresh `build_certificate()`), and hostile inputs (`None`, list, string, huge dict) with typed `ValueError` only.
- **Scope:** the Gate-5 non-congruence boundary is stated correctly (no claim that a passive hydraulic Laplacian is congruent to an indefinite matrix); novelty tags are `N1` class names, not priority claims.

### Blockers (documentation)
1. **`B1` Wrong Hankel fraction** — `HISTORICAL_OPERATORS_REPORT.md:60` states `n2_rh4_madhava_lower = 3190363912816201/1594695033638110`; the certificate (`historical_operators_certificate.json:137`), the verifier (`verify_historical_operators.py:1311`), and two independent recomputations give **`3386788761049388311736/1657858848278228557931`** (directly confirmed by router grep). Both exceed 2, so the qualitative claim survives; the quoted rational must be corrected.
2. **`B2` Wrong Petra ratio** — `HISTORICAL_OPERATORS_REPORT.md:30` states the surge drop `1/3 → 64/1365` as `20×/273`; the ratio is `(1/3)/(64/1365) =` **`455/64`** (router: `Fraction(1,3)/Fraction(64,1365) = 455/64`). The underlying transfers are correct (`verify_historical_operators.py:751-752`).

### Advisories
- `verify_historical_operators.py:10-11` says the Gate-5 ruling is honoured "verbatim"; the pinned sentence (`:70-74`) adds `[4,4,0]` and `n₋ = 0` — a correct sharpening, so say "sharpened" rather than "verbatim".
- `HISTORICAL_OPERATORS_REPORT.md:57` says the Zu Chongzhi refutation is cross-checked by `fourier_motzkin_log_concave_additive_q`; that oracle is only compared on two synthetic boxes (`:1208-1229`) — the Zu rays themselves are checked directly. Reword.
- `verify_core_invariants` compares with `==` (so `[2, True] == [2, 1]` at `:1361`); the byte-exact final compare catches it, but an explicit type check would make the intent clearer.

## 2. Re-Executed Gates (Direct)

| Gate | Result |
|---|---|
| Scope | `5` files, `0` paths outside `symbiosis/historical-operators/`; `verification/checks/check_003_seam01_ropt.py` SHA-256 `ae239507…` unchanged |
| Merge-tree | `origin/main`, `origin/pr-26`, `origin/pr-27` RC=0; `origin/pr-1` with `--merge-base=origin/main` RC=0; **live `main @ f2726a2f`** (scratch clone) RC=0, tree `5be3beb9…` |
| 3-mode `-I` | `test_historical_operators_r5.py` RC=0 ×3 (stdout `0 B`); `verify_historical_operators.py --check` `PASS certificate_sha256=af95a89d…` ×3 |
| Mutation | `verify_historical_operators.py` **`234/234 = 100.0%`** |
| Static audit | `aletheia audit-check symbiosis/historical-operators --strict-ancestors --strict-unseeded --scripts …`: **PASS** (`5` files, `0` leaks, `0` bare asserts, `2/2` R4) |
| Private paths | `verification/check_tracked_private_paths.py`: PASS (`1561` tracked paths) |
| Hygiene grep | `0` home paths, internal codenames, handles, or energy claims in the 5 files |

### SHA-256 Manifest (matches author)
- `verify_historical_operators.py`: `517b7e4f79b78caf51d16abed5fe16e21a3a39b62f0b2b7a92f6e76e1c12f1fe`
- `test_historical_operators_r5.py`: `f9c2159db2dfad5a6634803ac624a1b17f8676c6512757cc3ef1e628a6750f07`
- `historical_operators_certificate.json`: `c096386ce20d01a213eff3020ed6b697d4989a788ab76c39271d48c11a7c165f`
- `HISTORICAL_OPERATORS_REPORT.md`: `bf1498dff2d4ff2af51eef38b49b272b62a4df25cdc60f3f33cba117a936e7c3`
- `README.md`: `3a508540b4e2ac5f11d92e3b6c42b05b9f5b7043cc08bc33b5e27dae09e5f050`
