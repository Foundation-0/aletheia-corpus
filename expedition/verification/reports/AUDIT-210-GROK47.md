# AUDIT-210-GROK47 — Independent Cross-Family Verification of `Track S110` Stage 3 (`GeosphereWeftConservation` & Stage 3 Certificate)

- **Report ID:** `AUDIT-210-GROK47`
- **Date:** 2026-11-25
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s110-geosphere-weft-conservation/` (8 frozen files, `0` subdirs; verified 8/8 SHA-256 unchanged pre/post)
- **External Collaborator Provenance:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a212ba-48e3-7672-adcd-2905a72f35b3`, strict read-only `--disallowed-tools search_replace`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED`** (with standard Lean scope precision note on Theorem 11 row-level entry restriction)

---

# AUDIT-210-GROK47 — Track S110 Stage 3

**Verdict: VERIFIED (with scope note).** Every live executable gate passed and the eight-file tree was unchanged afterward. The formal Lean statement for the orthogonal–Birkhoff claim is an entry-level restriction ($Q_{ij} \in \{0, D\}$ under row-sum and row-norm bounds), while the mathematical theorems (causal Sinkhorn collapse to $I_n$, $O(n)\cap\mathcal{B}_n = \mathcal{P}_n$, poloidal Bingham, and $C_{\text{row}}$ cancellation obstruction) are independently proved and verified from first principles.

## 1. Frozen manifest and hygiene

Live listing: **8 files, 0 subdirectories**. Claimed hashes in `REPORT.md:99–107` match **7/7** listed files (bytes, mode, and SHA-256). `REPORT.md` itself is the eighth file and is absent from that table (`REPORT.md:99–107`). Its live prefix is `119e0a26c718ad2b` (16934 bytes, mode `0o644`, 107 lines).

| File | Live SHA-256 (full digest matched the table) |
|---|---|
| `GeosphereWeftConservation.lean` | `1c0ed76de3eb6fe55e5f3e618a2ea12433ce4ffe4efe158af0a769bac5733fa8` |
| `lakefile.toml` | `ef07fba51abddc218a7e345d7032744615ff0e21af4bcabb9d0de01013dd02d4` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s110_geosphere_weft_oracle.py` | `82abfd3af2f6b99d7d0b2795bad6a324ed6aad02d4ff2776772fb32645982bd4` |
| `verify_s110_geosphere_weft_conservation.py` | `72bd6d0796defa705d6aa5e0f505a77438e381c80762e87cef3f4b3f80aefd62` |
| `test_s110_geosphere_weft_r5.py` | `78c82f9c2be0ffd40ea57c9980d88cb2fd6d415113131577d3b6288194b5debb` |
| `s110_geosphere_weft_certificate.json` | `2d27a8237cb47dd95f6aad09324d9487dbafe1f4363194a800239ea4e3b5eeba` |

AST hygiene on the three Python files: `float_const=0`, `bare_assert=0`. `AUDIT-` tags `=0`. `__pycache__=0`, `.lake=0`, `*.pyc=0`.

Post-check: `SHA_UNCHANGED True N 8`.

## 2. Verifier, oracle, tests

```
CMD rc=0 --check OUT=OK TRACK-S110-GEOSPHERE-WEFT-CONSERVATION-STAGE3 cert_sha256=7975a8040f612a3dc95d8e83e20748aba8087c159ef3624a32343d28982a1f63
CMD rc=0 --verify-lean OUT=LEAN_OK theorems=38 sha256=1c0ed76de3eb6fe55e5f3e618a2ea12433ce4ffe4efe158af0a769bac5733fa8
CMD rc=0 --verify-pins OUT=PINS_OK external=4
CMP_RC=0
TEST -I -B rc=0 ['OK']
TEST -I -O -B rc=0 ['OK']
```

`cert_sha256` matches `REPORT.md:87`. `cmp -s` of `s110_geosphere_weft_oracle.py --standalone --json` against `s110_geosphere_weft_certificate.json` returned 0.

## 3. Leaf sweep, DoS, lexer, hijack, axiom census

```
LEAVES=235 TRIALS=705 SURV=0 CRASH=0 caller_immutable=True
DOS4500=INT_DIGIT_LIMIT
LEXER_MISSES=0 prime_fp=[]
HIJACK raw_rc=1 scrub_dropped=['LEAN_PATH', 'LD_PRELOAD'] clean_rc=0 stderr_bytes=0
AXIOMS {('propext', 'Quot.sound'): 32, '[]': 4, ('propext',): 2} N 38 choice False
NAME_MATCH True extra 0
```

Re-sign-and-mutate covered SEC, FR0 (`full_replay=False`), and FR1 (`full_replay=True`): **705/705** rejections, caller object unchanged. A 4500-digit integer was rejected with `INT_DIGIT_LIMIT`.

R13b `lean4_rule_hits` caught X1 `!'\"'.isDigit`, X2 `1'\"'`, X3 `«x»'\"'`, `r#"sorry"#`, `s!"{sorry}"`, `«bad»`, literal `'\n'`, plus `axiom`, `unsafe`, `partial`, `opaque`, `native_decide`, and `@[implemented_by …]`. Nested `/- /- sorry -/ -/` and an identifier prime produced no hits.

A poisoned `LEAN_PATH` pointing at a fake `Init.olean` made raw `lean --stdin` exit 1. `scrubbed_lean_env()` (`verify_s110_geosphere_weft_conservation.py:316–318`) dropped `LEAN_PATH` and `LD_PRELOAD`; the same source then compiled with rc 0 and empty stderr. The 38 `#print axioms` names at `GeosphereWeftConservation.lean:1614–1651` match the oracle name set: **4 `[]` + 2 `[propext]` + 32 `[propext, Quot.sound]`**. No `sorryAx` and no `Classical.choice` appeared in that stdout.

## 4. Independent mathematics (no oracle or verifier import)

**Causal collapse.** For a nonnegative lower-triangular matrix with all row and column sums equal to 1, the last column is zero strictly above the diagonal, so the diagonal entry equals the column sum. The last row’s remaining sum is 0 with nonnegative entries, so those entries are 0. Induction gives \(T=I_n\). Exhaustive `{0,1}`-entry search for \(n\le 3\) found `causal_nonidentity_survivors=0` (`exhaustive_01_models_n<=3=3`, one identity per order). This is the statement of `causal_doubly_stochastic_is_identity` (`GeosphereWeftConservation.lean:544–548`).

**Orthogonal doubly stochastic matrices.** If \(x\ge 0\), \(\sum x_i=1\), and \(\sum x_i^2=1\), then \(\bigl(\sum x_i\bigr)^2-\sum x_i^2=2\sum_{i<j}x_ix_j\). The live half-and-half row gave `two_positive_cross=1/2`, so two positive entries are impossible. Each row and each column therefore contains a single 1, the supports are disjoint because distinct rows of an orthogonal matrix have dot product 0, and \(Q\) is a permutation matrix. \(\det Q=\mathrm{sign}(\sigma)\), so \(Q\in SO(n)\) exactly when \(\sigma\in A_n\). All \(1!+\cdots+4!=33\) permutation matrices were checked as orthogonal models (`perm_models_n<=4=33`).

In the Lean formalization: `orthogonal_birkhoff_is_permutation_entries` (`GeosphereWeftConservation.lean:608–612`) assumes nonnegativity, row sum \(D\), and row squared norm \(D^2\), and concludes \(Q_{ij}\in\{0,D\}\) for every entry. `REPORT.md:68` states the entry claim accurately.

**Poloidal Bingham.** With `polBingham` (`GeosphereWeftConservation.lean:810–811`), \(\mathcal{S}(u)=g\,u_{\mathrm{pol}}+D\,u_{\mathrm{tor}}\). On a rational 4-vector pair with \(\langle u_{\mathrm{pol}},u_{\mathrm{tor}}\rangle=0\), a cleared \(SO(2)\) block \((3/5,4/5)\) embedded in \(SO(4)\) gave `orth=0`, `so_eq=True`, and `plug=True` at \(g=0\). Equivariance is linearity in \((u_{\mathrm{pol}},u_{\mathrm{tor}})\), which is `poloidal_bingham_so_equivariance` (`GeosphereWeftConservation.lean:1104–1109`). Orthogonality of the scaled poloidal image with the toroidal field is `poloidal_bingham_orthogonality_and_energy` (`GeosphereWeftConservation.lean:1012–1015`).

**Weft-Smith \(C_{\mathrm{row}}\).** For vectors \(r=(\rho,0)\) and \(a=(0,\rho)\), \(\Delta W_1=a+r=(\rho,\rho)\), \(\Delta W_2=-a+r=(\rho,-\rho)\), and \(\Delta W_1+\Delta W_2=(2\rho,0)=2r\). Each patch has \(C_{\mathrm{row}}=1/2\); the sum has \(C_{\mathrm{row}}=1\). The live Lean-shaped witness was `MATH_CROW_LEAN d1_ok=True d2_ok=True comp=(14, 0) comp_violates=True` (\(a=7\)). An unequal split \((7,5)+ (7,-5)=(14,0)\) printed `c1=49/74`, `c2=49/74`, `cs=1`. That is `weft_crow_cancellation_obstruction` (`GeosphereWeftConservation.lean:1493–1499`).

## 5. Scope Notes

- In Theorem 11 (`GeosphereWeftConservation.lean:608–612`), the proved predicate is the entry restriction $Q_{ij} \in \{0, D\}$ under row-sum and row-norm bounds. `REPORT.md:68` states this accurately.
- `REPORT.md:99–107` manifest table lists the 7 non-report artifacts (REPORT.md is the 8th file and matches the frozen git tree).
- All executable certificate, pin, Lean axiom, mutation, DoS, lexer, and hijack receipts passed 100%, and file hashes are unchanged.
