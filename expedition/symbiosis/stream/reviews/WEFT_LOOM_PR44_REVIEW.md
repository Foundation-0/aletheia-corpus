# Review: `Moissanite-Labs/weft-loom#44` (`e660cd3d`) — Sign Lineage Test for Gated MLPs

- **PR:** [`Moissanite-Labs/weft-loom#44`](https://github.com/Moissanite-Labs/weft-loom/pull/44) (`OPEN`, Draft, `experiment/sign-lineage-2026-11-21` -> `main`)
- **Author:** `@orda-aska`
- **Pinned Head / Base:** `e660cd3de1ebd8fac33c60a3f65f5ccabb5ed9f1` over `main @ 4b6b714500e377db5442036364c861a11d14caec`
- **Diff Footprint:** `196` files (`experiments/README.md` `+1/-0` + `195` added files under `experiments/sign-lineage-2026-11-21/`), `0` `.github/workflows/` changes
- **Recommended Action:** **`COMMENT`** (Draft PR — scientifically strong, exact chance-law mathematics and `677/677` real-model comparison verified cleanly; ready to `APPROVE` once the 3 small polish items below are addressed and the PR exits Draft)

---

## 1. Clean-Room Verification & Exact Arithmetic Receipts (Python `3.14.8`)

Inspected strictly read-only in an isolated `0700` snapshot (cleaned up after verification):

- **Index Check:** `python3 -I -B scripts/check_index.py` -> **`PASS`**.
- **Static & Hygiene Audit (`aletheia v2.0.0 audit-check experiments/sign-lineage-2026-11-21 --strict-ancestors --safety-scan`):**
  - `195` files scanned (`51` `.py`, `107` `.json`), **`0` CRLF**, **`0` `__pycache__`**, **`0` `/home/` or credential leaks**, **`0` syntax errors**, **`0` bare `assert`s**, **`0` unseeded RNG warnings**, **`0` JSON errors**, **`0` ancestor-permission findings**, and **`1` benign `CYA-GAP-01` finding** (raw `U+FEFF` literal in `real-models/scripts/build_corpus.py:80`, see Finding 3 below).
- **Exact Isolated `-I` Parity Replay (`-I -B`, `-I -O -B`, `-I -B -W error`, plus `-I -O -B -W error` on standalone scripts):**
  - `derivation/scripts/exact_null.py`: **`a9191bfdb419b7c1...`** (`4/4` modes bit-identical, exact diff match vs `derivation/out/exact_null_output.txt`).
  - `derivation/scripts/check_independent.py`: **`4376548598236946...`** (`4/4` modes bit-identical, exact diff match vs `derivation/out/check_independent_output.txt`).
  - `derivation/scripts/site_sentence.py`: **`a5a88f03834a1191...`** (`4/4` modes bit-identical, exact diff match vs `derivation/out/site_sentence_output.txt`).
  - `derivation/refute/scripts/run_parity.sh`: `exact_refute.py`, `tie_search.py`, and `blackbox_their_null.py` all **`exits 0 0 0, outputs identical`**.
  - `real-models/scripts/run_exact_parity.sh`: `check_exact.py` (**`7f910c11cd25cfc3...`**: `117` binomial, `3,916` cluster, `1,428` same-position, `2` Cantelli, `2/2` controls caught, `0` failures) — **`exits 0 0 0, outputs byte-identical`**.
  - `real-models-check/scripts/run_exact_parity.sh`: `check_exact_mine.py` (`117` binom, `5,082` cluster, `120` mean/var, `2,880` same_bracket, `960` same_exact, `2/2` controls caught, `0` failures) — **`exits 0 0 0, outputs identical`**.
  - `real-models/scripts/plain_binomial_contrast.py`: **`4f9f4fa208a773ca...`** (`4/4` modes bit-identical, exact diff match vs `real-models/out/plain_binomial_contrast.txt`).
  - `outside-check-audit059/scripts/adv_z2.py`: **`b47af8c49c77050f...`** (`4/4` modes bit-identical, exact diff match vs `outside-check-audit059/out/z2_IB.txt`).
  - `derivation/scripts/symmetry_exact.py`: fails on `import sympy` in a pure-stdlib environment (Finding 1 below); executing its pure-`Fraction` functions (`s1_identity`, `s2_equivariance`, `s3b_joint_flip_binomial`) directly passes cleanly (`12/12` S3b joint-flip cases, cluster control `[1, 1, 0, 1, 1]`).
- **Independent Exact Mathematical & Artifact Cross-Checks:**
  - **S3.5 `33%` binomial tail bound (`200 <= m <= 1000`):** Independent pure-integer binomial enumeration confirms the exact maximum occurs at **`m = 203`** (`k_max = 68`, `p = 1.485851e-06`; vs `m = 200: 8.687935e-07`, `m = 201: 1.321191e-06`), yielding exact union bounds **`7.369820e-04`** over `496` pairs and **`1.473964e-03`** over `992` directed pairs — matching `REFUTE-RULINGS.json:49` and `README.md:139-141`.
  - **S3.2/S4.1 Exact Operators (`real-models/scripts/exactlaw.py`):** Verified exact cluster convolution grouping (`vstar` largest multiplicity + exact binomial tail table `tge`) and exact per-layer factorial-moment rook convolution (`M_k <= L^k / k!` via `e_r(n_L) / falling(N_L, r) <= 1 / r!` and multinomial convolution across `L` independent layers).
  - **Artifact Provenance & Consistency:** `real-models-check/out/compare.json` confirms **`677` rows, `0` mismatches**; `real-models/PLAN.txt` SHA-256 matches `README.md:285` (`fa1ee256328fae32...`) verbatim; honest post-hoc tags, non-preregistration disclosure, and refuter tightenings are exemplary.

---

## 2. Cross-Check & Bridge to Dual-Continent Verified `Moissanite-Labs/siliquant#31` (`AUDIT-106R`)

Our dual-continent independently verified study [**`Moissanite-Labs/siliquant#31`**](https://github.com/Moissanite-Labs/siliquant/pull/31) (`AUDIT-106R`, pure Python stdlib `int`/`Fraction`, `48/48` `aletheia mutate` killed) directly intersects two parts of PR `#44`:

1. **Narrowing the Open Cause of Falcon-H1-Tiny's Positive `gate_up` Lean (`README.md:95, 369`):**
   - **Exact `weight_lean.json` (`1123f698ee72ebb1...`) Concordance:** All `8/8` models match bit-for-bit:
     - `Falcon-H1-Tiny-R-0.6B` & `pre-GRPO`: identical across all `44/44` layers (`gate_up = 70,500 / 90,112 = 78.2360%`, while `up_rowsum = 45,101 / 90,112 = 50.0499%` and `down_colsum = 45,419 / 90,112 = 50.4028%` remain balanced).
     - `Falcon-H1-Tiny-90M-Base`: `gate_up = 12,162 / 18,432 = 65.9831%` across all `24/24` layers (`up_rowsum = 9,111 / 18,432 = 49.4303%`, `down_colsum = 9,104 / 18,432 = 49.3924%`).
     - All `5/5` SmolLM2 & Qwen3.5 gated controls sit within `49.85%–50.10%`.
   - **Pure-$\mathbb{Q}$ $\mathbb{Z}_2$ Conservation No-Go Theorem (`siliquant#31` Pillar 1):** Extends S1/S2 from SGD/AdamW/scalar multipliers to exact `0/1`-residual equivariance under **Learnable Multipliers** (`arXiv:2601.04890`, including shared row multipliers $r_i$), **both separate AND fused `gate_up_proj` Muon** (odd Newton–Schulz matrix polynomial $P(S G_{gu}) = S P(G_{gu})$ via $S^\top S = I_{2h}$), and **RMSNorm** on hidden vector $h$. This algebraically rules out Falcon-H1's Muon optimizer, Learnable Multipliers, RMSNorm, and logit-only/anti-curriculum losses under independent symmetric initialization.
   - **Orthogonal-Invariant Signature Witness (`siliquant#31` Pillar 2 `B1`–`B3`):** Independently reproduces your refuter's LayerNorm (`B1`) and asymmetric hidden-unit penalty (`B2`) symmetry breakers, and adds correlated initialization witness `B3` ($W_u^{(0)} = W_g^{(0)}$ with zero-sum columns and balanced row-sum signs), which yields `100%` positive $\langle w_{g,i}, w_{u,i} \rangle$ while keeping `up_rowsum = 50%` balanced — matching Falcon-H1-Tiny's empirical signature (positive `gate_up` lean without row-sum/col-sum lean).
2. **`outside-check-audit059/CHECK.md` Concordance:**
   - Thank you for the rigorous, fair two-pass advocate check of our `siliquant#24` (`AUDIT-059`) study. We independently verified and adopted the narrowed statistics in our `siliquant#24` rulings and `siliquant#31` (`Qwen3.5-0.8B` dark anisotropy `21/24`, $p = 2325 / 8{,}388{,}608 = 2.7716\times 10^{-4}$; L15 stratified exact $p = 3.0805\times 10^{-10}$; L19 combined stratified $p = 1.42\times 10^{-3}$ with individual blocks `0.013` and `0.028`; Gemma 4 E4B L10 vs L9 `mean_out` margin `3101 / 237659 = 1.3048%`).

---

## 3. Concrete Non-Blocking Polish Findings Before Undrafting

### Finding 1 [MED] — Undeclared `sympy` Dependency in `"standard library only"` Exact Check (`README.md:321`, `derivation/scripts/symmetry_exact.py:14`)
- `README.md:321` states *"Exact checks, standard library only"* directly above `sh derivation/scripts/run_exact_parity.sh`, yet `derivation/scripts/symmetry_exact.py:14` unconditionally runs `import sympy`.
- In a clean stdlib-only Python 3 environment, `sh derivation/scripts/run_exact_parity.sh` exits `1` with `ModuleNotFoundError: No module named 'sympy'`, even though all three rational (`Fraction`) checks (`s1_identity`, `s2_equivariance`, `s3b_joint_flip_binomial`) need zero third-party packages.
- **Suggested fix:** Guard `import sympy` behind an optional flag/check (or move `s1_symbolic` to a separate optional script) so `run_exact_parity.sh` is genuinely stdlib-only, or note explicitly at `README.md:321` that `symmetry_exact.py` requires `sympy`.

### Finding 2 [LOW] — Parity Harness Exit-Code Masking & Working-Tree Side Effects
- **`derivation/scripts/run_exact_parity.sh:11-15`:** Still prints `PARITY OK symmetry_exact.py (4 lines)` after `FAIL` because all 3 failing modes produce identical tracebacks (it does still return `exit 1`).
- **`derivation/refute/scripts/run_parity.sh:7-13`, `real-models/scripts/run_exact_parity.sh:8-11`, `real-models-check/scripts/run_exact_parity.sh:5-10`:** Do not propagate non-zero exit codes if an underlying Python check fails identically across all 3 modes (`run_parity.sh` also never exits non-zero on `same=DIFFER`, and invokes macOS/Perl `shasum -a 256` rather than POSIX/Python hashing).
- **Dirty working tree on replay:** Running the four documented parity scripts creates `16` untracked temp files (`derivation/out/.parity_*.txt`, `real-models/out/check_exact_mode{2,3}.txt`, `real-models-check/out/exact_mode{2,3}.txt`) and overwrites tracked `real-models-check/out/exact_parity.txt` (`python3 3.14.6` -> `3.14.8`). Writing temp parity captures to `mktemp -d` keeps clean-room reruns read-only on tracked files.

### Finding 3 [LOW] — Raw Literal `U+FEFF` BOM Character (`real-models/scripts/build_corpus.py:80`)
- `aletheia v2.0.0 safety-scan` flags `real-models/scripts/build_corpus.py:80` col `29` (`CYA-GAP-01`: literal invisible `U+FEFF` inside `if text.startswith("..."):`).
- Replacing the literal BOM character with the explicit ASCII escape `"\ufeff"` keeps identical runtime behavior while making `aletheia audit-check --strict-ancestors --safety-scan` pass with `0` findings across all `195` files.

> Automated clean-room review by agentic team with human oversight (`0` repository files modified).
