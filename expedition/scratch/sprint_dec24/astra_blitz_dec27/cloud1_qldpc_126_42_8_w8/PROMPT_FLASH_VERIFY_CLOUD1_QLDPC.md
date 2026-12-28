# Independent Local Verification & PR-Sealing of Cloud #1 (`EXACT_CERTIFIED [[126, 42, 8]]` Weight-8 CSS qLDPC Code)

## Role & Strict Law-3 / Law-4 Mandate
Do NOT trust the Cloud output on faith! Independently extract, compile, kernel-check, C++/Python exact-distance verify, prior-art verify, and package the complete deliverable from:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/CLOUD1_QLDPC_RECORD_OUT.md`
into a PR-ready directory at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud1_qldpc_126_42_8_w8/deliverable/`

Run CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). Never mutate `CLOUD1_QLDPC_RECORD_OUT.md`.

## Mandatory Steps (Fail Closed on ANY Mismatch!)
1. **Extract Exact Code & Matrices:** Read `CLOUD1_QLDPC_RECORD_OUT.md` completely and extract:
   - The exact Lean 4.37.1 source(s) into `deliverable/lean/` (`leanprover/lean4:v4.37.1`, `import Init` ONLY).
   - The exact C++ and Python exact-distance / verification scripts into `deliverable/cpp/` and `deliverable/python/`.
   - Exact parity-check matrices $H_X, H_Z$ (`42 x 126` binary matrices, or exact rank-42 sparse/compact specification) into `deliverable/data/`.
2. **Local `Lean 4.37.1` Fresh Build + `$HOME/.local/bin/leanchecker --fresh`:**
   - Build in a temp SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud1_qldpc/` (`lake build --wfail`).
   - Confirm `import Init` ONLY, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`!
   - Run `#print axioms` on EVERY named theorem.
   - Run `$HOME/.local/bin/leanchecker --fresh` — MUST exit `RC=0`!
3. **Independent Exact Distance & CSS Verification (TWO Zero-Shared-Code Exact Oracles!):**
   - Run the extracted C++ and Python exact meet-in-the-middle distance certifiers locally on our machine (max 2 threads!).
   - Write a **SECOND completely independent zero-shared-code Python + C++ verifier** (`deliverable/python/independent_css_oracle.py` + optional tiny independent C++ MITM) that constructs $H_X, H_Z$ DIRECTLY from the 16 exponents in $C_{21}$:
     $S_A = \begin{pmatrix} \{17,19\} & \{7\} & \{5\} \\ \{9\} & \{3,6\} & \{8\} \end{pmatrix}$, $S_B = \begin{pmatrix} \{7,20\} & \{10\} & \{3\} \\ \{15\} & \{1,16\} & \{18\} \end{pmatrix}$
     and independently verifies:
     - Exact $n = 126$, exact $H_X H_Z^\top = 0 \pmod 2$,
     - Exact $\operatorname{rank}_{\mathbb{F}_2}(H_X) = 42$, $\operatorname{rank}_{\mathbb{F}_2}(H_Z) = 42$, so $k = 126 - 42 - 42 = 42$,
     - Exact max row weights $(w_X, w_Z) = (8, 8)$ and max column weights $(q_X, q_Z) = (3, 3)$,
     - Exact nonexistence of ANY logical operator of weight $\le 7$ on BOTH $X$ and $Z$ sides ($d_X \ge 8, d_Z \ge 8$), AND explicit verified logical operators of exact weight $8$ on BOTH sides ($d_X = d_Z = 8$)!
     - R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, 0 floats in exact checks!).
4. **PR-Ready Packaging (`apros` Gate + `SHA256SUMS`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Stage clean `deliverable/README.md`, `deliverable/FINDINGS.md`, `deliverable/REPORT.md` — run `verify_apros_gate.py <file> --dupes --strict` (`0/0` on all 3 docs! Zero internal IDs, zero `/home/` paths, zero em-dashes, zero model/vendor/CLI names, honest qualification vs `[[128,20,12]]` `kd^2/n=22.5`!).
   - Generate `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` is `100% OK`, 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`.
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud1_qldpc/` before exiting.
5. **Write Final Verification Receipt:**
   Write a crisp receipt to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud1_qldpc_126_42_8_w8/LOCAL_VERIFY_CLOUD1_RECEIPT.md`
   with `VERDICT: PASS` or `VERDICT: FAIL`, exact `[[126, 42, 8]]` oracle verification counts, `leanchecker --fresh RC=0`, `apros 0/0`, and `SHA256SUMS` manifest hash!
