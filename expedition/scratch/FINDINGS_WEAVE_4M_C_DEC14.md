# `WEAVE-4M-C` (`LPI-65` Grand Finale) — Digest (`2026-12-14`)

- **Model & Cost:** `opencode/subq-savant-1.4-free#low` (`$0.00`), `3` chunks `<4.8 MiB` (`628` files: `617` newly uncovered `T^0` + `3` prior Law-3 weaves + `2` sanitized ledgers; `10,322,441 B`; `/tmp/weave_4m_c_chunks/` deleted post-run).
- **Exact Telemetry:** `input_tokens=3,395,751` (`84.89%` of 4M), `output_tokens=20,478` (`751 L`), `reasoning_tokens=40,520`, `steps=1`, `tool_uses=0`, `rc=0`, `wall=1005.43s`, `stderr=0 B`.
- **Combined 4M Tokens (`A + B + MATH + C`):** **`14,160,089` primary tokens** (`3,785,438 + 3,329,085 + 3,649,815 + 3,395,751`) at `$0.00`.
- **Full Audited Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WEAVE_4M_C_GRAND_META_BRAID_DEC14.md` (`1,455 L`, `155,222 B`, `sha256: 5f326aa9a2a791b8307f7d2e20da384ac35a7689b6cdbeb57c2c764810f3d351`).
- **Law-3 Exact-$\mathbb{Q}/\mathbb{Z}$ Anchors (`8/8` `VERIFIED_EXACT`):**
  - `G1` Cleared-ring, `3x3` Schur–Haynsworth (`det=4`, `In=(3,0,0)`), singular-pivot `[[0,1],[1,0]]` (`(1,1,0)`), double resolvent `(H+aI)^{-2}`, rank-1 commutator `[[0,-12/25],[12/25,0]]` vs `0`.
  - `G2` Char-2 wall (`per=3, det=1, diff=2`), Rule 150 `N=65` (`3^{16}=43,046,721` vs `F_2` `{0,16,49}`), CSS `H_X H_Z^T=[[2,6],[0,2]]`, bent-4 Walsh `{+4,-4}`.
  - `G3` Centered/grouped Hadamard DC (`257/16 -> 0`, `H_64` ratio `2`) & `A=D` zero-lift vs `A!=D` rank-1 cross-block.
  - `G4` Al-Bīrūnī `s s'=25` & 3D `Phi_h` `n_z` flip (`1/4 -> -1/4`), Al-Battānī `s_3=44/125` vs hyperbolic `c=2` (`56`), 1D/2D Krawczyk (`q=33/59, 1/2`), Sturm `3` roots in `(0,4)`.
  - `G5` Leech 11-design `S^{23}` moments (`L*M=[46592,5376,960,224,63]`, Type-3 `4608`, Golay `4096`, `1 < 3/2 < 2`).
  - `G6` Strassen `7^3=343 < 512=8^3`, `3x3` Faddeev–LeVerrier (`e=[6,10,4]`, `B_3=0`, `S^{-1}=B_2/4`, strict crossover `n_lam > 3d`).
  - `G7` Gowers `||f||_{U^3}^8=1` vs bent 8th Walsh `2^{-3d}` (`1/64`, `1/4096`), binary64 blind spot (`m^4-H>0` vs `-2^{-52}`).
  - `G8` `4x4` Schur stiffness (`det=71`, `S_D=[[33/19,20/19],[20/19,53/19]]`, `In=(4,0,0)`) & `(n_+,n_-,n_0)` rank-1 PSD `(1,0,1)` / indefinite `(2,1,0)`.
- **Slips Caught & Repaired (`8`, zero in PR):** `2^{-(3d-4)} -> 2^{-3d}`; `t_deep^2=sqrt(2) -> 2`; `(n_+,n_0,n_-) -> (n_+,n_-,n_0)` inertia swap; `[H_a, I-eps VV^T]=0` iff `V` eigenvector (vs `V in ker H` for `H_a V=aV`); missing `1/sqrt(64)` norm; `r=u^2+v^2` on `n_z`; `U^3` degree `2<3` in `F_2`; `4` path typos (`96/100` hits).
- **Public Synthesis PR (`Foundation-0/f0`):** https://github.com/Foundation-0/f0/pull/88 (`scouting/cross-domain-operator-synthesis` @ `d5c2448f5e67474e448e1238904273f10f256b72`).
- **Package & Oracle:** `deep-fields/scouting/cross-domain-operator-synthesis/` (`apros` + PR `#140` + `clean-writing` `README.md`, `verify_operators.py`, `test_mutations.py`, `verification_receipt.json`, `SHA256SUMS`) + `.github/workflows/cross-domain-operator-synthesis.yml`.
- **Verification & CI:** `3x -I` byte-identical (`sha256 f5254900...`, `0 B` stderr, `0` bare `assert`s), **`20/20` mutants killed** under `-O`, `SHA256SUMS` `4/4 OK`, `0` privacy/WC/ID/model/path leaks, GitHub Actions CI **GREEN (`2/2` pass, `0` fail)**: `site/check` (`15s`) + `cross-domain-operator-synthesis/verify` (`6s`).
