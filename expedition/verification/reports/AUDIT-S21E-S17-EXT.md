# AUDIT-S21E-S17-EXT — Dual-Stage External Verification of `Track S21e` (`math0`) & `Tracks S17/S18/S19a/S19b` (`cave-expedition`)

- **Report ID:** `AUDIT-S21E-S17-EXT`
- **Date:** 2026-11-25
- **Targets:**
  - **Target 1 (`Track S21e` -> `Foundation-0/math0`):** `publish/math0-s21e-escher-metamorphosis/` (`studies/track-s21e-escher-metamorphosis @ 20b0512a47f8777519b5f1e1dfbbf25d8175b879` atop `origin/main @ f9970082fb1208bbbc0639f83dbd8e867ea9a1ac`, vs source `track-s21e-escher-metamorphosis-symmetry-bridge/`)
  - **Target 2 (`Tracks S17/S18/S19a/S19b` -> `Foundation-0/cave-expedition`):** `publish/cave-s17-s18-s19-baselines/` (`symbiosis/track-s17-s18-s19-baselines @ 1f328719a27e887a7ec87053401c23874fa6b64a` atop `origin/main @ f2726a2f79e3dfd7c025ac0b4d6d4988c16ad25a`, vs source `track-s17*`, `track-s18*`, `track-s19a*`, `track-s19b*`)
- **External Collaborator Provenance:**
  - **Part 1 (Git Provenance, `cmp -s`, Hygiene, 3-Mode `-I` Suite & `cmp` Replay):** Hermes Agent (`hermes v0.23.4`, `tencent/hy4-flash:free` on `nous`, `--in .../publish --max-turns 18 --ignore-rules -t file,terminal`, session `local-875600c6a1685027d5043f4bd0a2a5709a79321fc51378ce90cf1a67e36dafe`)
  - **Part 2 (`merge-tree`, `audit-check`, `twin-check`, `S21e REPORT.md` Math Audit, 26/26 Independent `Fraction` Checks, Scratch Cleanup):** Anthropic Claude Code (`claude 2.1.332`, `claude-opus-5-5`, `--effort medium`, `--tools "Read,Grep,Glob,Bash"`, session `p10_claude_part2`, strict read-only, zero-model-pollution clean-room prompts per `SOP-11`)
- **Verdict:** **Target 1 (`Track S21e`): `VERIFIED_WITH_NITS` | Target 2 (`Tracks S17/S18/S19a/S19b`): `VERIFIED_WITH_NITS`** (`0` failing tests, `0` new merge conflicts, `0` safety/leak findings; non-blocking documentation/attribution nits recorded below).

---

## 1. Combined Provenance, 3-Mode `-I` Tests, `audit-check`, & `merge-tree`

| Check | Target 1 (`S21e` @ `20b0512a`) | Target 2 (`S17–S19b` @ `1f328719`) |
|---|---|---|
| `git status --porcelain` (pre & post) | Empty (`0` dirty, `0` `__pycache__`) | Empty (`0` dirty, `0` `__pycache__`) |
| `DCO=1`, `REV_LIST=0 1`, additive files | `1` commit, `6` files under `studies/track-s21e-.../` | `1` commit, `20` files across `symbiosis/track-s1*/` |
| `cmp -s` / `diff -rq` vs source dirs | **`5/5` bit-identical** + new `README.md` (`11,729` B `REPORT.md`) | **`20/20` bit-identical** across all `4` tracks |
| `git merge-tree --write-tree` vs `origin/main` | **`RC=0`** | **`RC=0`** |
| Open PRs (`gh pr list`) / remote refs & sibling staged overlap | `22` refs (`0` overlapping paths; `6` pre-existing main conflicts); `0` overlap w/ `math0-s20e-sokoban-farkas` | `10` refs (`0` overlapping paths; `3` pre-existing main conflicts); `0` overlap w/ `cave-s20c-physical-telemetry` |
| `test_*_r5.py` across `-I -B`, `-I -O -B`, `-I -B -W error` | **`4/4 OK ×3`** | **`6/6`, `10/10`, `9/9`, `7/7` OK ×3** (`32` tests × `3` = `96` passes) |
| `*_audit.py --check` (`×3`) & `--standalone --json \| cmp -s` | **`OK ×3`**, `cert_sha=72039ed9…`, `cmp rc=0` (`7,372` B) | **`OK ×3` each**, certs `465b4a3b…`, `415a4f98…`, `4d7309ae…`, `e5581801…`, `cmp rc=0` (`11300/12383/13797/17921` B) |
| `aletheia audit-check <dir> --strict-ancestors --safety-scan` | **`status=PASS, RC=0`** | **`status=PASS, RC=0`** on all `4/4` dirs |
| `aletheia twin-check` (`aletheia-s110-geosphere-weft` <-> `cave-s17-s18-s19-baselines`) | N/A | **`RC=0, passed=True`** (`OK=7, DRIFT=0, PENDING=2`, `unknown=0`, `known=25, pending=44`) |

## 2. Independent Zero-Import Pure-`Fraction` Verification (`26/26 PASS` + `S17` Congruence)

- **`S21e` `W(E8)` intertwiner (`240` roots):** $A = \frac{1}{2}(H_4 \otimes I_2)$ satisfies $A^\top A = I$, maps $E_8$ bijectively onto itself ($A \in \mathrm{Aut}(E_8) = W(E_8)$), $(I_4 \otimes H_2)(H_4 \otimes I_2) = H_8$; root support redistributes `{2:112, 8:128} -> {1:16, 4:224}` with 14 weight-4 supports forming Steiner `3-(8,4,1)`; Steiner probe `min d^2 = 9801/20000` with unique nearest root & nonzero 4th coordinate.
- **`S21e` Weyl chambers:** $\rho^2 = 620$, `120` positive roots, `0` ties, heights `1..29`, $\|\mu\|^2 = 31/45$, `52` roots in $\sqrt{2}$-ball, `min d^2 = 34/45$.
- **`S21e` Harmonic Coulomb Hessians & Truss:** $|T_d| = 24$, traceless symmetric $T_d$-equivariant space `0` (Schur on $T_2$); $C_{3v}$ dim `1`, $P_{A_1} H P_E = 0$; all pyramid/`D4h`/`D2h` inertias `(1,2,0), (2,1,0), (0,0,3), (2,1,0), (1,1,1), (1,2,0)` exact; two-bar truss from energy (`x* = -1/10 -> diag(200/99, 0)`, `x* = -109/100 -> diag(200/99, -2000/209)`, corner `(7/10, 3/2)`, `det=64/105`, `tr=44/21`, `(2216/4375)^2`); Voigt `C3` `one_per_plane` PD `(6,0,0)`.
- **`S17` Sylvester inertia (Faddeev–LeVerrier + Descartes):** `Z2 -> (1,1,0)`, `Z3 -> (1,1,1)`, `Z4 -> (2,2,0)` invariant under congruence $S^\top Z_4 S$.

## 3. Honesty & Non-Blocking Nits (`0` Blockers)

- **Target 1 (`S21e`):**
  1. `oracle.py:730-731` hardcodes `axis_1sparse_d2_max_std_to_had` and `axis_1sparse_gain_sq_std_to_had` (numeric values accurate, not dynamically recomputed).
  2. `REPORT.md` §4.1 writes `"Breaking D2h -> C3"` ($C_3$ is not a subgroup of $D_{2h}$; section header `"D2h vs C3"` is accurate).
  3. Full $6\times 6$ Voigt tensor is absent from certificate JSON (so `4083/64009` and `180/529` require off-diagonal entries beyond `C14` alone).
  4. `README.md` exists only in the staged `publish/` copy (`25` L added cleanly during staging).
- **Target 2 (`S17/S18/S19a/S19b`):**
  1. `AUDIT-114/117/118A/118B` (plus `AUDIT-999` negative-test ID) come from internal expedition `verification/AUDIT_LOG.md`, whereas `cave-expedition`'s `AUDIT_LOG.md` runs through `AUDIT-019` (`aletheia twin-check` still passes `unknown=0`; clarify in PR description that those are original expedition IDs).
  2. `TORUS_ACTIVITY_REPORT.md:9` uses `"4-mode"` (meaning 3 `-I` modes + `PYTHONHASHSEED=42`; hash `5223f581…` accurate). *(All temporary scratch `<hermes-scratch>/audit_*.sh` & `/tmp` scripts were removed cleanly post-verification.)*
