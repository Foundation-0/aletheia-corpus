# AUDIT-212-QWEN4MAX — Independent Cross-Family Lean 4 Verification of `Track S112`

- **Report ID:** `AUDIT-212-QWEN4MAX`
- **Date:** 2026-11-25
- **Target:** `track-s112-natural-systems-stage-b-lean/` (`8` files, `0` subdirs)
- **External Collaborator Provenance:** Alibaba Qwen4-Max (`qwen4-max`, Qwen Code CLI `qwen 0.28.4`, session `1bc32644-5dfc-453e-92d0-f61f57aa850f`, strict read-only `--approval-mode yolo --exclude-tools edit write_file enter_worktree agent save_memory manage_memory`, `--advisor off`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`0` defects; `5` minor documentation/thinness notes) — All `8/8` frozen file SHA-256 digests unchanged pre/post (`FILE_COUNT=8, DIR_COUNT=0, __pycache__=0, .lake=0`), live `Lean 4.36.0` compiles cleanly (`rc=0, 3,598 B stdout, 0 B stderr, 0 warnings, 0 imports`), `34/34` public theorems report `31 × [propext, Quot.sound] + 3 × []` (`0 sorryAx, 0 Classical.choice, 0 Lean.ofReduceBool, 0 Lean.trustCompiler`) + `23` constructive private helpers, `0` Python floats/bare asserts, **`15/15 OK ×3 -I` (`0` skips, bit-identical timing-normalized stderr SHA `913bb5a13f8b8d4d`)**, `--check` (`c9001018…d8d67e8` / `f49de1e2…ae60a35`), `--verify-pins` (`4/4 PINS_OK`), `--verify-lean` (`theorems_verified: 34`) PASS, and `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --scripts verify_natural_systems_lean.py test_natural_systems_lean_r5.py` **`status=PASS, rc=0` (`r4=2/2`, `lean=0`, `safety=0`, `ancestors=0`)**.

---

## 1. Frozen `8/8` File Inventory & SHA-256 Digests (`Pre == Post`) — `PASS`

`PRE_FILES=8, DIRS=0, PYCACHE=0, LAKE=0` -> `POST_FILES=8, DIRS=0, PYCACHE=0, LAKE=0` (`0` bytes changed across the track):

| File | Mode | Bytes | SHA-256 (Pre == Post) |
|---|---|---:|---|
| `lean-toolchain` | `0o644` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `0o644` | `134` | `7cda47ebd1198c1dce3bf8f8884f530286d673bc4ee18ea9d2aa4a0aa4bc6ac7` |
| `NaturalSystemsConservation.lean` | `0o644` | `91,991` | `4af4aa9d1ab3c6f7ee732e80c6b9e92924cd898e39a4031c0f910bb697413b5d` |
| `REPORT.md` | `0o644` | `15,757` | `c0ed40a61a01cf252c1637bfb918a7cf5e54c2b5760fe5efa3371528c5fb9388` |
| `s112_natural_systems_certificate.json` | `0o600` | `7,421` | `119db5d9f052043d26c42409ad90b0dcb9f540ffea734b20ae6ac293a986b735` |
| `s112_natural_systems_oracle.py` | `0o644` | `33,615` | `80b00844a1d081245339e2aa988e1e13f553967f096b54460d3e1801d1c4271c` |
| `test_natural_systems_lean_r5.py` | `0o644` | `43,632` | `0a5a67a256b24d65963a2b112a105ec616a844cc6cd7855a8c2c4d2d033d1196` |
| `verify_natural_systems_lean.py` | `0o644` | `33,601` | `bf1ba2e47e30bf0f46e46e6a6d6a21fef3d92adaca104bad057e67cad420fef4` |

---

## 2. Live `Lean 4.36.0` Compilation & 34-Theorem Semantic Audit — `PASS`

- **`lean --version`:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b…, Release)` (matches `lean-toolchain`).
- **`lean NaturalSystemsConservation.lean`:** `rc=0`, `3,598 B` stdout, `0 B` stderr, `0` warnings, `0` non-axiom lines, `0` `import` lines (zero Mathlib).
- **Theorem & Axiom Count:** `34` public theorems (`7+6+7+7+7`) + `23` `private theorem` helpers (`0` choice). `#print axioms`: **`31 × [propext, Quot.sound] + 3 × []`**, **`0` `sorryAx` / `Classical.choice` / `Lean.ofReduceBool` / `Lean.trustCompiler`**. Token hits for sorry/choice occur strictly in `--` comments (lines 2, 57).
- **Python AST (`3` `.py` files):** `0` float literals, `0` bare `assert`s.
- **Full 34-Theorem Semantic Cross-Check vs `REPORT.md` §2:**
  - **Portal 1 (`7`):** Multiplicative `C_row` `iff` ($\lambda \neq 0$), Bingham witness ($25/52 \le 1/2$, post-prune $C_{\text{row}}=1$), universal `BlockH4` commutation + anisotropic breach, dark-mode `PX=0`, **`p1_lif_lyapunov_universal_2step_lasalle`** unbounded $\forall v,g : \mathbb{N}$ (`1`-step $\le$, exact `(0,20)` tie $E=20$, strict `2`-step drop elsewhere).
  - **Portal 2 (`6`):** Equal-diffusion impossibility, trace negativity, **Turing necessity** ($d_v j_{11} + d_u j_{22} > 0 \land d_u \neq d_v \land j_{11}j_{22} < 0$) checked satisfiable (`J=(7,15;-12,-10), du=1, dv=20, \mu=3`), unbounded mode factorization, $20\mu^2-120\mu+175$ band (`-5 < 0` at $\mu=3$), $K_n$ zero-sum spectrum.
  - **Portal 3 (`7`):** Commutator symmetry, helicity rate $2\langle Kv, Cv\rangle = \langle v, [C,K]v\rangle$, **constructive polarization Beltrami `iff`**, Cayley energy/helicity, all-moment induction (`matPow`), parity flip, unbounded diagonal Rayleigh SOS double sum.
  - **Portal 4 (`7`):** Plato $27+64+125=216$ SOS, universal Murray SOS ($\forall r,u>0$), Thomson/Dirichlet unbounded sym-PSD power min, Physarum $\gamma=1$ & $\gamma=2$ separatrix `(1/9, 4/9)` fixed point (`72=72`, `288=288`), Rayleigh/Braess cross-products (`128<129`, `86<96`), $\forall n_0 \ge 2001$ chasm (`2001/2`).
  - **Portal 5 (`7`):** Unbounded $m \times n$ Darboux intertwining, eigenvector norm $(\lambda-c)\|v\|^2$, kernel collision/orthogonality, Pythagorean lower bound, Sylvester congruence + trace witness `0 != -1`, 5×5 SUSY zero modes, **`p5_hopf_dark_fiber_phase_invariance`** universal $\forall q,a,b,D$ with $a^2+b^2=D^2$ right quaternion multiplication (`qMulR`, $ji=-k, ki=j$) scaling all 3 Hopf coordinates by $D^2$.

---

## 3. Isolated Tests, Verifier CLI & `aletheia audit-check` — `PASS`

| Check | Result | Receipt |
|---|---|---|
| `test_natural_systems_lean_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`15/15 OK ×3`** | `rc=0`, `0` skips; timing-normalized stderr SHA **`913bb5a13f8b8d4d`** bit-identical ×3 |
| `verify_natural_systems_lean.py --check --json` | **`OK`** (`full_replay=true`) | `payload=c9001018…d8d67e8`, `cert=f49de1e2…ae60a35` |
| `verify_natural_systems_lean.py --verify-pins --json` | **`PINS_OK` (`4/4`)** | All `4` upstream Stage-B pins verified exact |
| `verify_natural_systems_lean.py --verify-lean --json` | **`OK` (`34` theorems)** | Source SHA `4af4aa9d…`, Lean `4.36.0` `--stdin` `0` stderr/warnings |
| `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --scripts …` | **`status=PASS, rc=0`** | `r4_scripts=2/2` (verifier stdout `a1b37266ecf4` ×3; test `15/15` ×3), `lean=0/0`, `safety=0` (`8` files, `0` gap/undecodable), `ancestors=0` (`6` dirs), `bare_assert=0, crlf=0, leak=0, symlinks=0` |

---

## 4. Cosmetic Notes (`0` Defects)

1. Theorem 6 (`p1_mult_safety_margin_crossing_and_cos_repair`) carries an unused `hlam : lam != 0` hypothesis in its cosine identity (holds for all `lam`).
2. Theorem 13 (`p2_complete_graph_all_or_none_spectrum`) inlines `L_{K_n}` directly in the conclusion via a single zero-sum rewrite (genuine as stated, thin operator encoding).
3. Theorem 19 Lean docstring refers to involution though `P^2 = I` is unassumed (`REPORT.md` matches actual weaker statement).
4. Historical Wave-10 adversarial receipts in `REPORT.md` §3 (`82/82` fuzzer, `207/207` mutate, `28/28` BoolOp, `7`-env sweep) were outside this live re-run scope (`0` contradictions observed).

---

## 5. R2 Delta Addendum (`publish/aletheia-s112-natural-systems-lean @ 15299f60bfcf` atop `origin/main @ 214cff65`) — **`VERIFIED_WITH_NITS`** (`0` Defects, All Prior Nits Closed)

- **Provenance (`AUDIT-212R2`):** Zhipu GLM 5.3 (`zai-glm-5-3`, Mistral Vibe CLI `vibe 3.1.4`, session `18a78385-6f67-6a6f-bf0b-5d429bacfa29`, strict read-only `--enabled-tools bash --enabled-tools read_file`, resumed cleanly post-deadline, CPU-only, zero-model-pollution clean-room prompt per `SOP-11` after initial `qwen4-max` R2 run exceeded wall-clock `--max-wall-time`).
- **Staged Git & Twin Parity:** `git status --porcelain` empty pre & post (`0` `__pycache__`, `0` `.lake/`), `DCO=1` (`Signed-off-by` present), `rev-list --left-right --count origin/main..HEAD` = `0 1`, `8` strictly additive files (`+4275/-0`) under `evidence/track-s112-natural-systems-stage-b-lean/`, **`8/8` files `cmp -s` bit-identical** to `track-s112-natural-systems-stage-b-lean/`, and `git merge-tree --write-tree` **`RC=0`** vs `origin/main` and `bf965fb4` (`s110` branch).
- **Updated Manifest Digests (`7/7` non-report hashes verified against `REPORT.md` §4):** `NaturalSystemsConservation.lean` `0f2accb66c6beed16cde96b9b11fdbfbae7d27a5e23bb4070de4835abf65090b`; `s112_natural_systems_oracle.py` `8bf6ce6773853904cc31cd0638e33299ef1dfada0bee73125e55b2b240fd06ae`; `verify_natural_systems_lean.py` `bf1ba2e47e30bf0f46e46e6a6d6a21fef3d92adaca104bad057e67cad420fef4`; `test_natural_systems_lean_r5.py` `0a5a67a256b24d65963a2b112a105ec616a844cc6cd7855a8c2c4d2d033d1196`; `s112_natural_systems_certificate.json` `93c550316c5b65bc43f196469fba20892d088a9777f80f10b6b0ebc6727b6217`; `lakefile.toml` `7cda47eb…c6ac7`; `lean-toolchain` `582a63f8…b774a`.
- **Live `Lean 4.36.0` (`611c117`) & Closed-Nit Audit:** `rc=0, 0 B stderr, 0 imports, 0 warnings`; `34/34` `#print axioms` = `3 × [] + 31 × [propext, Quot.sound]`, `0 sorryAx / Classical.choice`; `23` `private theorem` helpers. Direct line-anchored inspection confirmed all `8` closed nits: `Thm 6` (`:411` `hlam : lam != 0` used in `iff` cosine invariance), `Thm 13` (`:611–660` explicit `completeLap` `matVec` + constant `0`-mode & zero-sum `n`-mode `forall i < n`), `Thm 19` (`:976` symmetric parity docstring), `Thm 22` (`:1154` `0 < r` dropped), `Thm 25` (`:1254` both `4 D_1 < D_2` & `D_2 < 4 D_1` + `(1/9, 4/9)` `decide` fixed point), `Thm 26` (`:1300` exact cross-products incl. `3*16 - 43 = 5`), `Thm 27` (`:1309` `(hn : 2001 <= n0)` tight at `2001`), and `Thm 32` (`:1574` bilinear congruence + BOTH `tr(D L D) = -5 != 0` & `tr(D L) = -1 != 0`).
- **Suites, `twin-check` & `audit-check`:** `test_natural_systems_lean_r5.py` **`15/15 OK ×3 -I`** (`0` skips); `verify_natural_systems_lean.py --check --json` (`full_replay: true`, `payload=53806ade…`, `cert=9e033515…`), `--verify-lean --json` (`34` theorems OK), `--verify-pins` (`4/4 PINS_OK` in twin layout); **`tests/run_all.py 173/173 OK ×3 -I`** (timing-normalized output parity, `test_28_r4_is_three_modes_everywhere_it_is_stated` `ok`, `13/13` mutants killed, `0` bare asserts); `twin-check --cave-root publish/cave-s20c-physical-telemetry` **`OK=7, DRIFT=0, PENDING=2`** (`unknown=0`); `audit-check` **`RC=0`** on track (`--lean-audit --strict-ancestors --safety-scan`) & repo CI (`audit-check . --strict-ancestors --scripts examples/worked_resonance_cycle/run_demo.py`, `0` path/symlink finds).
- **Procedural Nits (`0` Bundle Defects):** `--standalone` is an oracle-script flag (`s112_natural_systems_oracle.py`), not a verifier flag (replay verified via `--check full_replay=true` + `8/8` twin parity); `--verify-pins` expects twin-repo `notes/` under `TRACK_DIR.parent` (`PINS_OK 4/4` in twin dir vs `IO_OPEN_FAIL` under `evidence/`); default `twin-check` `DRIFT=5` resolves cleanly with `--cave-root publish/cave-s20c-physical-telemetry`.

---

## 6. R3 CI Delta Addendum (`publish/aletheia-s112-natural-systems-lean @ 62623039b29b`, `+20/-0` `*_audit.py` Wrapper) — **`VERIFIED`** (`0` Defects)

- **Provenance (`AUDIT-212R3-CI`):** Zhipu GLM 5.3 Flash (`zai-glm-5-3-flash`, Mistral Vibe CLI `vibe 3.1.4`, session `8c44ace6-25d1-5723-7997-3e65770cbe84`, strict read-only `--enabled-tools bash --enabled-tools read_file`, CPU-only `CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`).
- **Scope & Git Diff Integrity:** `git rev-parse HEAD` = `62623039b29bdb4ed54a485927c8148c9d9a5b3c` (parent `15299f60bfcf`); `git status --short` empty pre & post (`0` `__pycache__`); `DCO=1` (`Signed-off-by` present); `git diff 15299f60bfcf..62623039b29b` is strictly the additive 20-line wrapper `evidence/track-s112-natural-systems-stage-b-lean/s112_natural_systems_audit.py` (`+20/-0`, `0o644`, SHA-256 `a92f9acdc14f8a4e0eb2c66d26cd07f6b459bf3f697ec9cdca3a84953b464818`). AST & byte hygiene on the new file: `0` bare `assert`s, `0` float literals, `0` absolute home-dir paths, `0` CRLF bytes; pure `sys.path` shim delegating `main(argv)` directly to `verify_natural_systems_lean.main()`.
- **CI Contract & Test Suite Execution (`all RC=0`):**
  - `.github/workflows/aletheia-ci.yml:149-168` `evidence-tracks` discovery glob across all `36` `evidence/*/*_certificate.json` tracks: **`36/36` resolve `audits=1` (`0` `CONTRACT_FAIL`)**, matching `[ "${#audits[@]}" -eq 1 ]`.
  - `s112_natural_systems_audit.py --check s112_natural_systems_certificate.json` across `-I -B`, `-I -O -B`, and `-I -B -W error`: **`RC=0` (`3/3` from repo root AND `3/3` inside track dir)**.
  - `test_natural_systems_lean_r5.py` (`-I -B`): **`RC=0`**; `s112_natural_systems_audit.py --verify-lean`: **`RC=0`**.
  - Repo `tests/run_all.py` (`python3 -I -B`): **`RC=0`, `173/173 OK`** (`tests_bare_asserts=0`).
  - `aletheia audit-check evidence/track-s112-natural-systems-stage-b-lean --lean-audit --strict-ancestors --safety-scan --scripts s112_natural_systems_audit.py verify_natural_systems_lean.py test_natural_systems_lean_r5.py`: **`RC=0`**.
  - `git merge-tree --write-tree HEAD origin/main`: **`RC=0`** (clean merge).
- **External Hygiene Note (`0` Delta Defects):** Outside this commit, existing `s100/s101`/gates helpers briefly wrote three 0-byte temp artifacts into `/tmp` during suite execution; the reviewer removed those temporary files cleanly (`0` remaining on `/tmp` recount).


