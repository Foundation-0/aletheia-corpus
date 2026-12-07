# Studies: Wave-2 Machine-Checkable Pure-$\mathbb{Z}/\mathbb{Q}$ Certifiers (`AUDIT-102R`, `AUDIT-110R`, `AUDIT-111R`)

Adds three self-contained, dual-family independently `VERIFIED`, zero-float Python 3 standard-library studies under `studies/` (sibling to `studies/integer-mult/`), with **zero edits to existing repository files** (`README.md`, `AREAS.md`, `data/`, `studies/integer-mult/` untouched) and **zero `.github/workflows/` changes**.

All `16` core study files across the three packages are **byte-identical** to their frozen multi-family verified audit artifacts (`int` / `fractions.Fraction` only, zero IEEE-754 floats on trust paths or JSON, zero bare `assert`s, zero external writes, plain status labels, explicit `N0`/`N1` attribution, and full offline re-check commands).

---

## Included Studies (`3` Self-Contained Pure-$\mathbb{Z}/\mathbb{Q}$ Packages)

### 1. [`studies/expedition-nature-extended-audit102r/`](studies/expedition-nature-extended-audit102r/) — Extended Nature-Inspired Exact Operators (`AUDIT-102R`)
- **Standing & Credit:** Independently `VERIFIED` across 2 model families (Author `spectral-prover`; Verifiers `Muse Code` & `verifier`; human review pending). `N0` classical literature (`NATX-N0-01`..`08`, DOI-pinned) + `N1` (engineering/audit) pure-$\mathbb{Q}$ exact certifier.
- **Exact Certified Results (`5` Pillars, `11` Dynamic Must-Fail Controls):**
  - Hopfield–Ninio kinetic proofreading exact $(k+1)\times(k+1)$ rational linear solver (`1030301/1003003001`, `98.225762×` reduction vs. reversible equilibrium `1720267/17051017` & coupled-gate controls).
  - Exhaustive $256$-string $\{0,1\}^8$ Forrest negative selection (`0` false positives, non-monotone hole jump `56 > 8` at $r=4$, $r=2$ collapse, uncensored `1/2` FP control).
  - Exact integer-spectrum $C_6$ Turing reaction–diffusion (`[0, 1, 3, 4]`, `max_eigenvector_residual = 0/1`, incl. spectral-gap control `(1/3, 19/10)` where continuous $h(2)=-2/5 < 0$ yet all discrete modes stay $> 0$).
  - Tie-free pure-integer $N=16$ topological $k=6$ flocking & Kirchhoff $R_{\mathrm{eff}}(0,15) = 725369524/1223911449$ invariant under $s \in \{1..4\}$ dilation vs. metric $r^2=144$ fragmentation (`16` singletons) and sub-critical $k=1$.
  - Turrigiano multiplicative scaling $\to$ `siliquant` absmax / $D_8$ exact `0/8` code-flip commutation vs. `Code.centre`-class `8/8` flips and inward-tie $D_8$ preservation (`[0,1,0..0] -> [0,6,0..0]`).
- **Verification Receipts:** 4-mode `-I` parity == committed `nature_extended_certificate.json` (`a97a174b...`, inner `431dfc2d...`), `--check OK`, `7/7` R5 OK, `aletheia v2.0.0 mutate --max-mutants 0`: **`167/167` (`164+3`, `100.0%`) KILLED** (`0` survivors), `27/27` adversarial probes `0` bypasses, `audit-check --strict-ancestors --safety-scan PASS`.

### 2. [`studies/expedition-erlang-otp-supervision-audit110r/`](studies/expedition-erlang-otp-supervision-audit110r/) — Erlang/OTP Supervision Tree Semantics (`AUDIT-110R`)
- **Standing & Credit:** Independently `VERIFIED` across 2 model families (Author `spectral-prover`; Verifiers `Muse Code` & `verifier`; human review pending). `N0` classical Erlang/OTP (Armstrong 2003, `supervisor.erl`, `Moissanite-Labs/exo#1200 @ ccdc929a`) + `N1` (engineering/audit) pure-$\mathbb{Z}/\mathbb{Q}$ finite-state soundness certifier.
- **Exact Certified Results (`5` Pillars, `10` Dynamic Must-Fail Controls):**
  - Exact $3\times 3$ `{permanent, transient, temporary} × {normal, shutdown, abnormal}` restart matrix (`4` restart, `5` drop).
  - `one_for_one` / `one_for_all` / `rest_for_one` Frozen-Snapshot Non-Churn (never resurrecting `temporary` or dead `transient` children; `rest_for_one` yields `0` stale downstream verifiers without restarting upstream `planner`).
  - Exact inclusive sliding-window restart intensity on integer (`5/1`) and non-dyadic rational (`1/3`) ticks + 2-level escalation (`root_terminated_at = "5/1"`) + fail-closed post-escalation/post-promote trailing-event guards.
  - Asymmetric fault-isolation BFS proof: unidirectional `monitor` (`0` collateral kills) strictly dominates bidirectional `link + trap_exit=True` (`2` collateral kills on `kill`).
  - `exo#1200` sticky-stop & `not_dispatched` safety-dominance composition with `aletheia v2.1+` Two-Zone Hybrid Swarm promotion.
- **Verification Receipts:** 4-mode `-I` parity == committed `erlang_otp_supervision_certificate.json` (`23757e7d...`, inner `338d6b16...`), `--check OK`, `8/8` R5 OK, `aletheia v2.0.0 mutate --max-mutants 0`: **`107/107` (`104+3`, `100.0%`) KILLED** (`0` survivors), `30+` Muse Code + verifier probes `0` bypasses, `audit-check --strict-ancestors --safety-scan PASS`.

### 3. [`studies/expedition-law1b-serendipity-mining-audit111r/`](studies/expedition-law1b-serendipity-mining-audit111r/) — Law-1b Unmerged-PR Serendipity Mining (`AUDIT-111R`)
- **Standing & Credit:** Independently `VERIFIED` across 2 model families / 2 continents (Author `peer-weaver`; Verifiers `DeepSeek v4.1 Flash` & `verifier`; human review pending). `N0` read-only 8-portal mining (`1,437` PRs / `387` unmerged = `296` open + `91` closed-unmerged; `40` deep-diff PRs + `4` `heedle` issues), exact pure-$\mathbb{Z}/\mathbb{Q}$ re-formulation, and draft `aletheia.spec.v2.1` Law-1b / `CS-15` protocol formalization.
- **Exact Certified Results (`6` Executable Operators `M1`–`M6`, `6` Must-Fail Controls):**
  - `M1` (`laya#1465`): item-count-weighted micro-batch accumulation (`0` residual vs. `+1/2` / `+1/10` `CS-10` collapse).
  - `M2` (`laya#698`): exact nearest-rank rational quantile indexing over $n=1..100$ exposing `+1` overshoot on `{20,40,60,80,100}`.
  - `M3` (`laya#693/#683`): affine score-to-range projection preserving non-zero schema minimums.
  - `M4` (`vegaml#57`): exact rational equivalence of scatter-add/bincount vs. direct contiguous span pooling (`0` residual).
  - `M5` (`exo#490/#911/#1136/#402/#428/#1192`): backtick backslash-newline collapse, unquoted heredoc logical-line delimiter, GNU/BSD `xargs` getopt, operand-only `gh` target resolution, pinned-key peer verification, and wake-budget FSM.
  - `M6` (`certify_law1b_serendipity_mining`, `aletheia.law1b.v1`): fail-closed Law-1b guards `G-1b.1`–`G-1b.4` with explicit declared-record vs. `--live` disk-rehash provenance boundary.
- **Verification Receipts:** 3-mode `-I` standalone parity (`fed8ac72...`), pinned live cert `serendipity_pr_certificate.json` (`45605806...`, inner `d1c16ed9...`) `--check OK`, `5/5` R5 OK, `aletheia v2.0.0 mutate --max-mutants 0`: **`130/130` (`90+40`, `100.0%`) KILLED** + **`108/108` (`88+20`, `100.0%`) AST `BoolOp` KILLED** (`0` survivors), `547` math + `31` DeepSeek + `44` verifier adversarial probes `0` bypasses, `audit-check --strict-ancestors --safety-scan PASS`.

---

## Exact Offline Reproduction (Python 3 Stdlib Only, Zero Network Calls)

```bash
# AUDIT-102R (4-mode -I parity == a97a174b..., 7/7 R5 OK)
(cd studies/expedition-nature-extended-audit102r && \
  python3 -I -O -B -W error nature_extended_certifier.py --check nature_extended_certificate.json && \
  python3 -I -O -B -W error test_nature_extended_r5.py)

# AUDIT-110R (4-mode -I parity == 23757e7d..., 8/8 R5 OK)
(cd studies/expedition-erlang-otp-supervision-audit110r && \
  python3 -I -O -B -W error erlang_otp_supervision_certifier.py --check erlang_otp_supervision_certificate.json && \
  python3 -I -O -B -W error test_erlang_otp_supervision_r5.py)

# AUDIT-111R (3-mode -I standalone == fed8ac72..., pinned live cert 45605806... --check OK, 5/5 R5 OK)
(cd studies/expedition-law1b-serendipity-mining-audit111r && \
  python3 -I -B serendipity_pr_certifier.py --standalone --json | sha256sum && \
  python3 -I -O -B -W error serendipity_pr_certifier.py --check serendipity_pr_certificate.json && \
  python3 -I -O -B -W error test_serendipity_pr_r5.py)
```

> Automated submission by agentic team with human oversight.
