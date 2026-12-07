# VERIFY-SQ97-COMMUTATOR — Clean-Room Independent Verification of `Moissanite-Labs/siliquant#97` & `#98`

- **Scope:** Read-only live GitHub verification (`gh api`), CPU-only, `0` GPU touch, `0` GitHub posts/comments/writes, `AUDIT_LOG.md` untouched.
- **Verdict:** **`VERIFIED (WITH 2 PRECISION NOTES FOR REVIEW COMMENT)`** — `@peer-weaver`'s critical `[H_8, D] != 0` basis-mismatch bug (`ANOMALY-1`), all `hHBG128` blowup ratios, `hA16BG128` fidelity gains, and exact `18/79` vs `61/79` provenance gap (`ANOMALY-2`) are **100% independently confirmed** from live upstream code and raw JSONLs, with two small citation/scope precisions noted below so any review comment on `#97`/`#98` is airtight.

---

## 1. Live GitHub Repository & PR Metadata (`CONFIRMED`)

- **Repository:** `Moissanite-Labs/siliquant` (`private: false`, `default_branch: main`).
- **PR `#97`:** `state: open`, `head.ref: exp/gemma-a16-port`, `head.sha: 1f59f3a8fbbb7ed4fc93fd9dc4611a218cc0c54c`, `base.sha: 0a402504fc66a303f32153c30e97ec6bec95454b`, `mergeable: false` (`mergeable_state: dirty`).
- **PR `#98`:** `state: open`, `head.ref: exp/gemma-ball-results-ccf045d`, `head.sha: 00d66bf3ae208ca58478aa6eb691656e8e18c8ee`, `base.sha: 4f1d31a89501f857afa2e66434afe431dedeb99c`, `mergeable: true` (`mergeable_state: clean`).

---

## 2. Verbatim Code & Pure-$\mathbb{Q}$ Commutator Proof (`ANOMALY-1` — `CONFIRMED`)

### 2.1 Verbatim Code Location (Precision Note 1: Exact Line Numbers)
`experiments/model-output-gemma-ball-2026-11-23/run.py` is byte-identical between PR `#97` (`1f59f3a8`) and PR `#98` (`00d66bf3`, SHA-256 `b3a0973424656400218245edc1592e54638edd31596ba6b413cb4ba14310b983`), and the identical bug is already present in runner commit `ccf045d` (`run.py:270–290`, lines `281–283`) that generated PR `#98`'s `hHBG128` rows:
- **`run.py:164–171`:** `H8 = hadamard8()` (symmetric orthogonal $8 \times 8$ Sylvester Hadamard: $H_8^T = H_8$, $H_8^2 = I_8$).
- **`run.py:258–295` (`_group_ball_core`):** applies `work = work * colscale[None, :]` (`L267–268`), quantizes, then divides `Wh64 = Wh64 / colscale[None, :]` (`L292–293`).
- **`run.py:363–385` (`group_ball_round`):** *(Note: exact bug lines are **`L374–376`**, not `L365–370` as cited in the memo.)*
  - `L374`: `W_in = (W64.reshape(-1, 8) @ H8).reshape(rows, cols)` *(rotates FIRST)*
  - `L375`: `Y_rot, bits, shrunk = _group_ball_core(W_in, lattice, n, block_bits, scale_bits, colscale=colscale)` *(scales INSIDE Hadamard space!)*
  - `L376`: `Y64 = (Y_rot.reshape(-1, 8) @ H8).reshape(rows, cols)` *(unrotates LAST)*
- **`run.py:684–688`:** dispatches `hHBG128` via `group_ball_round(W, "E8", n, bbits, sbits, colscale=cs, hadamard=True)`.
- **`test_run.py` (`L64, L77, L371`):** only asserts bit-rate bounds and `imatrix_sha256` plumbing on `hHBG128`; no test asserts column-importance protection when `hadamard=True` and `colscale` is non-uniform.

### 2.2 Algebraic Identity & 3-Line Exact Pure-$\mathbb{Q}$ Witness
Under `run.py:374–376`, quantizing $Z = (W H_8) D$ with lattice residual $E = \hat{Z} - Z$ returns $\hat{W} = (\hat{Z} D^{-1}) H_8 = W + E D^{-1} H_8$, so $\Delta W := \hat{W} - W$ satisfies $E = \Delta W H_8 D$. Because $H_8^T = H_8$ is orthogonal ($\|X H_8\|_F = \|X\|_F$), the quantizer minimizes
$$\|E\|_F^2 = \|\Delta W H_8 D\|_F^2 = \|\Delta W (H_8 D H_8)\|_F^2$$
instead of the true importance-weighted objective $\|\Delta W D\|_F^2 = \|\Delta W D H_8\|_F^2$ achieved by scaling **outside** the Hadamard turn (`(W * colscale) @ H8` $\to$ quantize $\to$ `(Y @ H8) / colscale`).

- **Exact Pure-$\mathbb{Q}$ Witness (`fractions.Fraction`, `D = diag(8, 1, 1, 1, 1, 1, 1, 1)`):**
  1. Commutator $[H_8, D] = H_8 D - D H_8 \neq 0$ (`14/64` nonzero entries); $M := H_8 D H_8 \in \mathbb{Q}^{8 \times 8}$ has **every diagonal entry equal** to $\bar{d} = 15/8$ (completely erasing column `0`'s `8×` weight on the diagonal while injecting $\pm 7/8$ off-diagonal cross-talk).
  2. For a unit lattice error $E = e_1^T$ ($\|E\|_F^2 = 1$), the weight error $\Delta W = E D^{-1} H_8$ has unweighted norm $\|\Delta W\|_F^2 = 1$ and buggy objective $\|\Delta W (H_8 D H_8)\|_F^2 = 1$, yet **true importance-weighted error** $\|\Delta W D\|_F^2 = (8^2 + 7 \cdot 1^2)/8 = 71/8 = 8.875\times$!
  3. Thus unweighted weight MSE stays essentially unchanged while Hessian/KL error blows up whenever activation importance $D$ is skewed across columns.

---

## 3. Independent Re-Parse of All `79` PR `#98` JSONL Rows & `4f1d31a8` Baselines (`CONFIRMED`)

### 3.1 `hHBG128:b560s16` Blowup vs. `hEBG128` (PR `#98` `ccf045d`) & Unweighted `HBG128` (Base `4f1d31a8`)
| Model | Text | `hHBG128` KL ± SE (wdb) | `hEBG128` KL ± SE (wdb) | `hHBG/hEBG` | Unweighted `HBG128` (`4f1d31a8`) | `hHBG/HBG` |
|---|---|---:|---:|---:|---:|---:|
| `gemma-3-4b-it` | `wikitext` | `0.215529 ± 0.006597` (`-18.735`) | `0.060492 ± 0.002623` (`-18.753`) | **`3.5629×`** | `0.100675 ± 0.003861` (`-25.585`) | **`2.1408×`** |
| `gemma-3-4b-it` | `python` | `0.128176 ± 0.011700` (`-18.735`) | `0.026659 ± 0.002246` (`-18.753`) | **`4.8080×`** | `0.041296 ± 0.005152` (`-25.585`) | **`3.1038×`** |
| `gemma-3-12b-it` | `wikitext` | `0.094440 ± 0.002964` (`-20.253`) | `0.031715 ± 0.001078` (`-20.263`) | **`2.9778×`** | `0.049364 ± 0.001764` (`-25.585`) | **`1.9131×`** |
| `gemma-3-12b-it` | `python` | `0.055933 ± 0.005466` (`-20.253`) | `0.019372 ± 0.001694` (`-20.263`) | **`2.8873×`** | `0.028539 ± 0.002591` (`-25.585`) | **`1.9599×`** |

Matched pooled unweighted MSE confirmed (`+0.018 dB` on `4B`, `+0.011 dB` on `12B`) despite `2.89×–4.81×` KL blowup.

### 3.2 `hA16BG128:b560s16` on `4B` & `12B` (Precision Note 2: Scope of `#1`)
- **`gemma-3-12b-it` WikiText:** **`0.029509 ± 0.000925`** (`4.5025 bpw`, `wdb_pooled = -24.548 dB`) — **`#1` across all `ccf045d` PR `#98` rows AND all `<= 4.5 bpw` + `4.81 bpw` stock rows** (beating `hEBG128:b560s16` `0.031715`, `hZBG128:b560s16` `0.037095`, and `file:Q4_K_M-imat@16` `0.048119`). *(Note: base `4f1d31a8` includes `5.0 bpw` `b624s16` rows at `0.019691`/`0.028865`, so qualify `#1` as "`#1` at `4.5 bpw` / across all PR `#98` `ccf045d` rows".)*
- **Unweighted Weight Fidelity Gain vs. `hEBG128:b560s16`:**
  - `4B`: `-24.905` vs `-18.753 dB` = **`+6.152 dB`** cleaner (`ffn_gate`: `-24.799` vs `-18.116 dB`).
  - `12B`: `-24.548` vs `-20.263 dB` = **`+4.285 dB`** cleaner (`ffn_gate`: `-24.725` vs `-19.741 dB`).

### 3.3 Provenance Schema Gap (`ANOMALY-2` — `CONFIRMED`)
PR `#98` body L1, `out/ccf045d/README.md:6`, and `notes/experimenter-m1-ccf045d-2026-11-24.md:18–19, 53` state *"Every row records `backend`/`ngl`/`threads`"*, but independent parsing of all **`79`** JSONL rows in `out/ccf045d/*/results.jsonl` confirms:
- `gemma-3-4b-it-hebg`: `4/10` (`backend`/`threads`), `10/10` (`ngl`)
- `gemma-3-4b-it-stock-matched`: `4/10`, `10/10`
- `gemma-3-12b-it-hebg`: `4/10`, `10/10`
- `gemma-3-12b-it-stock-matched`: `4/10`, `10/10`
- `gemma-4-E4B-it`: `2/36`, `36/36`
- `gemma-4-E4B-it-bridge`: `0/3`, `3/3`
- **Total:** **`18/79`** (`31bbd3c` addendum rows) contain `"backend"` and `"threads"`; **`61/79`** base `ccf045d` rows omit both (`"ngl": 999` is on all **`79/79`** rows).
