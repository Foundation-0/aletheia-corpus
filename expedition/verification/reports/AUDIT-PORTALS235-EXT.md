# AUDIT-PORTALS235-EXT — Independent Cross-Family Mathematical Verification of Natural Systems Stage-B Portals 2, 3 & 5

- **Report ID:** `AUDIT-PORTALS235-EXT`
- **Date:** 2026-11-25
- **Targets:** `notes/natural_systems_stage_b_2026_11_25/PORTALS_2_3_5_TURING_BELTRAMI_DARBOUX_STAGE_B.md` (`d9a8f690...`) & `notes/natural_systems_stage_b_2026_11_25/verify_portals_2_3_5_exact.py` (`422c0d87...`) (`2/2` files unchanged pre/post, `0` `__pycache__`)
- **External Collaborator Provenance:** Anthropic Claude Code (`claude 2.1.332`, `claude-opus-5-5`, `--effort medium`, session `26fccddf-3ca6-46c2-b0bd-b01bc236743a`, strict read-only `--tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --permission-prompts none`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** — Every mathematical claim in the report reproduces (`44/44 PASS ×3 -I`, receipt `ead0952b...`, plus independent zero-import pure-`Fraction` re-derivation `34/34 PASS` using alternate algorithms), all `7/7` described mutation controls kill cleanly when rebuilt externally, `0` AST float/bare-assert/CRLF/leak violations (`aletheia audit-check` `0` findings under `aletheia-fix-lean-gates-v2`), `0` mathematical errors, and honest `n2_claims = 0` attribution. Non-blocking nits concern unshipped mutation harness script, `-C` handedness invariance, one formula-assigned summary entry, and wording precision.

---

## 1. Integrity and Hygiene

| Item | Result |
|---|---|
| SHA-256 before = after (report `d9a8f690…`, script `422c0d87…`) | **OK, `0` bytes changed** |
| `__pycache__` under `notes/` | **`0`** |
| `/tmp` scratch | removed |
| AST: float literals / `float`, `complex`, `round` calls / `assert` | **`0 / 0 / 0`** |
| CRLF / `/home/` leaks (script and report) | **`0 / 0`** |
| Imports | `fractions`, `hashlib`, `json`, `sys`, `typing`, `__future__` only |
| True-division sites (`11`) | All `11` inspected: every operand is converted to `Fraction` first (`ptrim`, `F(x)` in `inverse`/`nullspace`, `F(1)` in `sp_solve`), so no `int / int -> float` path exists |

## 2. Witness Execution & Audit CLI

- `-I -B`, `-I -O -B`, and `-I -B -W error` all exit `0` with **`44/44 PASS`** and byte-identical stdout (`91bc4b6a…`).
- Receipt digest: `ead0952b39f9afeb63cfee8c62d7c287d47beb0d4f40ec868b49df7065787379` (matches report; independently recomputed from canonical JSON).
- `aletheia audit-check --strict-ancestors --safety-scan --scripts` (`aletheia-fix-lean-gates-v2`) exits `0` with `0` findings (`safety_findings=0`, `ancestor_permission=0`, `path=0`, `symlink=0`, `verified_n2_rows=0`); Markdown report scan also clean. *(Note: sibling `aletheia-fast-mutate` exists locally and was not separately invoked in this single-pass external check.)*

## 3. Independent Pure-`Fraction` Re-Derivation (`34/34 PASS`)

Independently re-derived using distinct algorithms (Gaussian elimination determinant + Lagrange interpolation for characteristic polynomials rather than Faddeev–LeVerrier; exact $\mathbb{Q}$-rank elimination rather than mod-$p$ bounds):

- **Portal 2 (Turing):** Mode factorization holds on $C_3, C_4, C_6, K_5, P_3$. $\delta(\mu) = 10\mu^2 - 60\mu + 175/2$ has roots $5/2$ and $7/2$ with $\delta(3) = -5/2$. $M$ has `0`, `0`, and `1` distinct positive real eigenvalues on $C_4, C_5, C_6$. `O2.1` holds (positive coefficients; Sturm finds no positive eigenvalue on $C_3, C_4, C_6, C_{12}$ across all tested $d$). `O2.2` holds (stable rings $= \{4, 5, 7\}$, $P_3..P_8$ unstable, $P_2$ stable, $\operatorname{charpoly}(P_n) \mid \operatorname{charpoly}(C_{2n})$). `O2.3` holds ($\operatorname{charpoly}(K_n) = x(x-n)^{n-1}$ for $n=3..8$). Rigorous interval-enclosed $\pi$ Taylor bounds verify $\theta \in (104.48^\circ, 138.59^\circ)$ and endpoints $\approx 2.598, 3.446$ round cleanly to **`2.60` and `3.45`**.
- **Portal 3 (Beltrami):** Curl matrix $C$ built independently from $3\times 3$ blocks of $(S_+ - S_-)/2$ satisfies $C^\top = C$, $\operatorname{div}\circ C = 0$, $C\circ \operatorname{grad} = 0$ for $n=3,4$, and $C \equiv 0$ for $n=2$. Exact $\mathbb{Q}$-ranks `52` and `112` minus $\operatorname{grad}$ ranks `26` and `56` yield **`spurious = 0` and `21`**. $P^2 = I$, $PCP = -C$, and $P\circ\operatorname{grad} = \operatorname{grad}\circ R$ hold; unsigned $P'$ still satisfies $P'CP' = -C$ while giving $P'\circ\operatorname{grad} = -\operatorname{grad}\circ R$. For `[C,K]=0`, three Cayley steps preserve $m_0..m_4 = (14179/36, \dots, 121283/144)$ while moving $v$; site-0 $x\leftrightarrow y$ rotation preserves $E$ while shifting $H$ to `-31909/180` (`[C,K]` symmetric nonzero). Under $I + C/4$, $H/E$ strictly increases across 8 steps (first 3 match report).
- **Portal 5 (Darboux):** Cayley $U, V$ orthogonal; $A L_1 = L_2 A$ and $\operatorname{charpoly}(L_1) = (x - 1/7)^2 \operatorname{charpoly}(L_2)$ hold with $c$ not a root of $\operatorname{charpoly}(L_2)$. Eigenvector transport, norm factor, and inverse hold; $\dim\ker A = 2$ and loss equals $\|P_{\ker A} x\|^2 = 1377248837/234518596$ via independent kernel projector. `O5.1` diagonals/kernels match; `O5.2` inertia `(1,2,0)` agrees via $LDL^\top$ pivots, Sturm on $L$, and Sturm on $NL$ while charpolys differ; `O5.3` $|q|^2 = 25/4, h(q) = (15/4, -3, 4)$ is invariant across all 3 Pythagorean fiber phases and shifts off-fiber.

## 4. Mutation Controls (`7/7` Externally Rebuilt & Killed)

Because no standalone mutation runner ships inside `notes/natural_systems_stage_b_2026_11_25/`, all 7 described mutants were independently constructed in memory and executed cleanly against `verify_portals_2_3_5_exact.py`: **7/7 killed (`exit 1`)**:

| Mutant | Checks Failed |
|---|---|
| Equal $D$ | `turing_band_nonempty`, `sign_split`, `band_endpoints`, `block_inertia` |
| Single-term curl sign flip | curl symmetry, $\operatorname{div}\circ C$, $C\circ\operatorname{grad}$, rank |
| Euler step instead of Cayley | moment conservation, noncommuting-skew drift |
| Darboux shift $c + 1/1000$ | intertwining, charpoly identity, eigenvector transport |
| Lapse with `-1/3` entry | `lapse_preserves_inertia` |
| Dropped polar sign in $P$ | `parity_is_polar_vector_reflection` on $n=3, 4$ (confirming `PCP=-C` alone misses sign!) |
| Band endpoint moved to `15/4` | `band_endpoints`, `ring_aliasing` |

## 5. Prose vs Receipts & Nits (`0` Affect Correctness)

Scope is honest: theorems are standard 1-liners or exact finite witnesses; learned-model extrapolations are marked as hypotheses; `SOP-12` candidates remain labeled unregistered; `n2_claims = 0`. Non-blocking nits:
1. Negating the full curl (`C -> -C`) survives `44/44` as an orientation-reversed equivalent mutant (pinning one entry of `curl2` or sign of $m_1$ fixes handedness).
2. `7/7` mutation claim comes from an unshipped harness (recreated externally above).
3. `spurious_kernel[2] = 3*z - 3` (line 697) is assigned by formula rather than computed (`21` is exact since $\operatorname{grad}\equiv 0$ at $n=2$).
4. Minor $\mu \in \{0,1,3,4\}$ probe loop at line 333 is harmlessly redundant with the positive-coefficient certificate.
5. `PORTALS_2_3_5_TURING_BELTRAMI_DARBOUX_STAGE_B.md` states `rank A = m` for Portal 5 (charpoly identity holds for any $A \in \mathbb{Q}^{m\times n}, n \ge m$), and rounds `2.598..3.446` cleanly to `2.60..3.45`.
6. Only `aletheia-fix-lean-gates-v2` was re-invoked in this external pass (not `aletheia-fast-mutate`).
