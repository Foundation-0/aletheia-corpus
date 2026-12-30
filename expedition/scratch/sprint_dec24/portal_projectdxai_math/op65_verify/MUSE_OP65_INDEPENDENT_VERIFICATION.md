# VERDICT: PARTIAL

Paper XL errata (numbering, Hexagon ID): **VERIFIED TRUE** in the live source.
Witness arithmetic under the guessed dictionary `s1 = d_cl`, `phi = Phi_U(S;2r)`: **VERIFIED** (fresh recomputation matches).
Claim that the three witnesses are counterexamples to Paper XXV Open Problem 6.5(1) **as written**: **REFUTED / unsupported** — Paper XXV as written states no such dictionary, so there is no stated proposition for them to refute; no hidden hypothesis excludes them either (they satisfy every stated hypothesis). Under the alternative dictionary `s1 = d_cl + 1` (consistent with `s_eff = s + Delta_s`, `Delta_s >= 1`), all three satisfy the bound, two of them tightly.

Sources read directly (local clone `repo_math/`, HEAD per SOP27 note `606354d`):
- Paper XXV: `repo_math/papers/25_closed_independent_duality_quotient_matroids_and_edmonds_intersection/main.tex` (791 lines) + its `README.md`, plus compiled `main.pdf` via `pdftotext`.
- Paper XL: `repo_math/papers/40_offdiagonal_quotient_matroid_filtrations_and_shell_refutations/main.tex` (613 lines), its `references.bib` and `README.md`.
- Fresh verifier (zero shared code, stdlib only): `op65_verify/verify_op65_independent.py`. No GPU, no Lean, no network used in this verification.

## 1. Exact statement audit (Paper XXV)

Theorem-like environments share one counter (`main.tex:19-27`):

```tex
\newtheorem{theorem}{Theorem}[section]
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{openproblem}[theorem]{Open Problem}
```

Definitions (`main.tex:79-81, 101-117`):

```tex
\label{eq:def_dcl}
\dcl(M) \;:=\; \max\bigl\{|I| : I \subseteq E,\ \rk(I) = |I|,\ \cl_M(I) = I\bigr\}.
```

```tex
Let $S = (w_1, \dots, w_m) \in (K^R \setminus \{0\})^m$ be a loopless indexed vector configuration of rank $R$ over a field $K$. For each integer $k \ge 0$, set
W_{\le k}(S) \;:=\; \operatorname{span}_K\bigl\{c^{(C)} \in \ker(S) : C \text{ is a circuit of } M(S) \text{ with } \rk_S(C) \le k\bigr\} \;\subseteq\; K^m.
b_k^*(S) \;:=\; \rk\bigl(\mathcal{M}_k(S)\bigr) \;=\; \dim_K\bigl(K^m / W_{\le k}(S)\bigr) \;=\; m - \dim_K W_{\le k}(S).
\Phi_U(S; u_0) \;:=\; \sum_{k=1}^{R - 1} \max\bigl(0,\, u_0 - b_k^*(S)\bigr).
```

Conditional hypotheses and conclusion (`main.tex:596, 645-668`): Theorem 6.2 (`thm:zero_div_elim`) assumes abstract naturals with `r_U e_0 <= phi`. Theorem 6.4 (`thm:balanced_master`) assumes Branch A or Branch B inequalities on abstract `(s1, h, d_a, t, phi)` with `r := s1 + a_g`, and concludes:

```tex
\phi \;\ge\; r a_g \;=\; r(r - s_1), \qquad \phi + r(r + s_1) + 2 r^2 \;\ge\; 4 r^2.
```

Paper XXV itself already records the `U_{2,6}` offset failure (`main.tex:640`, Remark 6.3; trailing sentence verbatim):

```tex
For example, on $U_{2,6}$ over $\F_7$ with $r = R = 2, u_0 = 4, L = 1, d_2 = 4, e_0 = 2$, one has $b_1^* = 6$ and $\Phi_U = 0 < 4 = R e_0$, whereas $(R - 2L)_+ e_0 = 0$. Absorbing this $2L e_0$ boundary offset is part of Open Problem~\ref{prob:offdiag_gnz}(1).
```

Open Problem 6.5(1), verbatim (`main.tex:722`, whole item):

```tex
\item \emph{Matroid-to-envelope derivation:} Derive the four conditional filtration hypotheses of Theorems~\ref{thm:zero_div_elim} and~\ref{thm:balanced_master} directly from arbitrary simple $K$-representable matroids $S$ of rank $R \le r$ on $m = 3r + O(1)$ elements, accounting rigorously for the $(R - 2L)_+ e_0$ baseline offset (Remark~\ref{rem:u26_offset}), the exact filtration level indices of $(B_{\mathrm{nom}}, B_{\mathrm{ac}}, B_{\mathrm{clo}}, B_{\mathrm{ed}})$, the regime $R_{\mathrm{all}} < s_1$, and single-edge deletions from $m = 3r + 1$ to $m = 3r$.
```

Steelman / hidden-hypothesis check. Every hypothesis actually stated for 6.5(1) is: simple, `K`-representable, rank `R <= r`, `m = 3r + O(1)`. The surrounding text adds only `R >= 2` (abstract/introduction) and looplessness for the filtration definitions. There is **no connectedness hypothesis** anywhere for this problem (the word "connected" occurs only for bipartite graphs/components in Sections 3 and 5). Crucially, 6.5(1) **never defines a dictionary** from a matroid `S` to `(s1, phi, h, t, ...)`: `s1` in Theorem 6.4 is a free abstract natural, and in 6.5(2) it is a bipartite-graph parameter `s1 = min(r_U, (s_E - s_v)_+)` (`main.tex:723`), not `d_cl`. Elsewhere Paper XXV uses `s_eff := s + Delta_s` with `Delta_s >= 1` (`main.tex:414`: "one has $\rk_S(U) \le \seff := s + \Delta_s$"), which points, if anything, to `s1 = d_cl + 1` or larger, not `s1 = d_cl`. The prior SOP27 report says the same thing in its own terms ("no dictionary D is ever written down"; the bound fails only "if s1 := d_cl"). So the three witnesses cannot be counterexamples to 6.5(1) as written, because as written 6.5(1) asserts no inequality of the form `Phi_U(S;2r) >= r(r - d_cl)`. They are counterexamples only to the additional guessed instantiation D0 (`s1 = d_cl`, `phi = Phi_U`, `R = r`, `m = 3r`).

## 2. Fresh exact verification (R4, three modes, byte-identical)

Script: `op65_verify/verify_op65_independent.py` (stdlib `int`/`itertools`/`json` only; Gaussian elimination over GF(p); exhaustive independent sets, closures, circuits; circuit vectors from 1-dim kernels; zero bare `assert` — `grep assert` returns no matches). Commands run:

```
python3 -I -B verify_op65_independent.py > run1.json
python3 -I -O -B verify_op65_independent.py > run2.json
python3 -I -B -W error verify_op65_independent.py > run3.json
cmp run1.json run2.json && cmp run1.json run3.json   -> BYTE_IDENTICAL
sha256 run1.json = 6cf15aa881632d10680f3768cf1555e0a43bb88b7b05a8cffae5ea14a5795582 (all three modes)
```

Witness statuses (all recomputed from the definitions above; rank-4 points are a candidate supplied as data, every property recomputed):

| Witness | p | m=3r, R=r | simple | d_cl | b*_1..R-1 | Phi_U(2r) | margin s1=d_cl | margin s1=d_cl+1 | circuit components |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| U_{2,6}: (1,t), t=0..5 | 7 | 6, r=R=2 | yes (0 loops, 0 parallel pairs) | 1 | [6] | 0 | -2 | 0 | 1 |
| AG(2,3): (1,x,y) | 3 | 9, r=R=3 | yes | 1 | [9, 3] | 3 | -3 | 0 | 1 |
| rank-4 12 points in F_3^4 (listed in script) | 3 | 12, r=R=4 | yes | 2 | [12, 6, 4] | 6 | -2 | +2 | 1 |

Receipt booleans: `all_simple_rank_m_hypotheses_hold = true`, `all_violate_under_s1_eq_dcl = true`, `all_hold_under_s1_eq_dcl_plus_1 = true`. Sanity identities also hold for each witness: `b_1^* = m` (simple), `b_R^* = R`, `b^*` nonincreasing. These margins agree exactly with the prior SOP27 ledger (-2, -3, -2). Conclusion: no stated hypothesis of 6.5(1) excludes any witness; all three violate `Phi_U >= r(r-s1)` **iff** `s1 := d_cl` is imposed from outside the paper.

## 3. Paper XL errata (live source, verbatim)

(a) Numbering off-by-one — TRUE. Compiled Paper XXV (`pdftotext` of `main.pdf`): "Proposition 6.1", "Theorem 6.2", "Remark 6.3", "Theorem 6.4", "Open Problem 6.5" (Section 6 environments at `main.tex:569, 594, 630, 645, 718` in that order). Paper XL cites them one less:

- `.../40_offdiagonal.../main.tex:50`: "posed the general off-diagonal all-$r$ symbolic closure as Open Problem~6.4(2)"
- `.../main.tex:69`: "while leaving two explicit open problems (\cite[Open Problem~6.4]{barton2026paper25})"
- `.../main.tex:71`: "\item \emph{Open Problem~6.4(1) (Matroid-to-envelope derivation):}"
- `.../main.tex:265`: "(where each selected piece is $\ge r_U a_g$ by~\cite[Theorem~6.3]{barton2026paper25})"
- `.../main.tex:563`: "\item \emph{Matroid-to-envelope derivation (\cite[Open Problem~6.4(1)]{barton2026paper25}):}"

(b) Hexagon ID — TRUE. Paper XL gives `hexagon:2612.10305` at `main.tex:50`, `references.bib:18` (`howpublished = {HexagonMath preprint \texttt{hexagon:2612.10305} (DXRG Paper XXV), ...}`), and `README.md:11`. Paper XXV's own `README.md:6` gives "**Hexagon:** [hexagon:2612.09969](https://hexagonmath.org/abs/2612.09969)", matching the root `README.md:84` and `proof-guide.md:135`. (`2612.10305` is Paper XL's own neighbourhood — its README gives XL as `hexagon:2612.10743` — but it is not Paper XXV's ID anywhere else in the repo.)

## 4. Upstream issue draft and prose gate

Staged (NOT posted): `op65_verify/UPSTREAM_ISSUE_DRAFT.md` — reports the two errata as fixes and the dictionary point as a question, with the witness table and rank-4 points. It contains no em dash, no internal ID, and no local path.

Gate command and result:

```
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict .../op65_verify/UPSTREAM_ISSUE_DRAFT.md
PASS .../UPSTREAM_ISSUE_DRAFT.md
summary: 0 failure(s), 0 warning(s)
```

## 5. Bottom line

- Sendable as-is: the two Paper XL errata (6.5/6.4 numbering; `2612.09969`).
- Not sendable as "counterexamples to Open Problem 6.5(1)": the witnesses refute only the unstated dictionary `s1 = d_cl`. The honest upstream item is a clarification request (already phrased that way in the draft): if `s1 = d_cl` was intended, 6.5(1) needs a sharper form; if `s1 = s_eff >= d_cl+1` was intended, the bound is tight at `U_{2,6}` and `AG(2,3)` (margin 0) and the choice should be stated.
- Nothing was posted to GitHub or any network; no Lean or GPU commands were run; all new files are under `op65_verify/` (`verify_op65_independent.py`, `run1.json`/`run2.json`/`run3.json`, `UPSTREAM_ISSUE_DRAFT.md`, this report).
