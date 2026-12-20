# FINDINGS — Erdős #1157 Exact Three-Edge & Four-Edge Extremal Thresholds

- **Verdict:** `VERIFIED_PASS` (native Lean 4.36.0 kernel + `leanchecker -v` & `--fresh` + `3× R4` exact Python + SOP-27 peel + bonus exact 4-edge family + zero-leak local PR staged).
- **Complementation Bridge:** $P_s(v,w,u) = \operatorname{ex}_{v-w}(v, \mathcal{F}(v-u-1, s; v-w))$.
- **Three-Edge Theorems (`ThreeEdges`, $s=3$):** $12v \ge b(5w - L_3(b,w,u))$ with $L_3 = \lfloor((b-1)(b-2)u+2w)/4\rfloor$ (`bound`; fixed 1 deprecated `if_false -> ite_false` for `-DwarningAsError=true`). For $w=10+15t,\ u=1+t$ ($t\ge 0$): $P=6$ on $[20+35t, 22+35t]$ (`six`), $P=7$ on $[23+35t, 23+38t]$ (`seven`), $P\ge 8$ for $v\ge 24+38t$ (`eightLower`), $P=8$ when $24v<558+963t+9(t\bmod 2)$ (`eight`), $P(24,10,1)\ge 9$ (`jump`). Exact minimum orders: $V_7(t)=23+35t$, $V_8(t)=24+38t$ (both strictly beat arXiv:2410.22607, where global Johnson slack is $1$ and $0$ respectively; transversal family saves $b/24$).
- **SOP-27 Peel (`verified/SOP27_PEEL.md`):**
  - **$V_9(t)$:** $V_9(0)=24$ exact (jump $7 \to \ge 9$); for $t\ge 1$, $V_9^{\text{loc}}(t)=\lceil(186+321t+3(t\bmod 2))/8\rceil$ has fractional slope $321/8=40.125$ (single $b=9$ step needs $v\ge 41$, so period-8 step required) and beats Johnson iff $t\equiv 5\pmod 8$ ($+1$: $225+321k$ vs $224+321k$).
  - **Universal $(s,q)$ Law ($\forall s\ge 3,\ q\ge s$):** With $M=\binom{q-1}{s-2}$, $c=(-\binom{q-1}{s-1})\bmod M$, $f_q=(\binom{q-1}{s-1}+c)/M$, $(f_q+q+1)d \le q(q+1)+d\cdot\lfloor(\binom{d-1}{s-1}+c)/M\rfloor \implies q(q+1)v \ge b((f_q+q+1)w - L_{s,q})$, beating unrounded $(s,q)$ Johnson by $\frac{r}{q(q+1)M}b$.
- **Bonus Lean 4.36.0 Exact Four-Edge Family (`FourEdges`, $s=4$):** $20v \ge b(6w - L_4(b,w,u))$ with $L_4=\lfloor((b-1)(b-2)(b-3)u+12w)/18\rfloor$ (`bound4`, up to $b/30$ saving). For $w=6+20t,\ u=1+t$ ($t\ge 0$): $P_4(9+35t,w,u)=6$ (`six4`, beats 4-edge Johnson slack $+2\ \forall t\ge 0$), $P_4(v,w,u)\ge 7$ for $v\ge 10+35t$ (`seven4Lower`), fixing $V_7^{(4)}(t)=10+35t$, and $P_4(v,w,u)=7$ for $t\ge 1,\ 10+35t\le v\le 8+38t$ (`seven4`).
- **Lean 4.36.0 Receipts:** `lean -DwarningAsError=true` PASS (`7.98s`), `leanchecker -v` PASS (`8.09s`), `leanchecker --fresh` PASS (`2m52.88s`); `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; all 12 theorem axioms $\subseteq [\text{propext}, \text{Classical.choice}, \text{Quot.sound}]$.
- **Python `3× R4` Receipts:** `-I -B`, `-I -O -B`, `-I -B -W error` all PASS; `0` AST `Assert` nodes; 7+4 incidence certificates, $t=0\dots 1000$ arithmetic, explicit constructions, transversal $b/24$ check, and 11 negative controls rejected.
- **Local PR Stage (NOT Pushed):** Repo `/tmp/pr_math0_erdos1157_thresholds`, branch `feat/erdos-1157-exact-three-edge-thresholds`, commit `698a0112bf6d5bce022365b875bb9713ffb2bda1`, author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `0` leak hits, `HEADLINER_ENTRY.json` passes `build_site.check_records` (`[]` errors).
- **SHA-256 Hashes:**
  - `Erdos1157ThreeEdgeThresholds.lean`: `e6949869e8e1c6acac7818940e044ed772c67ae4118d2b843fa4b19de32a49e0`
  - `verify_erdos1157_thresholds.py`: `bf349172a86170820bc07f41a9d3079ff5914269be94b1ee81e81082e040dd0f`
  - `SOP27_PEEL.md`: `333d7d25f2bddc45b77cf8e1eb44e0cb59a8ad51d58fb8cc4f41a4ab126a0516`
  - `PR_BODY.md`: `dc465836c3763a6ec9e95617f281a2a5acd487729e621aff4ffb8135cf4a9027`
  - `HEADLINER_ENTRY.json`: `6f90388ecbafc8a4b8f703ab23f6e609784798ea5a52b0e41ef98a2319970c5a`
  - `studies/erdos-1157-three-edge-thresholds/README.md`: `3c5496a4956c9041bf2eb9c91c101d8fb79a406afec92f945dacda2f66b05a72`
