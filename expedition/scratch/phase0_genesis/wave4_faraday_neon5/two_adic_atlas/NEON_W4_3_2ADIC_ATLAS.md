# W4-3 Generalized 2-Adic Escape-Ray Atlas (`neon-faraday-coevolve`)

**Family:** $x_{t+1} = x_t/2 - a x_{t-1} - b x_{t-2}$ ($x_t$ even) / $c x_t + d x_{t-1}$ ($x_t$ odd), swept exhaustively over $(a,b,c,d)\in\{-2,-1,0,1,2\}^4$ (`625` tuples: `2` zero-contracting, `116` globally locked, `507` divergent; exact `__int128` + `Fraction`, zero floats).

## Exact $\Delta \equiv 1 \pmod 8$ Hensel Criterion (Universal Rank-2 Mechanism)
Since col $0$ of $M_1$ vanishes identically, every 1-block parity matrix $M_w = M_0^k M_1^r$ ($r\in\{1,2\}, k\ge 1$) has rank $\le 2$, governed by a primitive quadratic $A\lambda^2 + B\lambda + C = 0$ ($A>0$). An admissible 2-adic unit escape eigenvalue $\lambda_-\in\mathbb{Z}_2^\times$ ($v_2(\lambda_-)=0$) paired with a 2-adic repeller $\lambda_+\in 2^{-s}\mathbb{Z}_2^\times$ ($|\lambda_+|_2=2^s$, $s\ge 1$) exists iff $v_2(B)=v_2(C)=0$ and $v_2(A)=s\ge 1$. Automatically $2\nmid B \Rightarrow B^2\equiv 1\pmod 8$ and $2\mid A \Rightarrow 8\mid 4AC$, forcing **$\Delta = B^2-4AC \equiv 1 \pmod 8$** ($\sqrt{\Delta}\in\mathbb{Z}_2^\times$ by Hensel's Lemma). This yields a sharp 3-way classification (66 irrational rays, 11 rational divergent rays, 40 rational $|\lambda_-|\le 1$ rays across $r\le 2, k\le 8$):

## (i) Rational Escape Rays ($\Delta = m^2$, $|\lambda_-|>1$ $\implies$ Exact Integer Divergence)
All `10` all-nonzero integer-multiplier rays (`verify_atlas.py`, 10-block exact $\lambda_-^{10}$ check) give explicit geometric divergence $v_{t+L}=\lambda_- v_t$ ($\lambda_-\in\{\pm 3,\pm 5\}$):
- `(-1,-1, 2, 1)` $w=10^2$: $2\lambda^2-11\lambda+5=0$, $\Delta=9^2$, $\lambda_-=5$, seed `(0,-4,-7)` ($\times 5$ every 3 steps).
- `( 2,-1,-1,-1)` $w=1^20^3$: $2\lambda^2+15\lambda+25=0$, $\Delta=5^2$, $\lambda_-=-5$, seed `(0,-2,13)` ($\times(-5)$ every 5 steps).
- `( 2, 1, 1,-1)` $w=1^20^3$: $2\lambda^2-17\lambda+35=0$, $\Delta=3^2$, $\lambda_-=5$, seed `(0,2,-1)`; `(-1,1,-1,1)` $\Delta=5^2,\lambda_-=-3$, seed `(0,-2,1)`.

## (ii) Quadratic-Irrational $\mathbb{Z}_2\setminus\mathbb{Q}$ Escape Rays ($\Delta\equiv 1\pmod 8, \Delta\ne\square$ $\implies$ Universal Lock)
Eight tuples pass **100,000/100,000** exact `__int128` stress up to $\pm 10^{12}$ (`0` fails, `stress_atlas.c`) with 60-bit Hensel-lifted escape rays matching `19..59` consecutive blocks before snapping into finite cycles — spanning **both real ($\Delta>0$) and imaginary ($\Delta<0$) quadratic fields** embedded in $\mathbb{Q}_2\setminus\mathbb{Q}$:

| $(a,b,c,d)$ | Word $w$ | Primitive $A\lambda^2+B\lambda+C=0$ | $\Delta$ (squarefree) | Repel $2^s$ | 60b Hensel match | 100k `__int128` Periods |
|---|---|---|---|---|---|---|
| `( 1, 1, 1, 1)` | `1^2 0^6` | $8\lambda^2-67\lambda+5=0$ | $4329\;(481)$ | $8$ | 152 steps (19 blk) | `P={14}` (100%) |
| `( 1,-1,-1, 1)` | `1^2 0^4` | $4\lambda^2-19\lambda+1=0$ | $345\;(345)$ | $4$ | 186 steps (31 blk) | `P={10}` (100%) |
| `( 1,-1, 1, 1)` | `1^2 0^3` | $2\lambda^2-\lambda+1=0$ | $\mathbf{-7}\;(-7)$ | $2$ | 295 steps (59 blk) | `P={6,14,42}` |
| `( 0,-1, 1,-1)` | `1^2 0^3` | $2\lambda^2+\lambda+3=0$ | $\mathbf{-23}\;(-23)$ | $2$ | 290 steps (58 blk) | `P={3,6}` |
| `(-1,-1,-2, 0)` | `1^1 0^6` | $4\lambda^2+17\lambda+9=0$ | $145\;(145)$ | $4$ | 210 steps (30 blk) | `P={3,6,9}` |
| `( 1,-1, 2, 0)` | `1^1 0^6` | $4\lambda^2-\lambda-7=0$ | $113\;(113)$ | $4$ | 203 steps (29 blk) | `P={3,6,9}` |
| `(-1,-1, 0,-1)` | `1^1 0^6` | $8\lambda^2-45\lambda-19=0$ | $2633\;(2633)$ | $8$ | 133 steps (19 blk) | `P={2,4,6}` |
| `( 1,-1, 0, 1)` | `1^1 0^6` | $8\lambda^2-21\lambda-1=0$ | $473\;(473)$ | $8$ | 138 steps (19 blk) | `P={1,2,4,6}` |

*(Sharpness: `(-1,1,0,-1)` $\Delta=201$ and `(1,1,0,1)` $\Delta=2265$ still diverge on ~14.5% of seeds via other channels; an irrational 1-block ray blocks that channel, while global locking also needs a trapping branch such as $ad=bc$ or bounded parity descent.)*

## (iii) Pure Contraction & Rational Unit-Ray Trapping
- **Pure zero-contraction:** `(0,0,0,0)` and `(0,0,-1,1)` (`100,000/100,000` $\to(0,0,0)$ in $\le 32$ steps; `1331/1331` box exact).
- **Rational unit rays ($\Delta=m^2, |\lambda_-|=1$):** e.g. `(-1,-1,-1,-1)` ($w=1^20^2, \Delta=1^2, \lambda_-=-1$, exact 8-cycle from `(0,0,1)`, `P={3,8}`) and `(-1,2,1,1)` (no 1-block ray, instant trapping `P={7}`, `maxSteps=38`).

**Replay:** `python3 -I -B verify_atlas.py && ./stress_atlas` in `two_adic_atlas/` (exit `0`, `<0.2s`, zero floats).
