# RECEIPT — Candidate C Φ₄ Kill Test ($m=6$ rank-2, $R=3$ rank-3)

- **Verdict: SURVIVES** — preregistered kill gate passes.
- **Rank 2, $m=6$ ($q=m^2=36$), exact $\mu(n,2,3)$ for $n=216..222$:**
  - $216:36$ (peak); **$217:32,\ 218:34,\ 219:34,\ 220:35,\ 221:35$** (all $<36$: cliff persists for $r=1..5$);
  - **$222:36$** (break at $r=6=m$; $222=6\cdot37=6\Phi_4(6)$).
- No $q=36$ witness exists for $n=217..221$ (exhaustive canonical sorted-absolute centered triple scan; symmetry reduction validated against exact table $n=2..32$).
- Explicit CRT witness $c=(1,6,36)\bmod 222$: mod $6=(1,0,0)$, mod $37=(1,6,36)=(1,6,-1)$; direct check over all $1\le j<222$ gives $\lambda_\infty=36$.
- **Closed form (proved + tested $m=2..30$):** for all $m\ge2$, $c=(1,m,m^2)\in(\mathbb Z/(m^3+m))^3$ attains $\lambda_\infty=m^2$; with Minkowski identity $(m^2+1)^3-(m(m^2+1))^2=(m^2+1)^2>0$ this gives $\mu(m(m^2+1),2,3)=m^2$ ($m=6:\ 222\to36$). Mod $m^2+1$: $-m(1,m,m^2)\equiv(-m,1,m)$ (CRT lift of rank-1 kernel $(-m,1)$); mod $m$: $(1,0,0)$.
- **Rank 3, $m=2$ (peak $n=16=2^4$, $q=8$), exact $\mu(n,3,4)$:**
  $16:8,\ 17:7,\ \mathbf{18:6},\ 19:7,\ \mathbf{20:8},\ 21:7,\ 22:8,\ 24:8$.
  First break at **$r=m^2=4$ ($n=20=m^2(m^2+1)$)**, not $r=m=2$ ($n=18$ gives $6<8$); $n=22$ is an extra peak, $n=24$ also $8$.
- **General-$R$ CRT lift:** on $n=m^k(m^{R+1-k}+1)$, generator $(1,m,\dots,m^R)$ attains $\lambda_\infty=m^R$ iff $k\ge R-1$ (verified $R=2..6$, $m=2..5$ for $R=2,3$); first success $k=R-1$ gives $r=m^{R-1}$ ($R=2:\ r=m$; $R=3,m=2:\ r=4$).
- **Verifier:** `verify_phi4_killtest.py`, **541 exact checks, ALL PASS**; AST audit: 0 floats, 0 `math`, 0 bare asserts, 0 `float()`.
- **3-mode R4 parity:** `-I -B` | `-I -O -B` | `-I -B -W error`: all RC=0, 0 stderr, byte-identical stdout,
  **SHA-256 `7bcfc03090758eed70623c626bb5e236d4b7b13536b252722c82285f92a58837`**.
