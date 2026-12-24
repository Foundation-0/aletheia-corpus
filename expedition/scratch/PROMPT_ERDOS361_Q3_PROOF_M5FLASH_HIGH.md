# Frontier Strike (`vibe/mistral-5-0-flash --thinking high`): Attack Open Question Q3 of `arXiv:2612.28414v1` + SOP-22 Neighbor Excavation of $V_G(\nu; d) = (d-1/2) + B_G(\nu; 1-d)$

## Context (Read First!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/FINDINGS.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/REPORT.md` (and `verify_erdos361_wall.py` as needed), plus `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/REPORT.md`.
We ALREADY proved (and verified across 9,696 exact gates):
1. For EVERY finite abelian group $G$, $\nu \in G$, and $1/2 < d < 1$: $V_G(\nu; d) = (d - 1/2) + B_G(\nu; 1-d)$ exactly via involution $\phi(z) = (1, \nu) - z$ (closing the $d > 1/2$ open wall of yesterday's 105-page `arXiv:2612.28414v1`).
2. For `Q3` (Open Question Q3 of `arXiv:2612.28414v1`): $F_{1/2}(n) = \lceil n/6 \rceil + 1$ holds 100% exact & uncapped for ALL even $32 \le n \le 112$, with exact exception set $\{2, 12, 16, 18, 22, 24, 30\}$.

## Your Mission (Two Frontier Goals — Pure Math + Exact Verification, NO Lean build yet)
### Goal A — Attack & Prove Open Question Q3: $F_{1/2}(n) = \lceil n/6 \rceil + 1$ for ALL even $n \ge 32$!
- Here $F_{1/2}(n)$ is the maximum size of a subset $A \subseteq \{1, 2, \dots, n/2\}$ such that NO nonempty subset of $A$ sums to $n$ (exact definition from `arXiv:2612.28414v1` and Davis Thm 1 `F(N, t)` at $N = n/2, t = n$).
- **Wait — double-check the exact convention!** In `verify_erdos361_wall.py`, $F_{1/2}(32) = 7 = \lceil 32/6 \rceil + 1$: let $m = n/2$. For $n=32, m=16$, the upper interval $\{10, 11, 12, 13, 14, 15, 16\}$ has size $7$, minimum 2-sum $= 21 < 32$, minimum 3-sum $= 33 > 32$, and NO pair sums to $32$ since $16 + 15 = 31 < 32$! More generally, let $k = \lceil n/6 \rceil + 1$: the top interval $I = \{m - k + 1, \dots, m\}$ has 2-sums $\le 2m - 1 = n - 1 < n$, and 3-sums $\ge 3(m - k + 1)$ — check when $3(m - k + 1) > n$! Wait: $3(n/2 - \lceil n/6 \rceil) > n \iff n/2 > 3\lceil n/6 \rceil$ — wait, for $n = 36, m = 18, k = 7$: $I = \{12..18\}$ has $12+12$ no, $12+13+14 = 39 > 36$!
- **CAN WE PROVE THE UPPER BOUND $|A| \le \lceil n/6 \rceil + 1$ FOR ALL EVEN $n \ge 32$?!**
  * Steelman EVERY classical & new weapon:
    1. **Freiman / Alon / Sárközy / Gregory–Alon subset-sum structure** (small elements in $A$ force a long arithmetic progression / dense interval of subset sums $\Sigma(A)$ via Freiman $3k-4$ or Kneser or Alon's 1987 lemma or Davis's exact `F(N, t)` method — inspect how `1337isnot1337`'s `erdos-361-critical` and Davis proved Thm 1 for large $n$ and check WHY Davis left an unstated threshold!).
    2. **Exact Small-Element / Complement Pairing + Exact Finite Case-Split:** Partition $\{1, \dots, m\}$ into the bottom band $A_{\text{lo}} = A \cap [1, \lfloor n/3 \rfloor]$ and top band $A_{\text{hi}} = A \cap (\lfloor n/3 \rfloor, m]$. Notice:
       - If $A_{\text{lo}} = \emptyset$, then $A \subseteq (\lfloor n/3 \rfloor, n/2]$, whose size is ALREADY $n/2 - \lfloor n/3 \rfloor = \lceil n/6 \rceil$!! Wait: $m - \lfloor n/3 \rfloor = \lceil n/6 \rceil$! So ANY $A$ with $|A| \ge \lceil n/6 \rceil + 2$ MUST contain at least 2 elements $\le \lfloor n/3 \rfloor$ (or 1 element $\le \lfloor n/3 \rfloor$ plus almost all of $(\lfloor n/3 \rfloor, m]$)!
       - Wait: if $A$ has elements in $A_{\text{lo}}$, EVERY subset sum $s \in \Sigma(A_{\text{lo}})$ with $s \in [n/2, n-1]$ forbids $n - s \in A$, AND every $s \in \Sigma(A_{\text{lo}})$ with $s < n/2$ pairs up elements $x + y = n - s$ inside $A_{\text{hi}}$!!
       - Push this exact **pigeonhole / pairing + additive-energy / Cauchy–Davenport / exact threshold descent** ALL THE WAY! Can you obtain an **EXPLICIT, ELEMENTARY, COMPLETELY CLOSED PROOF** that works down to an explicit threshold $N_0 \le 112$ (matching our ALREADY-VERIFIED exact uncapped DP for ALL even $32 \le n \le 112$!!)?!
    3. **Honest Law-4 Gate:** If you close $N_0 \le 112$, then COMBINING your analytic proof for all even $n \ge N_0$ with our exact uncapped DP for all even $32 \le n \le 112$ **COMPLETELY SOLVES OPEN QUESTION Q3 OF `arXiv:2612.28414v1`!** If an analytic gap remains between $112$ and $N_0$, state the EXACT minimal $N_0$ achieved and the exact obstruction!

### Goal B — SOP-27 Why-Peel + SOP-22 Neighbor Excavation (`U-1..U-5`) of the $V_G(\nu; d)$ Involution Theorem
1. **Why-Peel to bedrock:** Why does $\phi(z) = (1, \nu) - z$ collapse $V_G(\nu; d)$ completely on $(1/2, 1)$ with ZERO new extremal families, whereas $d \le 1/2$ has the rich 3-family classification of `arXiv:2612.28414v1`?
2. **Neighbor Excavation (`U-1..U-5`):** Test exact-$\mathbb{Q}$ / exact-`int` generalizations:
   - What happens for **non-abelian finite groups $G$** (e.g. $S_3, D_4, Q_8$) when avoiding a target $(1, \nu)$ via ordered/commuting products? Does $\phi(s, g) = (1-s, \nu g^{-1})$ still force the exact same $(d - 1/2)$ reflection law?
   - What happens for **multi-target avoidance** (forbidding TWO targets $\{(1, \nu_1), (1, \nu_2)\}$ or $k$-dimensional box $\mathbb{T}^r \times G$)?
   - What is the exact **discrete-to-continuous defect bound** $|G_{\text{cyl}}(\nu; m) - L \cdot V_G(\nu; d)|$ (is max defect $= O(|G|)$)?

## Verification & Deliverables (In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_q3_proof/`)
1. `verify_q3_and_neighbors.py` — exact `int`/`Fraction` script (ZERO bare `assert`s, ZERO `__pycache__`), verifying EVERY analytic inequality/case-split of your Q3 proof (including any finite bridge up to $N_0$) AND every Goal B neighbor theorem/counterexample. Run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming identical SHA-256 and RC=0.
2. `FINDINGS.md` (**STRICTLY `<=35` lines**): exact Q3 status (`Q3_PROVED_ALL_EVEN_GE_32` vs `Q3_REDUCED_TO_N0=...` with exact $N_0$), exact proof skeleton, Goal B neighbor verdicts, 3x R4 SHA-256, and SHA-256 of `REPORT.md`.
3. `REPORT.md`: full rigorous proof ready for Lean 4 formalization + `Foundation-0/math0` PR (DO NOT push or open any PR).
