# Task: Fast 4-Minute Harvest & Finish — Erdős #361 Q3 Proof + Neighbor Excavation (`vibe/mistral-5-0-flash`)

A prior `--thinking high` strike (`erdos361_q3_proof_m5flash_high.log`, 581 KB) produced `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_q3_proof/{davis_proof.md, explore_q3.py, test_charging.py, explore_reflected.py, test_closing_ineqs.py, bnb_reflected.py}` before hitting the 900s deadline.

## Fast Harvest & Ship (<4 min!)
1. Inspect all 6 files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_q3_proof/` AND extract the assistant reasoning conclusions from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos361_q3_proof_m5flash_high.log` (via a quick Python JSON parser — don't waste turns manually reading 581 KB!).
2. **Consolidate Goal A (Open Question `Q3`: $F_{1/2}(n) = \lceil n/6\rceil + 1$ for even $n \ge 32$):**
   - What did `test_charging.py`, `explore_reflected.py`, `test_closing_ineqs.py`, and `bnb_reflected.py` prove or bound?
   - Can the reflected/charging argument close ALL even $n \ge N_0$ with an explicit $N_0 \le 112$ (or what exact minimal $N_0$ / sharpest partial theorem did it prove)? Keep runtime of any branch-and-bound script **under 15 seconds** so 3x R4 parity runs in <45s!
3. **Complete Goal B (`SOP-22` Neighbor Excavation of $V_G(\nu; d) = (d - 1/2) + B_G(\nu; 1-d)$):**
   - Run exact-`int`/`Fraction` checks in `verify_q3_and_neighbors.py` for:
     (i) Non-abelian finite groups ($S_3, D_4, Q_8$) — does $\phi(s, g) = (1-s, \nu g^{-1})$ still force the $(d-1/2)$ reflection law, or where does non-commutativity break it?
     (ii) Two-target avoidance $\{(1, \nu_1), (1, \nu_2)\}$ on $\mathbb{Z}/m\mathbb{Z}$.
     (iii) Discrete cylinder defect bound $|G_{\text{cyl}}(\nu; m) - L \cdot V_G(\nu; d)|$.
4. **3x R4 Parity on `verify_q3_and_neighbors.py`:** Zero bare `assert`s, exact `int`/`Fraction`, zero `__pycache__`, identical SHA-256 across `-I -B`, `-I -O -B`, `-I -B -W error`, RC=0!
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_q3_proof/FINDINGS.md` (**STRICTLY `<=35` lines**) and `REPORT.md` (with honest Law-4 status `Q3_PROVED_ALL_EVEN_GE_32` vs `Q3_REDUCED_TO_N0=...`, Goal B neighbor verdicts, SOP-27 Why-Peel bedrock, 3x R4 SHA-256, and SHA-256 of `REPORT.md`; DO NOT push or open PRs!).
