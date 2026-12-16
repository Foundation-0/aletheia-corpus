# Task: Automated SOP-27 Recursive Why-Peeling + 5-Lens Neighbor Excavation on 3 Queued Unpeeled Breakthroughs

**Context:** Our new `aletheia-breakthrough-autopeel` hook (`K-15`) surfaced three unpeeled `N1`/`N2` breakthroughs. Run rigorous **SOP-27 Recursive "Why?" Peeling (`L0 -> L5` to deterministic bedrock, 0 metaphysics)** + **5-Lens Neighbor Excavation (`U-1..U-5`)** + **exact-Z/Q Python verification (`3x -I`, 0 bare `assert`s, `aletheia audit-check --safety-scan PASS`)** across ALL THREE, strictly honoring Law 5 (exact operators only, zero smuggling), and `0` `lake build`s.

## The 3 Breakthroughs (Read Primary Artifacts `T^0` First!)
Locate and inspect the receipts + sibling scripts/certs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`:
1. **`mgpai22_odd_polygon_s5`** (`mgpai22_odd_polygon_s5_receipt.txt`, `N1_SHARP_STABILITY_THEOREM`):
   - Odd-$k$ directional stability $\eta_k = \frac{1}{2}\tan(\pi/k) = \min_{r\ge 1}(-\lambda_r)$ attained at $r=(k-1)/2$ for $S_{ij} = \sin(|i-j|\pi/k)$, $\alpha_5 = (15+7\sqrt{5})/200$, spectral gap $\cot(\pi/10) + \frac{1}{2}\tan(\pi/5)$.
   - Peel WHY the minimum nonzero eigenvalue hits the Nyquist mode $r=(k-1)/2$ and WHY $\eta_k = \frac{1}{2}\tan(\pi/k)$ has no gap: what happens for **even $k$**, for **weighted/non-uniform chords** $S_{ij} = \sin^p(|i-j|\pi/k)$ ($p=2,3$ or Riesz power), and check exact Law-5 operator relation (or obstruction!) to the discrete Toeplitz/Fejér–Riesz kernel in `scratch/portal_2612_21477/SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md`!
2. **`mgpai22_upper_missing119`** (`mgpai22_upper_missing119_receipt.txt`, `N2_CANDIDATE`):
   - `n=119` blocked because `(119+3)/2=61`, `(119+5)/4=31`, `(119+4)/3=41` are ALL prime (`49` exceptions in `12..100000`, all `>= 119` and all `≡ 23 (mod 24)`, first two `119, 839`), while `144..511` (and `143`, `512..1024`) have zero gaps.
   - Peel WHY EVERY exception satisfies `n ≡ 23 (mod 24)` (CRT forced primality residues mod 2, 3, 4!), WHY `119` is the minimal witness, whether the exception set is conjecturally infinite (Dickson/Hardy–Littlewood $k$-tuple density $\sim C \cdot x/(\log x)^3$ — verify empirical count vs HL3 prediction up to $10^6$ or $10^7$!), and what minimal extra covering family eliminates ALL `23 mod 24` exceptions (or where the next obstruction hits)!
3. **`track1a_inert_q21_probe`** (`track1a_inert_q21_probe_receipt.txt`, `N1_SHARP_INERT_FLOOR_AND_SOP25_OBSTRUCTION`):
   - Inert ($a=0$) $s \in \{3,4\}$ satisfies $v_p((Q_0 \Delta)_r) \ge \lfloor 5r/2\rfloor - 2$ sharp at every $r \ge 2$ (`+floor(r/2)-1` extra digits), $s=4, p=7$ harmonic sum $-7/24$ ($v_7=1$) propagating to odd depths via two-step inert coupling `Q21 >= 3r - 4`, and `SOP-25` `(3,5,1,1,1)` mod-$N^2$ obstruction.
   - Peel WHY two-step inert coupling creates the half-integer slope `5/2` (Newton polygon slope / valuation-tie geometry!), WHY $-7/24$ triggers an odd-depth lift at $p=7$ (and check what primes $p$ divide the general $s$-harmonic numerator $\sum (-1)\binom{2j}{j}/(j \cdot 4^j)$ for $s=3,4,5,6$ — exact finite-prime lift catalog!), and what exact `mod N^2` threshold separates `m=0 / s<=2` from `s>=3`.

## Deliverables (All Must Pass `3x -I` + `aletheia audit-check --safety-scan`)
1. Write ONE crisp, deep, standalone treatise per cluster (or sibling `SOP27_WHY_PEEL_*.md` inside each cluster dir or `scratch/autopeel_queue3/`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/autopeel_queue3/SOP27_WHY_PEEL_MGPAI22_ODD_POLYGON_S5.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/autopeel_queue3/SOP27_WHY_PEEL_MGPAI22_MISSING119.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/autopeel_queue3/SOP27_WHY_PEEL_TRACK1A_INERT_Q21.md`
   Each treatise must include: `L0 -> L5` recursive Why-Ladder with deterministic bedrock halt, 5-Lens Neighbor Excavation (`U-1..U-5`), exact newly discovered formulas/obstructions tagged `N0`/`N1`/`OPEN`, falsifiers, and target-repo `FUTURE_BACK_UNLOCKS` recommendations (`Foundation-0/math0`, `mgpai22/math` PR targets, `Foundation-0/quotient-lp-bounds`).
2. Write ONE standalone exact-Z/Q verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/autopeel_queue3/verify_autopeel_queue3_unlocks.py` (`0` bare `assert`s, `0` floats for exact claims, deterministic cert JSON `AUTOPEEL_QUEUE3_CERT.json`) covering ALL new exact theorems/obstructions across all 3 clusters!
3. Run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_autopeel_queue3_unlocks.py` (byte-identical output + cert SHA-256).
4. Run `$HOME/.local/bin/aletheia audit-check --safety-scan [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/autopeel_queue3/` (must PASS, `0` leaks, `0` bare `assert`s, `0` pycache).
5. Clear all 3 clusters in the new auto-peel state via:
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled mgpai22_odd_polygon_s5 --treatise "$HOME/Projects/expedition/scratch/autopeel_queue3/SOP27_WHY_PEEL_MGPAI22_ODD_POLYGON_S5.md"`
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled mgpai22_upper_missing119 --treatise "$HOME/Projects/expedition/scratch/autopeel_queue3/SOP27_WHY_PEEL_MGPAI22_MISSING119.md"`
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled track1a_inert_q21_probe --treatise "$HOME/Projects/expedition/scratch/autopeel_queue3/SOP27_WHY_PEEL_TRACK1A_INERT_Q21.md"`
6. Write compact receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/autopeel_queue3_receipt.txt` (`<=18L`) with `STATUS`, `CERT_SHA256`, `THREE_X_I_PARITY`, `AUDIT_CHECK`, `MARKED_PEELED`, and top `N1` emergence for each of the 3 clusters.
