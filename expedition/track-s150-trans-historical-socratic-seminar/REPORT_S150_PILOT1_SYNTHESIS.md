# Track S150 Pilot 1 Independent Synthesis & `EXP-Q37b` (`Track S150b`) Ablation Staging

- **Preregistration Anchors:**
  - `PREREG-W19-AMENDMENT1`: `f84d4514a40d44fdaf8e5253e285b82ab7e1f2c1be6e5848daf9013e101c7128`
  - `PREREG-W19-AMENDMENT2`: `0afbe97519b87aef1f0688debb1b381195c2df7aad770a57d5f066a120761007`
- **Standalone Verifier & R5 Suite:**
  - `verify_s150_pilot1_theorems.py` (`999e1d2d0fbf6b1156246654d46919a0c5a7a041fcd38b5a0c00837ceb4e7c26`)
  - `test_s150_pilot1_r5.py` (`16cf5b5aed9717b46a2a9eace3f5b78cc9805754e0808db4ce608907775415dc`)
- **Independent Synthesis Certificate:** `s150_pilot1_theorems_certificate.json` (`04072a48aee2dbb2ee3818d9632cf52fa14f7badca1b984d40dd0416ed0d1594`)
  - `payload_sha256 = 0eb26dba56323b1ef32f19875e63f12125792589b9e94b504f3f88b4ee2db69c`
  - `certificate_sha256 = 001a78e86f2757201b6c9752163903d931934d35554a4e981d76912f2b11c348`
- **Arithmetic & Policy Regime:** Pure Python 3 stdlib (`int`, `fractions.Fraction`, `math.gcd`, `math.isqrt`), **zero AST floats**, **zero `math.log`**, **zero bare `assert`s**, CPU-only deterministic, zero uncontrolled laptop energy/power claims, zero host-path or private-org leaks.

---

## 1. Live Multi-Architecture Pilot 1 Transcript & DAG Integrity (`3/3 PASS`)

All `6` JSON artifacts under `live_pilot1/` were re-hashed, checked for float-freedom and clean public text, and verified against canonical `transcript_sha256` recomputation:

| Topic & Frontier | Turns | `PASS` / `CEX` | Max DAG Depth | Repairs | Cross-Seat | `Hist -> SEAT-0` | `SEAT-0 -> Hist` | `S150-G2` / `G5` | `transcript_sha256` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`Topic 1` (`continuum`)** | `21` | `16` / `5` | `3` | `5` | `9` | `2` | `3` | **PASS / PASS** | `33895402c91b5328404f46788d37e5fab2db4a251df7069f48cd071a5effcfd9` |
| **`Topic 2` (`aletheion`)** | `21` | `16` / `5` | `3` | `8` | `8` | `2` | `1` | **PASS / PASS** | `a2ef42a15ac872fdc923dab3a8c96565d18767458661baffb2880c5769a6c13b` |
| **`Topic 3` (`cave-expedition`)** | `21` | `19` / `2` | `3` | `7` | `13` | `1` | `7` | **PASS / PASS** | `afff3a9cb98987772e51f30d92036b09f70b128246c4771b9848aef792df7aca` |
| **Total (`Arm A+`)** | **`63`** | **`51` / `12`** | **`3`** | **`20`** | **`30`** | **`5`** | **`11`** | **`3/3` / `3/3`** | All `3/3` canonical matches |

---

## 2. Independent Pure-$\mathbb{Z}/\mathbb{Q}$ Re-Certification of All 3 Emergent Theorems (`N1`)

All three Round-3 Chair syntheses were independently re-derived and re-certified from scratch in `verify_s150_pilot1_theorems.py` (strictly honest **Law-4 `N1`** grade: individual algebraic primitives are classical; the unified cross-signature theorems, counterexample-sharpened obstructions, and joint certificates are the verified seminar synthesis):

1. **`T1` (`Foundation-0/continuum`) — Unified Fricke Discriminant Theorem Across Two Real Forms:**
   - Single polynomial $\kappa(a,b,x,y,z) = 4ab - b x^2 - a y^2 - z^2 + xyz = \mathrm{nrd}(gh - hg)$ with $\mathrm{trd}[g,h] = 2 - \kappa/(ab)$.
   - **Definite Hurwitz/Lipschitz side:** $\kappa = 2D \ge 0$ with $D = \|A_{\mathrm{vec}} \times B_{\mathrm{vec}}\|^2 / 8 \in \mathbb{Z}_{\ge 0}$, explicit $SO(3)$ Frobenius defect $\| [R_P, R_Q] \|_F^2 = 16\delta(1 - \delta/2)$ ($\delta = D/(ab)$), cleared defect $\tilde{F} = 8D(2ab - D)$, parity-transfer law $\tilde{F} \equiv 8D \pmod{16}$, and $SO(3)$ kernel $D \in \{0, 2ab\}$. Certified on odd Hurwitz `D = 1` (`A=(5,3,1,1), B=(13,5,1,1)`, `ab=441`, `F_cleared=7048`, halving the gap constant `2 -> 1`), Lipschitz `D = 2` (`F_cleared=14080`), and $SO(3)$-invisible spin holonomy `(i, j)` (`Re C = -1`, `F_cleared = 0`).
   - **Split CF transpose side:** For reduced $p/q$ with $W = \prod Q(a_i)$, $V = W^T$, $s = \det W = (-1)^L$: $\kappa = -[(p-s')^2 + (q+r)^2](q-r)^2 \le 0$, $\det C = 1$, $\mathrm{tr}\,C = 2 - \kappa$, vanishing iff CF is palindromic (`8/3` `[2,1,2]` $\implies \kappa = 0$; `13/8` $\implies \kappa < 0$), and naive $SL_2$ polynomial overshoots $\mathrm{tr}\,C$ by exact $2(1-s)t^2$ (`5/3`: `trace=43`, `naive_sl2=187`, `overshoot=144`; `355/113`: refutes naive `1154307627`).
2. **`T2` (`Foundation-0/aletheion`) — Joint CRT $\to$ Coprime Single-Cycle Stride $\to$ Exact-$\mathbb{Q}$ TV Valve $\to$ Half-Split Tree Checksum:**
   - Triple exact decider agreement (exhaustive, pairwise-gcd, extended-gcd fold) with $\prod m_i = \mathrm{lcm}(m_i)$ iff pairwise coprime.
   - Coprime stride $\gcd(s \bmod L, L) = 1$ yields a single $L$-cycle; inclusive hysteresis automaton satisfies exact combinatorial bounded-chatter laws $F = R - 1 + [\text{state}_0 \neq \text{init}]$, $F \le H + L_{\mathrm{lo}}$, $F \le 2\min(H, L_{\mathrm{lo}}) + 1$, and $(F-1)(\mathrm{hi}-\mathrm{lo}) \le \mathrm{TV}$ purely in $\mathbb{Q}$ (zero energy claims).
   - Half-split tree checksum (`a + 3*b` over leaves `2*len + label`) certified on all positive witnesses (`root=15, tv=6/1`; non-coprime `timestamp=3, root=13, tv=10/1`; tight rational band `flips=4, root=123, tv=19/3`) and exact refutations (`[6,10]/[3,8]` unsolvable; non-coprime stride `2` over `L=4`).
3. **`T3` (`Foundation-0/cave-expedition`) — Unified Schur–Witt–Fold Theorem:**
   - Exact $\mathbb{Q}$-congruence $P^T M P = A \oplus S$ ($\det M = \det A \cdot \det S$) and fraction-free $\mathbb{Z}$-lift onto $d^2(A \oplus S)$ certified on `[[2,1],[1,1]]`.
   - Canonical shear lies in $GL(\mathbb{Z})$ iff $X = A^{-1}B$ is integral (`A=diag(2,3), B=[[4],[6]], D=[[5]] -> S=[[-15]]`); converse refuted at `A=[[4]], B=[[2]], D=[[1]]` ($S = 0$ integral while $X = 1/2$).
   - $1\times 1$ lower-block drop $M \sim_{\mathbb{Q}} A \oplus D$ iff $s \cdot D$ is a nonzero rational square (or $s = D = 0$): **refutes unconditional block-drop (`B^T adj(A) B = 0`) at `M = [[3,3],[3,4]]`** with explicit rational congruence `Q = [[1,-2],[0,2]]` giving `diag(3, 4)`, while `[[2,1],[1,1]]` ($s \cdot D = 1/2$) is obstructed by square class.
   - `GF(2)` fold defined iff $\det A$ is odd (`A_3` split `det A = 3`, `S = 4/3`, even diagonal preserved; `det A = 2` singular mod 2).
   - Doubled-coordinate mirror billiard has $\gcd(p, q)$ closed curves with unimodular Euclid matrix $U$; refutes single-shear reading (`p | q`) at `(2, 3)` (`1` Eulerian curve, `U = [[-1, 1], [3, -2]]`).

---

## 3. Staged `EXP-Q37b` (`Track S150b`) Matched-Budget Ablation Prompt Pack

- **File:** `dossiers/ablation_s150b_prompts.json` (`SHA-256 = f6f7face08bf4c0be9512348bea4478b564e96bd650ce705841211a61f9132d2`, `ablation_pack_sha256 = 6c4b125a98b88586ec7b6e7398c645ce0a8b120203646e1f24c7a391d9e61465`).
- **Benchmark Topic:** `TOPIC-1-CONTINUUM` (`Foundation-0/continuum`), strictly matched at **`21` turns per arm** across `5` arms (`105` clean model-agnostic prompts, `0` model/vendor/CLI mentions in prompt text):
  1. **`Arm_A_plus`** (`scholars`, `chair=aletheia`, `7` seats × `3` rounds = `21` turns) — **`ALREADY_MEASURED_PILOT1`** (`transcript_sha256 = 33895402...`).
  2. **`Arm_A_minus`** (`scholars`, `chair=none`, `6` seats × `3` rounds + `3` Round-3 synthesis turns = `21` turns) — **`QUEUED_DISPATCH`**.
  3. **`Arm_B_plus`** (`civilizations`, `chair=aletheia`, `7` seats × `3` rounds = `21` turns) — **`QUEUED_DISPATCH`**.
  4. **`Arm_C_plus`** (`operators`, `chair=aletheia`, `7` seats × `3` rounds = `21` turns, label-stripped) — **`QUEUED_DISPATCH`**.
  5. **`Arm_D_single`** (`single`, `chair=none`, `1` seat × `21` iterative turns = `21` turns) — **`QUEUED_DISPATCH`**.

---

## 4. Verification Gates & Artifact SHA-256 Manifest

- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_s150_pilot1_theorems.py --standalone`: bit-identical SHA-256 `04072a48aee2dbb2ee3818d9632cf52fa14f7badca1b984d40dd0416ed0d1594` ×3 (`--check PASS`).
  - `test_s150_pilot1_r5.py`: **`6/6 OK ×3 -I`** (`0.14 s`).
- **`aletheia mutate --max-mutants 0 --add-cwd`:**
  - Default: **`55 / 55 = 100.0%`** (`survived = 0`, `truncated = False`).
  - `--guards require_ok`: **`55 / 55 = 100.0%`** (`survived = 0`, `truncated = False`).
- **Whole-File AST `BoolOp` Mutation Kill Rate:** **`29 / 29 = 100.0%`** (`0` survived).
- **Verified New Deliverable SHA-256s (excluding this report, hashed post-write):**
  - `verify_s150_pilot1_theorems.py`: `999e1d2d0fbf6b1156246654d46919a0c5a7a041fcd38b5a0c00837ceb4e7c26`
  - `test_s150_pilot1_r5.py`: `16cf5b5aed9717b46a2a9eace3f5b78cc9805754e0808db4ce608907775415dc`
  - `s150_pilot1_theorems_certificate.json`: `04072a48aee2dbb2ee3818d9632cf52fa14f7badca1b984d40dd0416ed0d1594`
  - `dossiers/ablation_s150b_prompts.json`: `f6f7face08bf4c0be9512348bea4478b564e96bd650ce705841211a61f9132d2`
