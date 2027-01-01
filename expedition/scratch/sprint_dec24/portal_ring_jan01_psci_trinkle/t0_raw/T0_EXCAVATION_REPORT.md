# T0 Excavation Report — Portals A, B, C

Portal-keeper raw cartography. Stage A only: each author's objects, numbers, and file-level claims, recorded before any novelty verdict. Fetched 2027-01-01 from the live pages, the arXiv HTML, the Zenodo API, and the GitHub API (`isPrivate == false` listings). Extracts live under `t0_raw/portal_a/`, `t0_raw/portal_b/`, `t0_raw/portal_c/`.

Nothing below is a falsification. Where two of the author's own artifacts disagree, both wordings are kept.

---

## Portal A — Jiayi Weng, *Beating Neural Nets with Code*

- Page: https://trinkle23897.github.io/beating-neural-nets/
- Source repo: https://github.com/Trinkle23897/beating-neural-nets (`private: false`, only branch `main`, pushed 2027-01-01T00:16:17Z, 475 stars). English source saved as `portal_a/beating-neural-nets.en.md` (34704 bytes).
- Author identity on GitHub: login `Trinkle23897`, name **Jiayi Weng**, bio “Busy working on ChatGPT training infra”, `public_repos = 32`. The public API returned 32 repos, every one `private: false`. Full TSV: `portal_a/trinkle_public_repos.tsv`.
- Citation the author prints: `@misc{weng2026beating_neural_networks_with_code, author = {Weng, Jiayi}, year = 2026, month = dec}`.
- Disclaimer on the page: personal views, not an employer position, unrelated to any company project.
- Prior linked post: https://trinkle23897.github.io/learning-beyond-gradients/ and repo `Trinkle23897/learning-beyond-gradients` (pushed 2027-01-01, 720 stars).
- Code of the Atari/MuJoCo players is not in the blog repo. It is imported from **EnvPool 1.4.0**, merged PR https://github.com/sail-sg/envpool/pull/462 (`Test all 104 Atari games with rule-based players`, author `Trinkle23897`, head `jiayi/atari-heuristics`, **merged**). Heuristic sources the page points at:
  - `envpool/atari/heuristic.py` at tag `v1.4.0`
  - `envpool/mujoco/gym/heuristic.py` at tag `v1.4.0`

### Author's claim, in his words

Code was the first form of artificial intelligence and will be the last. Six months after writing, in LBG, that he could not imagine an agent writing pure Python, with no neural net, to solve ImageNet, “6.3 Astra” wrote a classifier at **66.0% ImageNet-1K top-1**. His guess: neural nets may be a stepping stone; a first neural AGI could use Heuristic Learning (HL) to build a Heuristic AGI with no neural net. He bets the next model, started from scratch under the same constraints, beats TorchVision ResNet-18 at 69.8% top-1, still with no neural net and no gradient descent, and beats CNNs on other vision tasks. On Go he bets a later HL run beats all three opponents in fewer than 300 iterations, “maybe even a 5000 Elo player.”

### The operator he actually runs

**Heuristic Learning.** The policy is source code. Feedback may come from any intelligence. Each update edits the code. Contrast he draws himself: gradient descent edits weights; HL edits the program.

Runtime contract, same for every MuJoCo task, and the same shape he describes for Atari:

```python
action = policy(obs, step)
```

The policy sees the public observation and the step count. It may keep its own history. It cannot read `env`. It calls no neural network. It spends no token at runtime.

ImageNet closed form he prints:

```python
W = solve(X.T @ X + D, X.T @ Y)   # ridge, one solve for all 1000 classes
scores = x @ W
```

Second look, his pseudocode: for each class `c`, average the score vector of training images with label `c`, mask `c` itself to `−∞`, keep the top 512 other classes. Those 512 scores re-score the top 25 candidates. Then top-5 is taken over all 1000. He dumped the Persian-cat row: first four co-classes were Angora rabbit, Pomeranian, Pekingese, hamster; a cat appears at rank five.

Go: keep MCTS and self-play, remove the net. Move scores are tables of local patterns and decision trees. The value is a fast playout that counts area. Self-play records bump scores when the readout disagrees with the table. External opponents return **one win rate each**. The editor never sees those moves. About **2,000 lines of C++** including MCTS. Learned tables **34.9 MiB**.

### Exact experimental numbers he prints

ImageNet-1K, official validation, no neural net / no pretrained features / no gradient descent at train or test. Both agents chose Fisher vectors (992 patterns, nine scales, one photo → **239,072** numbers) plus ridge. Inference code he attributes to 6.3 is **237 lines of Python**. Selection: two rounds, four fresh sessions each, ranked on **16,000** development images; round two started from round one's winner; winner retrained on the full training set.

| system | top-1 | top-5 | weights MiB | H200 single-image p95 ms |
| --- | ---: | ---: | ---: | ---: |
| AlexNet (TorchVision) | 56.5% | 79.1% | 233.09 | 17.38 |
| HL 6.2 Astra | 59.3% | 79.5% | 62.28 | 21.54 |
| HL 6.3 Astra | **66.0%** | **83.9%** | 62.18 | 20.77 |
| ResNet-18 (TorchVision) | 69.8% | 89.1% | 44.66 | 20.98 |

Same Fisher+ridge code, both sides trained from scratch, vs a CNN:

| task | metric | Fisher+ridge | CNN |
| --- | --- | ---: | ---: |
| Fashion-MNIST | accuracy ↑ | 93.61% | 94.77% |
| Omniglot 20-way one-shot | accuracy ↑ | 90.00% | 93.25% |
| CamVid unseen video | mIoU ↑ | 45.1 | 55.2 |
| NYU Depth V2 | mean per-image RMSE m ↓ | 0.83 | 0.71 |

Atari. EnvPool 1.4.0, all **104** games attempted; the comparison table is **57** games. HL: grayscale, act every 4 frames, **31** starts (`results/atari-openings.csv`), sticky actions off, **108,000** frame cap. He states that opening conditions and preprocessing differ across the LBG / Agent57 / HL columns.

On the 57 games vs his own earlier LBG best-in-batch: **53 wins, 2 ties, 2 losses**.
Vs Agent57 means: **19 wins, 1 tie, 37 losses**.

Selected cells (HL mean is 6.3 Astra):

| game | LBG best | Agent57 mean | HL mean |
| --- | ---: | ---: | ---: |
| Beam Rider | 4,834 | **300,509.80** | 122,030 |
| Breakout | 435 | 790.40 | **864** |
| Enduro | 138 | 2,367.71 | **2,372** |
| Pong | 21 | 20.67 | **21** |
| Q*bert | 29,525 | **580,328.14** | 146,528 |
| Seaquest | 760 | **999,997.63** | 632,103 |
| Space Invaders | 2,270 | 48,680.86 | **70,345** |
| Montezuma’s Revenge | 400 | 9,352.01 | **389,348** |

Same 31 starts, a policy that acts on every raw RGB frame: Montezuma **413,929**.

PR 462 body, his own protocol edge: repeating an action 25% of the time drops the gray Montezuma player’s 400k-frame score (counting rollovers) from **1.43 million** to **15,973**. Earthworld: he withdrew a 26-point player that used a walkthrough; the kept player reaches the time limit with five points. Space Invaders RGB is **4,105** short of a MuZero figure 75,995.47 he cites. Centipede “can vary by machine.”

MuJoCo v5. Each heuristic and a Minari neural policy compared from the **same 256** starts (`results/mujoco-episodes.csv`). By mean return: **7 wins, 1 tie, 3 losses**. The NN column is the published SAC/TQC mean, not a re-run on those 256 seeds. He removed the extra simulator that LBG used; the new policy sees pose and velocity only. HalfCheetah on the original five LBG starts: **14,921** (table mean over 256 is 14,720; LBG mean was 11,837).

| task | NN mean | HL mean |
| --- | ---: | ---: |
| Ant | SAC 5,829 | **6,573** |
| HalfCheetah | TQC **17,634** | 14,720 |
| Hopper | SAC **4,108** | 3,794 |
| Humanoid | TQC **10,370** | 9,717 |
| HumanoidStandup | SAC 391,702 | **393,579** |
| InvertedDoublePendulum | SAC 9,355.980 | **9,359.875** |
| InvertedPendulum | SAC 1,000 | 1,000 |
| Pusher | SAC −24.847 | **−24.747** |
| Reacher | SAC −3.297 | **−3.290** |
| Swimmer | SAC 316.08 | **378.99** |
| Walker2d | SAC 6,956 | **7,406** |

19×19 Go vs Pachi 500, GNU Go 10, KataGo S65M at 1 visit. Direct 6.3 play: **6/32 = 18.75%** vs Pachi, Elo he estimates **~920** (figure caption **923**). HL: 300 iterations, **36,000** self-play games, then the editor is switched off. Held-out **512** games:

| player | Pachi 500 | GNU Go 10 | KataGo S65M (1 visit) |
| --- | ---: | ---: | ---: |
| 6.2 initial | 0/512 | 0/512 | 0/512 |
| 6.2 selected | 80/512 = 15.6% | 81/512 = 15.8% | 3/512 = 0.6% |
| 6.3 initial | 1/512 = 0.2% | 3/512 = 0.6% | 1/512 = 0.2% |
| 6.3 selected | **384/512 = 75.0%** | **279/512 = 54.5%** | **64/512 = 12.5%** |

He rates the selected 6.3 program **~1,290 Elo** across the three, using two Leela Zero versions to anchor the opponents.

CIFAR-100, in the same article and in `cifar100/README.md`. Two different byte regimes:

- No imports, no kernel ridge, no training photos stored: **1,624,148 bytes**, official test **72.07%** (val 72.02%). He places this between ResNet-20 **69.06%** and pre-activation ResNet-164 **75.67%**.
- Version that keeps training photos: **79,925,292 bytes** test (71,921,900 val), test **79.66%**, 1.49 points under Wide ResNet-28-10 + dropout **81.15%** (2016).
- Compact PyTorch scripts that *do* fit kernel ridge at runtime (he separates these from the no-import rule files): 529 B → 66.75% test; 586 B → 69.99%; 634 B → 70.64%; **760 B → 75.54%** (7,554/10,000; val 3,754/5,000); 1,704 B → **81.15%**. Peak VRAM on one H200 from 46 GiB to 135 GiB. `options/lowmem.py` scored 81.01% at 7.05 GiB. Validation split: last 50 of each class in training-file order, reused during search. Test predictions fixed before scoring; later compression kept all 100 class scores per image bit for bit.

Unitree pen spin, Dec 28 update. Input: Unitree’s simulated hand only, no demos, no rewards from `unitreerobotics/unitree_dex5s_pen_spin`. Output: `unitree/365b.py`, **365 bytes**, catch and spin for a minute **89.2%** of the time. Pen 10% thicker, same code **85%**. Feeding an earlier trajectory, a new grip `365b-thick.py` in **1.3 s**, success **90%**.

### Code layout actually in the repo (572 blobs)

`imagenet/` 241 (parallel `6.2/` and `6.3/` trees: `model/`, `training/`, `evaluation/`, `preparation/`), `cifar100/` 123 (including `no-imports/native/*.c` and `*.s`), `four-cv-tasks/` 90, `go/` 38 (`main.cc`, `fit.cc`, `board.h`, `elo.py`, `6.3/selected/solution.h` at 76068 bytes), `prompts/` 21, `unitree/` 10, `results/` 9 CSVs, `verify.py`, `REPRODUCE.md`.

Git tree sizes: many `*.npz` and `go/*/selected/policy.bin` are **130–133 bytes**. The README says weights, prediction arrays, and compressed self-play are Git LFS, and `git lfs pull` is required. `solution.h` and the Python/C sources are ordinary blobs.

`verify.py` and `go/replay.py` are the standard-library checks. The repo excludes third-party datasets, ROMs, and opponent executables.

### Portal A edges sitting in the author's own text

1. Three Atari columns are not a matched protocol. He says so.
2. Sticky-action Montezuma collapses by two orders of magnitude (PR 462).
3. ImageNet HL beats AlexNet and loses to ResNet-18. The four extra vision tasks all lose to the CNN he trained from scratch.
4. Go HL at 1 visit loses to KataGo S65M **87.5%** of held-out games (64/512 wins).
5. CIFAR “no neural net” splits into a pure rule program (72.07% at 1.62 MB) and a separate family of tiny scripts whose training step is kernel ridge in PyTorch (up to 81.15%).
6. Byte counts exclude training data, runtime libraries, and the search code that wrote the scripts.
7. Agent label “6.2 Astra / 6.3 Astra”, max setting. He points at OpenAI model-release notes for the Unitree timing argument (6.3 predates the Unitree open-source drop, so he is not worried about pretraining leakage of that repo).

---

## Portal B — Li, Li, Qi, Sun, arXiv:2612.31314v1

- HTML: https://arxiv.org/html/2612.31314v1
- API: title *An exact solution to the three-dimensional Ising model: the arithmetic construction*, submitted **2026-12-18T18:41:26Z**, primary class hep-th, license CC BY 4.0.
- Authors, as printed: **Jinzheng Li** (IBS CTPU, Daejeon, jinzhengli@ibs.re.kr); **Yuqi Li** (YITP Stony Brook, yuqi.li@stonybrook.edu); **Yidi Qi** (Harvard SEAS, yidi_qi@seas.harvard.edu); **Hao-Yu Sun** (Weinberg Institute, UT Austin, and SpaceX, hkdavidsun@utexas.edu).
- Companion paper in the same repo, different claim: arXiv:**2612.02396v1**, *Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model*, same first author, published **2026-12-01**.
- Linked code, the only GitHub URL in the HTML: https://github.com/DavetheSlayer/3d-ising-formalization-evidence (`private: false`, Lean, pushed 2026-12-21, 29 stars, 2106 blobs, **2077** of them under `3d-ising-lean/`). README saved at `portal_b/ising_repo_README.md`. Coefficient table saved at `portal_b/b_nk_n1_to_34.csv` (1224 data rows, n = 1..34, each n has exactly 2n+1 coefficients). Clean equations: `portal_b/EQUATIONS_VERBATIM.md`.

### Author's claim, in the abstract

An exact solution for the dimensionless pressure of the ferromagnetic nearest-neighbour Ising model on the simple cubic lattice, all T > 0, every real uniform field, including the critical point. In the isotropic case, uniqueness of the polynomials, and a differential-Galois trace for each integer coefficient. From those integers: critical temperature, spontaneous magnetization, and the specific-heat exponent. Main theorems formally verified in Lean 4.

“Exact” is defined in §1 as a convergent series whose every coefficient is a finite formula in the local Boltzmann weights.

### The series

See `EQUATIONS_VERBATIM.md` for the full set. The objects the rest of the ring has to collide are:

- ξ = (1−y)/(4 cosh² h), invariant under (spin, field) reversal.
- Integer polynomials Pal_n of degree 2n.
- Newton sums G_m extracted by a cyclotomic norm of the finite-cube partition function Q_V, exact for side L > 2m.
- Moment transform from G_m to Pal_n, divisibility by (1−y)^n.
- Trace a_{n,k} = (1/(2n+1)) Σ_{ζ^{2n+1}=1} ζ^{−k} Pal_n(ζ).
- Error ≤ sech^{2N+2}(h) / √N, uniform in temperature.
- m_n(y) = 2 ((1−y)/4)^n Pal_n(y), with 0 ≤ m_n ≤ 1/√(n+1), and √(π n) m_n → m_sp.
- T_c from the largest root of a polynomial built from the first N moments, no exponent assumed.
- α only if a one-sided power law c ∼ A_+ τ^{−α} is assumed (Eq. 211). The repo README says both exponent formulas give **no numerical value** for α; they are iterated limits under (8.10).
- Density fixed point ρ = y³ t exp Φ_y(ρ), Φ_y a two-connected Mayer sum.
- Isoperimetric input for differential transcendence: a cube maximizes volume among reversed-spin sets with 6ℓ² boundary bonds.

Displayed polynomials, confirmed by the CSV:

Pal_1 = 1 + y + y²
Pal_2 = 3 + 6y + 9y² + 8y³ + 7y⁴
Pal_3 = 10 + 30y + 60y² + 85y³ + 105y⁴ + 84y⁵ + 64y⁶

G_1 = −y³, G_2 = 7y⁶ − 6y⁵, G_3 = −45y⁷ + 108y⁸ − 64y⁹.

Zero-field low-order expansion they print: ψ = 3K + y³ + 3y⁵ − (7/2)y⁶ + O(y⁷).

### Appendix D numbers (the paper says these are not in the formalization)

Order 34: k_B T_c / J = **4.51151873**, one part per million below Ferrenberg et al. 2018 Monte Carlo **4.51152326(10)**. α ≃ **0.11015** at δ = 0.52; 0.11107 at δ = 0.49; 0.10892 at δ = 0.55. Bootstrap comparison Chang et al. 2025: α = 0.11008708(35) after α = 2 − 3ν. Specific heat vs Feng & Blöte 2010, 50 temperatures, inside quoted errors at **45**, worst relative gap **0.6735%**.

### What the Lean repository actually says it checked

Two papers live in one library.

- Paper I targets: differential transcendence / non-holonomicity (2612.02396). The proof-library header `Ising/PaperI.lean` states `exp_isotropicSeries_not_isDFinite`: the exponential of the isotropic high-temperature pressure series in t = tanh² K satisfies no nonzero linear ODE with polynomial coefficients. The same header says this **does not decide** whether the pressure p itself is D-finite (`IsotropicSeriesNotDFinite`, open).
- Paper II targets: the arithmetic construction (2612.31314). `Bpoly n` is Pal_n. Challenges README: the draft’s (4.35) is this row.

`Challenges/PaperI.lean` and `Challenges/PaperII.lean` each contain **ten `sorry` placeholders**. Those are the comparator specifications. Proofs are a separate library. `verification/comparator-linux-2026-12-20.md`:

- **Accepted, 20 of 20 targets** (10 per paper). Linux, 20 Dec 2026, 22:42–23:13 UTC. Elapsed **1840.78 s**. Peak cgroup memory **40.6 GB**.
- Lean `v4.37.0-rc1` at `0b77e12952ad`, Mathlib `e62b985f6c61653ebb17cb81d85565022fb1103d`.
- Axioms of the replayed proofs: only `propext`, `Classical.choice`, `Quot.sound`.
- Statement build emitted the 20 expected placeholder warnings. Solution build: no warnings.
- Sandbox network only for dependency resolution. Packages built from source.
- **The run did not certify Appendix D, did not check the external 34-order CSV, did not build the entire library, did not run `--paranoid`.** C110 and the last part of C106 assume the power law (8.10).
- Challenges README: identities with `Bpoly` are established **through row 10**. Estimates use an embedded table **through row 32**. **Rows 11–32 are input data.** The ten selected Paper II statements do not rely on those data or on the fitted values.

Acknowledgements in the paper: initial exploration, literature synthesis, proofs, experiments, and drafting used OpenAI **GPT-6.2 Astra** and **GPT-6-pro** under the authors’ direction. “GPT-6-pro contributed the principal derivations.” Lean 4 formalization used **MerLean** (Zhu et al. 2026), which “extracted the statements from the LaTeX source and proved them.” Authors take responsibility for all mathematical claims. Skills and workflows “will be made publicly available” (future tense on the page).

Theorem labels that appear in the HTML (counts are cross-references, not the number of proofs): Theorem 3.1, 3.2, Lemma 3.3, Proposition 3.4, Theorems 4.1–4.5, Lemmas 5.1–5.2, Theorem 5.3, Theorems 6.1–6.6, Corollary 6.7, Theorem 6.8, Proposition 7.1, Corollary 7.2, Theorems 8.1–8.2. The paper’s formal-verification paragraph says one file contains every theorem of §§3–8 and that every statement in it is proved. The linked repository’s own limit paragraph says the accepted verdict is 20 selected statements with their hypotheses.

### Portal B edges

1. Prose scope (“every theorem of §§3–8, all proved, one file, Mathlib only”) and repo scope (20 selected targets, 10 sorrys per challenge file as specs, rows 11–32 supplied as data, Appendix D and the n≤34 CSV unchecked) are both in the author's public artifacts.
2. The numerical Tc and α are series-analysis outputs at order 34. The theorem that locates Tc is a limit of running minima. The repo says the α formulas emit no numeral.
3. Isotropic zero-field D-finiteness in tanh K is left open in §9 and in the Paper I header, while exp(p) is claimed not D-finite, and the pressure in the field at fixed transcendental y is claimed differentially transcendental.
4. Code owner on GitHub is `DavetheSlayer`, not one of the four author names on the PDF.
5. Appendix A Table 1 in the HTML conversion is column-scrambled (weights and Q_j sit in shifted cells). Equations (238)–(240) are the readable objects, and they match the CSV.

---

## Portal C — Hernandez / Studer: PSCI, Poincaré spectral gap, Zenodo 25851596

Law-1 table: `portal_c/law1/ENUMERATION.md`. Five public repos, all `private: false`, all **main only**, no open PRs, no releases, no tags. One open issue (`SolfeggioMindReader` #1, a build question).

### C1. `contanpe/PSCI` — the author's own framing

README, verbatim posture: “It mathematically works as a theory of everything observable” and “an extension of classical physics and a variant of extended electromagnetics.” Signed **P.S Hernandez**. Then an edit: made public **Jan 1 2027**, “Heavily censored.” “Only equations are there. Don't track this. This is stuff I did years ago and some of it is right and some of it is wrong.” Incomplete ideas “live in my head” and in unuploaded files. “Don't ask about them.”

`Theory Paper.md` (saved, 54863 chars, 890 lines) is a working notebook, not a closed derivation. The author marks “EDITED UP TO HERE JULY 10TH 2025”, “EDITED JANUARY 2026: CENSORED. NOT DONE, NOT VERIFIED.”, “HEAVY WIP”, “CONSTANNT IS OFF - REDO WITH TOPOLOGY”, “PSCI theory provides the following constants derived from first principles: IT CANNOT. WIP”, and dozens of `CENSORED` holes. Header TODOs include “I dont agree with energy wave theory anymore” and “robert edward grant”.

Objects he does write down:

- Axiom 1: ψ₀ ≝ (1, 0⃗, ∂∞). Corollary he states: ψ₀ ∈ ℵ₁.
- Axiom 2: lim_{ε→0} N(z₀+ε) · f(ε) = π, with Mandelbrot examples (the (−0.75, ε) product → π, and the cusp (0.25+ε, 0) with √ε).
- Time: T ≝ ∇ψ₀. Experience: ∂T ↦ ψ₀/πⁿ.
- Division tower: ψₙ = ψ₀ / πⁿ, and Σ_{i=1}^{π} ψ_{n+1}^{(i)} = ψₙ.
- φ = (√5+1)/2, and a projective split he writes as φ = (√5 / 2) + (1 / 2). He also prints √5/2 ≈ 1.11803… as “phi’s non polar numerical identity”.
- Metric sketch: g_{μν} = diag(−τ², φ², φ², φ²), “Time’s irreversibility enforced by Φ ≠ e”.
- Energy along an axis: E ∝ φ^{⌊t/τ⌋}.
- Golden spiral: r = e^{θ · ln φ / 2π}, θ = 137.5° · n.
- Plenum: Δ ≝ e^{iφ} · ∂κ/∂t = k(n) · τ^{−1} ln φ. He says the angle matches icosahedral/dodecahedral symmetry and links Mathieu group M₂₄ (Project Euclid, Comm. Math. Phys. 129).
- τ^{−1} ≈ 1.4, “CENSORED”, also “dont know exactly what version of 7.14 it is”, called negentropy.
- Karmic operator: κ(n) = ∮ ψ₀ · e^{−n/τ} · φⁿ dn.
- Memory(t) = ∫ κ(n) · φⁿ dn.
- dκ/dt = τ^{−1} ln φ · ψ₀.
- Self-referential integral, pre-fix: ψ(t) = ∫₀^∞ [ψ₀ · e^{−t′/τ} · φ^{t′} · e^{iφ(t−t′)}] dt′.
- Fix dated 18122026: exponent must be φ^{t′/τ}, not φ^{t′}. Then the one-level Laplace form

  ψ̃_(1-level)(s) = ψ₀ / [(s + μ₀)(s − i ω_φ)],  μ₀ ≡ (1 − ln φ)/τ ≈ 0.5188/τ > 0.

- Standing wave plus pulse: ψ(x,t) = A sin(kx) e^{iφ t} + τ^{−1} ln φ · δ(t − nτ).
- Clock with Grünwald–Letnikov weights c_n^{(γ)} = (−1)^n C(−γ, n):

  Ψ_clock(t) = K_PSCI^q τ^γ Σ_n (−1)^n C(−γ, n) e^{−(μ − i ω_φ) n τ} δ(t − τ₀ − nτ) + η_sw(t−τ₀) Θ(t−τ₀)

  Laplace: Ψ̃_clock(s) = K_PSCI^q (τ / (1 − e^{−τ(s+μ−iω_φ)}))^γ e^{−τ₀ s} + η̃_sw(s) e^{−τ₀ s}.

  Ultra-fast clock τ → 0⁺: Ψ̃_PSCI(s) = K_PSCI^q (s + μ − i ω_φ)^{−q β/2} e^{−τ₀ s} + …
  He then strips the static carrier, sets μ → 0, and writes the zero-ground operator (K_PSCI s^{−β/2})^q = K_PSCI^q s^{−γ}, with frequency response K_PSCI^q ω^{−γ} e^{−i γ π/2}.

- Wavelength of negentropy: λ = 2π / (τ^{−1} ln φ). Numerical fragment: “9.3… × 10^{−19} m” after a “10^14” unit fix he flags as unfinished.
- Planck reconstructions he asserts, with the derivations censored: h ≈ 6.626 × 10^{−34} J·s; ℏ = h/(2π) ≈ 1.054 × 10^{−34}; φ²/e ≈ 0.963120880749 he calls “the elliptic integral”; Planck charge 1.865268360064 × 10^{−18}; ℓ_p = τ/η with η = (φ^5 e π)/3 ≈ 44.72 (one line says 44.6459); m_p = h / (ℓ_p · τ^{−1}) ≈ 2.176 × 10^{−8} kg, also written as the long product 403.4287935 · π · e · 1.400013584 × 10^{34}.
- Electron, “USING ENERGYWAVETHEORY FOR NOW”: K_e = 10 wave centers. mass ≈ φ^{−10} · 2.176×10^{−8} · 10 ≈ 9.109×10^{−31} kg. Compton wavelength λ_e = 10 k · ℓ_p · φ^{106} ≈ 2.426 × 10^{−12} m. He says the product cancels the power of φ and yields c, then writes “IT CANNOT. WIP”.
- Mass law: m = K · m_p · φ^{−n}. He rejects “mass is energy” and rejects a constant c (“C IS A VARIABLE”).
- `Self Referential Order equation.md` is the short ancestor: O(t) = ∫₀^∞ Novelty(t′) e^{i φ (t−t′)} dt′ with φ = 1.61803398874989.

Nested URLs inside Theory Paper.md: thirteen `github.com/user-attachments` images (several `![image](` targets are truncated mid-URL), Project Euclid M₂₄, and two YouTube links (`WQiTgYVyUdg`, `Clu2-GJombA`). No arXiv, no Zenodo, no Lean link inside the theory file.

Other PSCI files are notes (aether lattice, dodecahedron, torsion, “universal code of 1 to 12”, an `.odt` titled *The Fourth Law of Consciousness*). No program that evaluates the integrals is in the repo.

### C2. `contanpe/poincare-ecog` and Zenodo 25851596

Zenodo title: *Primes and Finite-Horizon Spectral Ball Certification: Their Geometric Structure, Weil Positivity & the Riemann Hypothesis, Certified Bounds, and Engineering Applications.* Authors Hernandez S, P and Studer, Cole. Published 2026-12-31. One PDF, md5 `cbb7d8d1b8b14ff473800acdc5f51228`. The tex of that PDF is in the repo and is saved as `portal_c/poincare/Method2_Spectral_Ball_Paper.tex` (110758 bytes, 35 displayed equations).

Abstract claim, both on Zenodo and in the tex: a fractional Laplace divisor wave whose output is a power-law pulse. Periodic divisor combs through it define **Method 2**, a phase resonator Φ(n). Regular-polygon cancellation makes primes the zero points. At γ = 1/2 it extracts prime-orbit weights. Those weights go into **Weil’s 1952 quadratic form**. Two milestones: **88 Lean 4 theorems, 0 `sorry`**, and a **0-alarm 220-digit** directed-rounding sweep certifying finite-horizon positivity up to L = 1.35–1.50 and rejecting synthetic off-line spectra. The open problem, in their words: uniform-in-L positivity as L → ∞, “equivalent to RH in this framework.” They call the archive “substantial partial formal/numerical support of spectral primes, **not a proof of RH to infinity**.”

The tex introduction states the driving object and its provenance:

divisor wave dw(s) = (K/s)^γ = K^γ s^{−γ}, factorized from a causal Grünwald–Letnikov pulse comb.

It then says the earlier unfactorized source equations are in `contanpe/PSCI` `Theory Paper.md`, and it prints them with dates:

- `eq:sr_2025jan24` O(t) = ∫ Novelty(t′) e^{iφ(t−t′)} dt′   (the Self-Referential Order file)
- `eq:sr_2025jan26` ψ(t) = ∫ κ(t′) e^{iφ(t−t′)} sinc(π(t−t′)/τ) dt′
- `eq:sr_2025feb20` the Theory Paper integral with φ^{t′}
- `eq:sr_2026fix` and `eq:step0_laplace` the one-pole-pair filter ψ₀ / [(s+μ₀)(s − i ω_φ)], μ₀ = (1 − ln φ)/τ
- `eq:step1_*` the geometric comb Kτ / (1 − e^{−τ z}) and the stars-and-bars multiplicities c_n^{(m)} = C(n+m−1, n) = (−1)^n C(−m, n)

So the spectral paper, in the author's own tex, is a factorization of the PSCI clock, not a separate invention. Zenodo v5 says the same: derivation “from the original unfactorized expression and its logical origin from private work.” Anterior private notes are dated **2023** in the tex and “not counted as the first appearance.”

Weil side, as the tex states it: for f ∈ C_c^∞((−L, L)), Weil’s explicit formula on g = f ∗ f̃. Parity split f = f_e + f_o. Poles of ξ at 0 and 1 contribute ∫_{−2L}^{2L} 2 cosh(t/2) g(t) dt. Gap ratio Z_L ≡ λ_0^{even}(L) / κ(L). Their equivalence sentence: uniform-in-L positivity W(L) ⪰ 0 for all L > 0 is RH inside this framework, and then every non-trivial pole of G_inv(s) = 1/ζ(s) lies on Re(s) = 1/2. They also write the contrapositive geometry: off-line zeros would flare the inverse-filter error faster than √x.

### Three receipts in the same repo, three different scopes

**Lean receipt** `genesis_riemann_lean4_receipt.json` (2026-12-29T04:38:19Z):

- schema `genesis_lean4_verification_receipt_v1`, evidence class `LEAN4_KERNEL_AXIOM_AUDITED`
- Lean **4.33.1**, Lake 5.0.0, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
- **10 modules, 88 theorems, 3657 lines, 187860 bytes, sorry_count 0, compiler_errors 0, compiler_warnings 0, lake_jobs 3158**
- allowed axioms exactly `[propext, Classical.choice, Quot.sound]`, axiom-audit sha256 `7b35b65c97b3020d11e5847723067532e6fed0652ba151c451c6496c25a0451c`
- Module theorem names are algebraic / operator-theoretic, not a proof of RH. Examples: `method2_eq_zero_iff_prime`, `kalmarF_not_multiplicative`, `reflected_poisson_euler_commutator_eq_zero`, `stage2_zero_prime_poincare_gap`, `tailF_concrete_0085_gt`, `stage2_concrete_poincare_gap_0085`, `rump_spd_perturbation_cert`, `lehmann_temple_eigenvalue_lower_bound`.
- Concrete constant they certify in Lean: F(0.085) > 5.3722 > c₀ ≈ 5.3721834, hence Z_L > 1 on L²((−L, L)) for all 0 < L ≤ 0.085.
- `honesty_scope` text: 88 theorems support the program, “proving Z_L ≥ 1 uniformly for all L → ∞ remains open”, and that open problem is “distinct from the Nov 20, 2026 Alpöge–Claude Lean proof of GRH”.

**MPFR sweep receipt** `arip_130d_sweep_receipt.json` (session `arip130d_20261229T202800Z`):

- evidence class `MPFR_DIRECTED_ROUNDING_BALL_VERIFICATION`
- profile `exhaustive`, cert_digits **130**, work_digits **220**, extend_L true, suites 0–5
- **elapsed_sec: 0.024**
- total_cases **405**, total_balls_audited **5005**, alarm_count **0**, degeneration_free true
- min_certified_abs_digits **2.29**, min_certified_rel_digits **−0.98**
- worst_back_res 3.997450e−232, worst_rump_theta_inv 1.010059e−174, worst_pde_W_sub_rel 1.354589e−174, worst_def_id_err 5.055103e−174, worst_fact_err 9.598060e−239
- sign W vs S: 345/345
- host: Windows-11-10.0.26300, Intel64 Family 6 Model 198, Python 3.13.17, mpmath 1.3.0
- `honest_scope` inside this same JSON: `lean4_theorems_verified_unconditionally: 13`; `analytical_sections_1_1_to_2_13_proved: false`; `L_to_infinity_status: OPEN (equivalent to RH)`; `zeta_and_chi5_strictly_separated: true`; permanent quarantines of §§2.1–2.6, 2.8, 2.9, 2.11; revivable scopes §§2.7, 2.10, 2.12; VCU118 role “hardware rulebook guardrail audit only”.

Executive summary (Dec 28–29, 2026) states the numerical certificates the JSONL is supposed to hold:

- Step 1 `CF_SPD = True` on **20/20** parity cases, L ∈ [0.40, 1.50]. At L = 1.50: W1 = 56, D = 72, N_leg = 207, r_sub = 24, m_perp,lo = 2.170 > 0.01, prime powers up to e^{3.0} ≈ 20.09, p ≤ 19.
- Step 2 matched (r_s1 = r_s2, τ_s1 = τ_s2) ground-state positivity on **12/12** parity cases for L ∈ {0.40, 0.50, 0.65, 0.75, 0.90, 1.00}. The L = 1.00 enclosures they print: even **[+3.45e−30, +5.90e−30]**, odd **[+2.15e−27, +1.46e−26]**.
- Nine numbered bugfixes. The one they mark major: Markov MVT Legendre evaluator cut `xc_diff` by **210–232 orders** (from 1e−16..∞ down to 1e−217..1e−235). Clean Beurling parity balls lifted from 98.5–103.6 digits to **245.6–251.2** digits by +80 working digits when γ₀ ≠ 0. Full-space Lehmann pencil had been called with (B_M, A_M) inverted; the patch certifies B_M ≻ 0 and a Rump SPD condition on the optimal subspace.

**S2 guardrail receipt** (2026-12-28T20:03:42Z): evidence class `hardware_measured`. Board “AMD VCU118 Rev 2.0 (xcvu9p-flga2104-2L-e)”, core_clk_mhz 225.45, die_temp_c 41.07, pmbus ~17.85 W. Five BFS traces, each `phase3_core_untouched: true`, silicon time ~0.48–0.51 μs, host RTT 59–288 μs. README’s “4,210 / 4,210 K3 SAT checks” is scoped, in the sweep receipt, as a hardware rulebook audit.

**Track B probe** `phase5_trackB_frontier_probe.json`, the obstruction they want left open:

Exact D_PE^{(≤P)}[θ̃] = 0 needs full primorial support L ≥ θ(P)/2, and 2^{π(P)} terms. Printed pairs (P, L_required): (2, 0.3466), (3, 0.8959), (5, 1.7006), (7, 2.6736), (11, 3.8725), (13, 5.155), (17, 6.5716), (19, 8.0438), (23, 9.6115), (29, 11.2952), (31, 13.0122).

Truncation: M_L Z_L is exact for n ≤ e^{2L} inside [−L, L] (they say this is proved in `Stage4BostConnesLyapunov.lean`) and leaks into the exterior wake n ∈ (e^{2L}, e^{4L}]. The L¹-half spillover column is the same at each L across P = 5, 7, 11: L=0.5 → 0.5; L=0.8 → 1.792; L=1.0 → 4.560; L=1.25 → 6.725; L=1.5 → 12.711; L=2.0 → 32.422. Exterior-wake leak ratios at L=1.5: P=5 → 0.135, P=7 → 0.742, P=11 → 2.110. At P=5, L=2.0 the leak ratio is 0 (0 dropped primorial terms). `exact_full_D_PE_defect` is the string `"0.0"` for these three P.

Four-corner block in the same JSON:

| corner | Euler mult. | Poisson reflection | Δ_mult_6 | D_PE | status string |
| --- | --- | --- | --- | --- | --- |
| TRUE_zeta | true | true | 0 | 0 | “PROVED (Alpoge-Claude Lean4 Nov 2026) / OPEN in purely spectral Weil-Poincare framework” |
| Dirichlet_L_chi5 | true | true | 0 | 0 | same string |
| Authentic_f_DH | false | true | 1.080700903149283 | NONZERO, breaks Euler at n=4,6,9,… | “Re(rho)>1 zeros exist” |
| Clean_Beurling | true | false | 0 | NONZERO | “Re(rho)=0.65 zeros exist” |

The cited automorphic paper exists as a separate arXiv record: **2612.09198v1**, title *The Alpöge-Claude proof of the Riemann hypothesis*, author **William D. Banks**, published 2026-12-05. Recorded here only as the bibliographic object their JSON names. Their executive summary describes that route as automorphic theta-lift chains of length m ≍ √x on definite unitary groups over CM fields, plus Katz/Lubin–Tate supersingular p-adic divisibility, Artin–Whaples, and Landau’s one-sided criterion, and contrasts it with a Connes–Meyer / Masullo–Conrad style real-space Weil form.

### Portal C edges

1. PSCI README says some of the public equations are wrong, and the theory file is full of censored gaps and a dated exponent bug (φ^{t′} vs φ^{t′/τ}) that the spectral tex then treats as the object being factorized.
2. Three positivity claims sit side by side: Lean Z_L > 1 for L ≤ 0.085; MPFR μ₀ > 0 through L = 1.00 with the L = 1.00 even window at a few times 10^{−30}; uniform L → ∞ left open and called RH.
3. The sweep receipt’s `honest_scope.lean4_theorems_verified_unconditionally` is **13**, while the Lean receipt’s `summary.total_theorems` is **88**, while the README says 88/88. Same repo, three sentences.
4. `min_certified_rel_digits = −0.98` coexists with `alarm_count = 0`. `elapsed_sec = 0.024` coexists with `profile: exhaustive` and `work_digits: 220` on 5005 balls.
5. Zenodo `codeRepository` is `mariobro-3/poincare-ecog-handoff-2026`, which resolves to `mariobro-3/poincare-ecog`. The description body points at `contanpe/poincare-ecog`. `papers/README.md` points at `mariobro-3/poincare-ecog` and says **240 digits**, and prints DOIs `10.5281/zenodo.2576691` and `10.5281/zenodo.25766912`. The record in the assignment is `25851596`, parent `25760921`. Four identifiers, one PDF hash.
6. Zenodo description HTML still contains the chat wrapper `ds-markdown ds-assistant-message-main-content`.
7. `papers/` also holds Geometric Genesis PDFs (structured vacuum, ℏ, GRIN cones, local-c, “originally formulated March 4, 2026”) and a core-mantle note. Those are linked from the same user and were not given a separate numerical receipt in this pass.
8. SolfeggioMindReader is a microphone Hz display. Its README marks the endocrine reading as entertainment. It is part of the public repo set and is not an input to the Lean theorems.

---

## Raw cross-portal facts (shared objects the authors already wrote, not analogies)

1. **C cites C.** `Method2_Spectral_Ball_Paper.tex` opens by quoting `PSCI/Theory Paper.md` and the 2025 self-referential integrals, then factorizes the clock comb into dw(s) = K^γ s^{−γ}. The zero-ground operator in the theory file, K^q s^{−γ}, is the same monomial the spectral abstract calls the divisor wave. Zenodo v5 says this derivation was added from “private work.”
2. **B and C both ship a Lean 4 archive whose audited axioms are exactly `{propext, Classical.choice, Quot.sound}`, and both leave an infinite-limit statement open in the author's voice.** B: isotropic zero-field D-finiteness in tanh K (§9 and Paper I header), while claiming a convergent pressure series at every finite order with an explicit trace. C: Z_L ≥ 1 for all L, identified by them with RH via Weil 1952, while claiming Z_L > 1 for L ≤ 0.085 in Lean and μ₀ > 0 on a finite L-grid in MPFR.
3. **B’s integer row and C’s primorial cutoff are both finite-exact / infinite-open.** Pal_n is claimed exact for each n from a cube of side L > 2n (or from one integer Pal_n(2^{9n})). D_PE is claimed exact once L ≥ θ(P)/2 and the primorial is complete, and leaking when the window stops at e^{2L}. The certified spectral window L ≤ 1.50 sits below the printed L_required for every prime P ≥ 5 (L_required(5) = 1.7006).
4. **A’s runtime object is a program with a closed linear solve or a table, edited offline by an agent.** ImageNet: one ridge solve, then a 512-class co-score correction. Go: pattern tables updated from self-play, external score is a win rate only. No shared equation with B or C is written by Weng. The shared engineering surface is only this: a search over discrete symbolic objects (programs, integer coefficient rows, Lean statements) whose accepted artifact is then checked by a separate verifier (`verify.py`, the Linux comparator, `axiom_audit_88.txt`).

---

## File index

| path | what it is |
| --- | --- |
| `t0_raw/portal_a/beating-neural-nets.en.md` | author English source |
| `t0_raw/portal_a/README.md` | repo README |
| `t0_raw/portal_a/trinkle_public_repos.tsv` | 32 public repos, all `private=false` |
| `t0_raw/portal_b/EQUATIONS_VERBATIM.md` | pressure series, trace, moments, T_c, Appendix D numerals |
| `t0_raw/portal_b/b_nk_n1_to_34.csv` | a_{n,k} for n=1..34, 1224 rows, degree 2n |
| `t0_raw/portal_b/ising_repo_README.md` | Lean repo scope in the maintainer’s words |
| `t0_raw/portal_b/Challenges_README.md` | ten sorrys per paper, rows 11–32 are input data |
| `t0_raw/portal_b/PaperI_root.lean` | exp(p) not D-finite; p itself open |
| `t0_raw/portal_c/psci/Theory_Paper.md` | full PSCI notebook |
| `t0_raw/portal_c/psci/Self_Referential_Order_equation.md` | O(t) integral |
| `t0_raw/portal_c/poincare/Method2_Spectral_Ball_Paper.tex` | full spectral manuscript, PSCI prelude included |
| `t0_raw/portal_c/poincare/EXECUTIVE_SUMMARY.md` | 88 theorems, 9 bugfixes, Alpöge contrast |
| `t0_raw/portal_c/poincare/PROJECT_NARRATIVE_AND_MODULE_GUIDE.md` | module guide |
| `t0_raw/portal_c/poincare/*receipt*.json` | Lean, MPFR, S2 |
| `t0_raw/portal_c/poincare/phase5_trackB_frontier_probe.json` | exterior-wake obstruction |
| `t0_raw/portal_c/poincare/axiom_audit_88.txt` | per-theorem axiom list |
| `t0_raw/portal_c/zenodo/record.json` | Zenodo API document |
| `t0_raw/portal_c/law1/ENUMERATION.md` | all five public repos, branches, PRs, issues, nested links |
| `t0_raw/portal_c/papers_README.md` | Geometric Genesis index and the other DOIs |
| `t0_raw/portal_c/SolfeggioMindReader_README.md` | fifth public repo |

ArXiv HTML full text used for B was the fetch of https://arxiv.org/html/2612.31314v1 (496115 chars, 76 headings). It was not copied wholesale into `t0_raw/` because the equation sheet, the CSV, and the Lean README are the exact objects; section anchors are in `EQUATIONS_VERBATIM.md`.

---

## Re-entry (two objects, three files, one DOI pair)

Full quotations are in `t0_raw/REENTRY.md`. This section records the split and the file facts added in that pass.

**C-PSCI** is `contanpe/PSCI` / `Theory_Paper.md`. That file has zero hits for zenodo, poincaré, Weil, Lean, divisor, and Method 2. Its four uses of “spectral” are sentences about π, Axiom 2, and Planck’s law.

**C-WEIL** is `contanpe/poincare-ecog` plus Zenodo concept `25760921`. `Method2_Spectral_Ball_Paper.tex` cites the PSCI integrals. `papers/README.md` prints DOIs `10.5281/zenodo.2576691` and `10.5281/zenodo.25766912` and the phrase “240 digits.” API record 25766912 is version index 2, `is_last: false`, `files` length 0, created 2026-12-29. API record 25851596 is version index 4, `is_last: true`, created 2026-12-31, one PDF `Method2_Spectral_Ball_Paper.pdf` md5 `cbb7d8d1b8b14ff473800acdc5f51228`. Both share conceptrecid `25760921`. Board seq 5 recorded HTTP 403 for 25851596. The API dump in `zenodo/record.json` is the 2026-12-31 record.

**Theorem 6.6** is challenge declaration `magnetic_transcendence_and_block_support` (C69). The challenge copy ends `sorry`. The index points the proof at `BlockSupport.lean`. It states `¬ IsDiffAlgebraic` for `fSeries`, `calF`, and `calB` with `y` indeterminate, and five `¬ IsDiffAlgebraicOver` clauses at a transcendental real `y ∈ (0,1)`, including the lattice correction and `taylorAtZero(fy y)`. **Paper I** (`PaperI_root.lean`) proves `¬ IsDFinite` of `exp` of the isotropic high-temperature series in `t = tanh² K` and leaves D-finiteness of `p` itself open (`IsotropicSeriesNotDFinite`).

**Theorem 6.8** is named in the paper prose as the fixed-temperature exclusion of Onsager-type logarithmic integrals. The selected index has no row numbered 6.8. The library declaration saved from `Onsager.lean` is `p2R_onsagerType_excluded`.

**Cubic partition identification** is `partition_function_and_coefficient_traces`, C9, Theorem 4.5 and equation (1.6). Challenge copy ends `sorry`. `SpinNormalization.lean` is 83 lines with `sorry` count 0 (this session did not recompile) and states, for `L ≥ 3`,

`torusPartitionFn L K h = exp((3*K+h)*L^3) * (QV L evaluated at (exp(−4K), exp(−2h)))`.

The index says `Bpoly n` is `Pal_n` and that the field trace and the root average each recover `a_{n,k}`.

**Pal_1, Pal_2, Pal_3** and Appendix D `k_B T_c/J = 4.51151873`, `α ≃ 0.11015` at `δ = 0.52`, are copied in `REENTRY.md` from `EQUATIONS_VERBATIM.md`.

**ImageNet.** `im63_model.py` imports `math`, `os`, `numpy`, `PIL.Image`, `torch`. Freeze note: 992 diagonal Gaussians, `992 × 241 = 239072`, penalty `8*[clip(share/median, 0.3, 5)]^(−0.75)`, 64 coordinates at 1 bit and 177 at 2 bits. `score_ratio` is the top-25 map over 512 other coordinates, linear term plus sum of squared 4-bit projections centered at 7.5, clamp `[−10, 10]`. Seed prompt: archive 1,281,167 with dev inside training, official set forbidden. Round-2 task and the freeze note: fit 1,245,167, dev 16,000 for comparison only. Blog: 66.0% is the official validation score after a full-training retrain. No opened file says the 16,000 rows are official-validation rows.

**Go.** `solution.h` (1,886 lines) contains `bump` zero times. The update is iterative proportional fitting in `Model::fit`: `freq = 0.50*(q==played) + 0.5*v[q]/max(total,1)` with `v = count^1.5`, `winBoost = 1.55`, `keepStone = 0.61`, `shrink = 1.1`, replacement clamped to `[0.008, 160]`, then `lograte += 0.28*(old − new)`. Excerpt: `portal_a/reentry/go63_fit_excerpt.h`.

| path | what it is |
| --- | --- |
| `t0_raw/REENTRY.md` | this re-entry, verbatim statements |
| `t0_raw/portal_b/reentry/PaperII.lean` | ten challenge specs, each ending `sorry` |
| `t0_raw/portal_b/reentry/SpinNormalization.lean` | C9 library statement, `sorry` count 0 |
| `t0_raw/portal_b/reentry/Onsager_p2R_onsagerType_excluded.lean` | Onsager-type exclusion at fixed `y₀` |
| `t0_raw/portal_b/reentry/theorems_paperII_index.md` | selected Paper II rows; no 6.8 |
| `t0_raw/portal_a/reentry/im63_model.py` | recognizer, `score_ratio`, 1-bit/2-bit expand |
| `t0_raw/portal_a/reentry/im63_freeze.md` | 992 × 241 recipe, 1,245,167 fit |
| `t0_raw/portal_a/reentry/round2_task.md` | 1,261,167 archive, dev forbidden for training |
| `t0_raw/portal_a/reentry/seed.md` | 1,281,167 archive, dev inside training |
| `t0_raw/portal_a/reentry/go63_fit_excerpt.h` | cfg constants and `Model::fit` |
| `t0_raw/portal_c/zenodo/record_25766912.json` | earlier concept version, empty `files` |
