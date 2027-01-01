# The three-dimensional Ising model in Lean 4

[Theorems and proofs](docs/theorems.md) · [Illustrated guide](docs/paper-II.md) · [Linux verification](verification/comparator-linux-2026-12-20.md)

Which differential equations can describe the three-dimensional Ising model? How can one recover the pressure of an infinite lattice from finite calculations? This repository brings together Lean 4 formalizations of two papers by **Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun**.

**The sandboxed Linux comparator accepted all 20 selected theorems**, ten from each paper. Lean’s default kernel replayed the proofs. The [combined profile](3d-ising-lean/comparator.json) identifies the exact targets.

## Read the mathematics

| Paper | Title | Statements | Library |
| --- | --- | --- | --- |
| I | [Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model](https://arxiv.org/abs/2612.02396v1) | [10 targets](3d-ising-lean/Challenges/PaperI.lean#L713) | [Proofs](3d-ising-lean/Ising/PaperI/README.md) |
| II | [An exact solution to the three-dimensional Ising model: the arithmetic construction](https://arxiv.org/abs/2612.31314v1) | [10 targets](3d-ising-lean/Challenges/PaperII.lean#L488) | [Proofs](3d-ising-lean/Ising/PaperII/README.md) |

**Paper I** asks which differential equations the thermodynamic functions can satisfy. In the anisotropic high-temperature regime, [Theorem 2.1](3d-ising-lean/Challenges/PaperI.lean#L725) rules out polynomial relations among the indicated functions and their mixed derivatives, one function at a time. A key step locates [the first pole at a root of unity](3d-ising-lean/Challenges/PaperI.lean#L755). In the isotropic case, [Theorem 4.1](3d-ising-lean/Challenges/PaperI.lean#L885) rules out linear differential equations with polynomial coefficients for the partition functions per site. D-finiteness of the isotropic pressures remains open in the paper.

**Paper II** constructs integer polynomials from finite periodic cubes. The [illustrated guide](docs/paper-II.md) starts with one flipped spin and explains each definition and theorem. To follow the formal development, start with [the pressure formula](3d-ising-lean/Challenges/PaperII.lean#L560), then see [how to construct a row](3d-ising-lean/Challenges/PaperII.lean#L503) and [which pressure data recover it](3d-ising-lean/Challenges/PaperII.lean#L593).

The [theorem index](docs/theorems.md) links each statement to its proof and lists its hypotheses. The [definition index](3d-ising-lean/Challenges/DEFINITIONS.md) shows which definitions each result uses.

## From the coefficients to the pressure

We follow Paper II, Eqs. (1.1)–(1.3). Write $K=J/(k_B T)$, $h=H/(k_B T)$ and $y=e^{-4K}$. On a periodic cube of side $L$ and volume $V=L^3$, the dimensionless pressure is $\psi_V(y,h)=V^{-1}\log Z_V(K,h)$. For $0<y\le 1$ and $h\in\mathbb R$, [Theorem 6.1](3d-ising-lean/Challenges/PaperII.lean#L560) gives the thermodynamic limit

```math
\boxed{\displaystyle
\psi_{3\mathrm D}(y,h)=\log(2\cosh h)+3K
-\sum_{n\ge1}\frac{\mathtt{Pal}_n(y)}{n}\,\xi^n,\qquad
\xi=\frac{1-y}{4\cosh^2 h}.}
```

The series converges absolutely and uniformly on this domain. In Eq. (6.1) the same formula uses $3K=-\tfrac34\log y$. The polynomials have integer coefficients. For example, at order two we have

```math
\begin{aligned}
\mathtt{Pal}_n(y)&=\sum_{k=0}^{2n}a_{n,k}y^k,\qquad a_{n,k}\in\mathbb Z,\\[2pt]
\mathtt{Pal}_2(y)&=3+6y+9y^2+8y^3+7y^4.
\end{aligned}
```

Let $\psi^{[N]}(y,h)$ denote the pressure with the series truncated at order $N$. With $`w=\mathrm{sech}^2\,h`$ and $\xi_0=(1-y)/4$, we have $\xi=\xi_0 w$. The [truncation bound](3d-ising-lean/Challenges/PaperII.lean#L583) in Eq. (6.2) is

$$
0\le\psi^{[N]}(y,h)-\psi_{3\mathrm D}(y,h)
\le\frac{w^{N+1}}{\sqrt N},\qquad N\ge1.
$$

In Lean, [`Bpoly n`](3d-ising-lean/Challenges/PaperII.lean#L148) represents $`\mathtt{Pal}_n`$ and [`pressure3D y h`](3d-ising-lean/Challenges/PaperII.lean#L81) represents $`\psi_{3\mathrm D}(y,h)`$. The original Lean comments and archived theorem index use $B_n$ as shorthand for $\mathtt{Pal}_n$.

## Data

All computed coefficients for orders 1–34 are in [`data/b_nk_n1_to_34.csv`](data/b_nk_n1_to_34.csv).

## Critical behavior

The [critical-temperature bounds](3d-ising-lean/Challenges/PaperII.lean#L720) and [fixed-step error bound](3d-ising-lean/Challenges/PaperII.lean#L741) hold without a power-law hypothesis. To recover the specific-heat exponent $\alpha$, Eqs. (8.12) and (8.13) assume the one-sided power law (8.10). With $\tau=1-K/K_c=(T-T_c)/T$ and $p(\tau)=\psi_{3\mathrm D}(e^{-4K_c(1-\tau)},0)$, this assumption is

$$
\frac{c(T,0)}{k_B}=(1-\tau)^2 p''(\tau)\sim A_+\tau^{-\alpha}
\qquad(\tau\downarrow0),\qquad A_+>0,\quad\alpha>0.
$$

Both formulas take the row limit $N\to\infty$ first. They give no numerical value for $\alpha$. See [the exact hypotheses and order of limits](docs/theorems.md#specific-heat).

## Check the comparator inputs

From the repository root, use Python 3.9 or later. These checks run offline with the standard library.

```sh
python3 -I check.py
```

The command checks the 2,077 files in the source manifest, the comparison profiles, the generated statements and the proof imports.

## Build the Lean project

The Lake project lives in [`3d-ising-lean/`](3d-ising-lean/README.md). Its contents match the snapshot used for the accepted run. The toolchain pins Lean `4.37.0-rc1` and the [lockfile](3d-ising-lean/lake-manifest.json) pins Mathlib and its dependencies. With Git and [elan](https://github.com/leanprover/elan) installed, build the selected proofs and inspect their axioms.

```sh
cd 3d-ising-lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build Verification.Proofs
python3 -I tools/check.py --axioms
```

For the full library, run `LEAN_NUM_THREADS=2 lake build Ising` in the same directory. The [library map](3d-ising-lean/Ising/README.md) describes all 2,025 proof modules.

## Reproduce the comparison

The [statement files](3d-ising-lean/Challenges/README.md) use `sorry` to mark the twenty questions posed to the comparator. The [solution](3d-ising-lean/Verification/Proofs.lean) imports the independent proofs. The comparator checks that the statements agree and that the proofs use only `propext`, `Classical.choice` and `Quot.sound`, then replays them in Lean’s kernel.

See the [Linux instructions](verification/README.md) for a clean sandboxed run and the [recorded result](verification/comparator-linux-2026-12-20.md) for versions, digests and resource use. The verdict concerns the selected formal statements, including their hypotheses. Assessing how they correspond to the manuscripts requires reading those statements.
