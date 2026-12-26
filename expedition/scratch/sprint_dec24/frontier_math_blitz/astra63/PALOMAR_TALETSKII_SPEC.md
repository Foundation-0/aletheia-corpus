# Palomar submission specification: Taletskii k = 3 domination threshold

**Candidate status:** `N0` candidate held for `N2` promotion upon external peer review and pinned Lake/fresh-checker replay. Target claim: complete resolution of D. S. Taletskii's open $k = 3$ domination-vs-independence conjecture, cubic equality characterization, and sharp threshold $m \le 3$ for vertex-varying demands $D_r(G) \le (11/9)^{2|E|-\sum r_v} i(G)$.

## 1. Theorem map and formal scope

All universal theorems in `FrontierTheoremAstra63.lean` (namespace `Astra63`) quantify over any `G : SimpleGraph V` (`V : Type`) restricted to an arbitrary `S : Finset V`, using `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`.

| Declaration | Mathematical claim | Core dependencies |
|---|---|---|
| `Astra63.high` | `cnt G c S <= (11/9)^(sum c) * ind G S` for `nb <= c + 3` | Base bound, 15-case `rate`, $K_3$/$K_4$ cliques |
| `Astra63.demand_bound` | Quantitative exponential inequality for `r v <= 3` | `high` + deficient vertex restoration |
| `Astra63.demand_comparison` | `2|E| <= sum r -> D_r <= i`, tie iff `d = r` everywhere | `demand_bound` + complement bijection |
| `Astra63.taletskii_le_three` | Uniform `k <= 3` positive conjecture and regularity tie | Specialization of `demand_comparison` |
| `Astra63.twoCliques_counterexample` | Strict failure of `K_{k+2} U K_2` for all `k >= 4` | Closed-form counts (`D_k - i = (k^2-k-10)/2`) |
| `Astra63.taletskii_threshold` | Equivalence: universal `k`-theorem holds iff `k <= 3` | `taletskii_le_three` + `twoCliques_counterexample` |
| `Astra63.varying_threshold` | Equivalence: universal `m`-varying bound holds iff `m <= 3` | `demand_comparison` + `twoCliques_counterexample` |

**Proof mechanism:** Deleting a minimum-degree vertex of allowance one induces $F(J) \le F(J-x) + (1+h)F(R) + \sum_{u \in U} F(R_u)$, with one extra neighbor deletion triggered on $(d, h) \in \{(2, 0), (3, 0)\}$ whenever an edge leaves $N[x]$ (otherwise forcing $K_{d+1}$).

**Tight rate window:** Witness pairs $K_4$ at $r=(2,2,2,2)$ ($D_r=11, i=5$) and $K_2$ at $r=(1,3)$ ($D_r=2, i=3$) confine any valid base $t$ to $[(11/5)^{1/4}, (3/2)^{1/2}]$; $11/9$ is the unique rational with denominator $q \le 9$ in that window.

## 2. Trust, axioms, and prior-art attribution

- **Axioms and kernel checks:** All 10 `#print axioms` targets use only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, `admit`, `axiom`, `native_decide`, or `ofReduceBool` (lemma `rate` checks 15 rational pairs over `Fin 5 x Fin 5` via kernel `decide`). Direct CPU Lean `v4.33.1` (`Mathlib` `0df444a360`, `math0` `7abe6f24`) passed with `-DwarningAsError=true`.

- **Attribution split:** Prior work covers $k \in \{1, 2\}$ (Taletskii 2023) and the $k \ge 4$ counterexample family $K_{k+2} \sqcup K_2$ (Jalil). The universal `k = 3` proof, cubic characterization, varying-demand exponential bound, and `k = 5` / `m = 4` minimal-order witnesses are new to this artifact.

- **Independent Python cross-checks:** `verify_taletskii_independent.py` (exact `int`/`Fraction`, 0 asserts, 3x R4 SHA `2cd9b98dc9de5d06e00173d7615e150897107a6c3351295bf5b3d04ce6c1b8a6`) checked all `13,598` graphs (`n <= 8`, `A000088`), `37,925` vectors (`n <= 5`), `120` random graphs (`n = 9..14`), `80` `F(J)` tests, `K_4`/`K_{3,3}`/`Q_3`/Petersen, and `K_{k+2} U K_2` (`k = 4..8`).

## 3. Packaging gaps remaining before Palomar intake

1. Run pinned `lake build` and `leanchecker --fresh` in the target Lean environment and record the build log.

2. Add a `[Fintype V]` Mathlib bridge corollary expressing degree sum via `2 * G.edgeFinset.card` (`V : Type*`) and align stale filename references in `FRONTIER_THEOREM_ASTRA63.md`.

3. Split standalone `Challenge.lean` / `Solution.lean`, `formalization.yaml`, and `comparator.json` if submitting as a standalone Palomar entry rather than a `Foundation-0/math0` module.
