You are architecting a standalone Pure-`Init` Lean `4.36.0` formalization module `ProbFormerShift.lean` (ZERO imports, ZERO Mathlib, ZERO external packages, ZERO `Float`, ZERO `sorry`/`axiom`/`native_decide`/`unsafe`, targeting LITERAL `[]` empty axioms on every theorem — avoiding `propext`, `Quot.sound`, `Classical.choice`, `simp`, `omega`, `decide`, `funext` by using a minimal self-contained constructive `Nat` + Grothendieck `ZPair <-> Int` + positive-denominator `RatQ` kernel with pointwise equality relations).

We are applying `daVinci-Prover` AST signature-locking: design the exact non-trivial target definitions and theorem signatures FIRST, before writing proofs, so no statement can be weakened or tautologized.

## Mathematical Target L1: `ProbFormer` (`arXiv:2612.05810v1`) `Eq.(33)` Shift-Invariance Obstruction & Exact Repair Certificate

Background:
- In `ProbFormer`, diagonal attention variance propagation uses attention weights `a_0, ..., a_{n-1}` (with `a_j >= 0` and partition of unity `sum_j a_j = 1`), scalar logit variances `uS_j >= 0`, value tokens `v_j`, and value variances `uV_j >= 0`.
- Softmax weight variance: `uA_j = a_j^2 * (sum_m a_m^2 * uS_m + (1 - 2 * a_j) * uS_j)`.
- Uncentered `Eq.(33)` output variance: `eq33Var a uS v uV = sum_j a_j^2 * uV_j + sum_j uA_j * v_j^2`.
- Exact off-diagonal softmax covariance (dropped by Eq.(33)): `covA j m = a_j * a_m * (sum_r a_r^2 * uS_r - a_j * uS_j - a_m * uS_m)` (for `j != m`), and diagonal `covA j j = uA_j`.
- Exact centered/repaired first-order attention variance (with `mu = sum_k a_k * v_k`):
  `repairedVar a uS v uV = sum_j a_j^2 * uV_j + sum_j a_j^2 * uS_j * (v_j - mu)^2`.
- Exact `Q/K`-factorized shared-query variance term (for key matrix `k : Fin n -> Fin d -> RatQ`, query variance `uQ : Fin d -> RatQ`):
  `varQ a uQ k v = sum_r uQ_r * (sum_j a_j * (v_j - mu) * k_{j,r})^2`.
- Exact positive-weight multiplicative softmax logit-shift model (`e_j > 0`, `a_j(e) = e_j / sum_m e_m`, where uniform logit shift `z_j -> z_j + c` scales unnormalized exponentials by `alpha > 0`: `e_j -> alpha * e_j`):
  Un-normalized second-moment form `unnormMoment e v = sum_j e_j^2 * v_j^2` scales by exact distortion factor `alpha^2`, whereas normalized `a_j(alpha * e) = a_j(e)`.

## Required Deliverables in Your Response (Read-Only Architectural Blueprint)
Output a crisp, self-contained specification with:
1. Minimal constructive Pure-`Init` `RatQ` & `FinSum` representation (exact struct defs and equality relation `RatEq` so every theorem stays `[]`-axiom without `Quot.sound`/`propext`/`funext`).
2. Exact locked Lean `4.36.0` signatures for **10+ genuinely non-trivial theorems** covering:
   - (a) Logit-shift multiplicative scaling distortion (`unnormMoment (scale alpha e) v == alpha^2 * unnormMoment e v`) + explicit counterexample (`alpha = 2`) + normalized softmax invariance (`softmax (scale alpha e) j == softmax e j`) and exact partition of unity (`sum_j softmax e j == 1`).
   - (b) Exact sum-of-weights identity `sum_j uA_j == sum_j a_j^2 * ((1 - a_j)^2 + sum_{k != j} a_k^2) * uS_j >= 0`, and strict positivity `sum_j uA_j > 0` whenever there exists `j` with `0 < a_j < 1` and `uS_j > 0`.
   - (c) General algebraic value-shift distortion of `Eq.(33)`: `eq33Var a uS (shift c v) uV == eq33Var a uS v uV + 2*c*(sum_j uA_j * v_j) + c^2*(sum_j uA_j)`, and second-difference obstruction `eq33Var(v+c) + eq33Var(v-c) - 2*eq33Var(v) == 2*c^2*(sum_j uA_j) > 0` for `c != 0` with `sum_j uA_j > 0` (proving `Eq.(33)` CANNOT be shift-invariant!).
   - (d) Explicit concrete `n=2` counterexample (`a = (1/2, 1/2), uS = (1, 1), v = (10, 10), uV = (0, 0)`) proving `eq33Var == 25 > 0` while `repairedVar == 0`, plus non-constant shifted ratio counterexample.
   - (e) Exact covariance recovery identity: `repairedVar_{uV=0} == eq33Var_{uV=0} + sum_{j != m} covA j m * v_j * v_m`, and exact row-sum cancellation `sum_m covA j m == 0`.
   - (f) Exact `O(1)`-memory drop-in expansion: `sum_j w_j * (v_j - mu)^2 == sum_j w_j * v_j^2 - 2*mu*(sum_j w_j * v_j) + mu^2*(sum_j w_j)`.
   - (g) Exact shift invariance of `repairedVar` under BOTH uniform value shift `v_j -> v_j + c` AND uniform positive logit-scale shift `e_j -> alpha * e_j` (`alpha > 0`).
   - (h) Exact non-negativity `repairedVar >= 0` (for `uS >= 0, uV >= 0`).
   - (i) Exact zero-variance iff constant values: when `uV = 0`, `sum a = 1`, and `forall j, a_j > 0 /\ uS_j > 0`, `repairedVar == 0 <-> forall i j, v_i == v_j`.
   - (j) Exact `Q/K`-factorized shared-query variance `varQ`: invariance under BOTH value shifts `v_j -> v_j + c_v` AND key shifts `k_{j,r} -> k_{j,r} + c_k`, non-negativity, and zero on constant values.
3. Concrete proof tactics/strategies ensuring ZERO `propext`, ZERO `Quot.sound`, ZERO `Classical.choice`. Keep response concise and directly actionable as a Lean `4.36.0` blueprint.
