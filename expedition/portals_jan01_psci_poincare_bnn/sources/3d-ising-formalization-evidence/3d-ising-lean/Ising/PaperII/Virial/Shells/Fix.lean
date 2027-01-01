import Ising.PaperII.Arithmetic.Supports.Main
import Ising.PaperII.Arithmetic.Supports.Shell
import Ising.PaperII.Arithmetic.Supports.Torus
import Ising.PaperII.Arithmetic.Supports.Lattice
import Ising.PaperII.Arithmetic.Supports.Moebius
import Ising.PaperII.Moments.Heights.Basic
import Ising.PaperII.Arithmetic.CyclotomicNorms.Log
import Ising.PaperII.Arithmetic.LowOrders.Graph
import Ising.PaperII.Arithmetic.LowOrders.Moment

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 1 of 9: `VirSFix`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions:


Statements only: every proof that is not a one-liner is not yet proved. The proof plan is
`PLAN.md` next to this file, the exact small-case checks are in `checks/`.

## Conventions (those of the hand-off kernel `virial34.cpp`, checked in `checks/c1`)

The lattice gas in the *code convention*: a finite set `Λ` of sites of a graph `G`, site
activities `z_i`, and `Q_Λ(z) = Σ_{S ⊆ Λ} q^{e(S)} ∏_{i ∈ S} z_i` (`q = 1/y`, `e(S)` the number of
edges inside `S`). At *fixed density* `ρ` on every site the activities are the power series
`z_i(ρ) = ρ u_i(ρ)`, `u_i(0) = 1`, fixed by `z_i ∂_{z_i} log Q_Λ = ρ`, and

  `F_Λ(ρ) = Σ_{i ∈ Λ} ρ log(z_i/ρ) - log Q_Λ(z(ρ))`,   `e_k(Λ) = [ρ^k] F_Λ`.

`e_k(a×b×c)` is the box row of the kernel (`e_k = [ρ^k](Σ_i ρ log t_i - log Q_box - V ρ log ρ)`).
The library's moment polynomial `G_m = exAE_q m ∈ ℤ[y]` enters through the code's
`H_m(q) = -q^{3m} G_m(1/q)` (`virS_Hq`), the coefficients of the bulk density
`ρ(z) = Σ_m H_m z^m`; the bulk free energy at fixed density is `ρ log ρ + Σ_k φ_k ρ^k` with
`φ_1 = -1` and `k φ_k = [ρ^{k-1}] log(z(ρ)/ρ)` (`virS_phi`).

All of this is first set up for an arbitrary set weight `ω : Finset W → R` (`ω ∅ = ω {i} = 1`)
and an arbitrary *density profile* `τ : W → R` (density `ρ τ_i` at site `i`; the theorems use
`τ = 1`, and `τ_i` = independent variables only inside proofs, the device of `p2J_coeff_mvU`).

## Contents

* §1 the fixed-density transform: `virS_Q`, `virS_Qd`, `virS_IsAct`, `virS_act`, `virS_Fat`,
  `virS_F`, `virS_V` (Möbius transform), existence and uniqueness, stationarity, the envelope
  identity, functoriality, restriction, homogeneity, support, gluing, activity locality;
* §2 graphs: `virS_wt`, `virS_biconn`; `V(A) = 0` unless `A` is 2-connected;
* §3 the extent lemma `|A| ≥ 2 Σ_i (r_i(A) - 1)` for 2-connected `A ⊆ ℤ^d` (ears);
* §4 boxes, placements, spans and the shell: `virS_eBox`, `virS_span`, `virS_Phi`,
  `virS_phiC`, `virS_shell_phiC`;
* §5 the bulk: `virS_Hq`, `virS_phi`, the torus, Lagrange inversion; **`virS_shell`** (L1),
  **`virS_shell_H`** (the hand-off pipeline from box rows to `H_m`);
* §6 the central-inversion join (L6): `virJ_separator`, `virJ_geom`, `virJ_join`,
  `virJ_act_reflect`, `virJ_join_virial`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ## §1 The fixed-density transform of a set weight -/

section transform

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R]

/-- `Q_Λ(z) = Σ_{S ⊆ Λ} ω(S) ∏_{i ∈ S} z_i`, evaluated at activities `z` in an `R`-algebra. -/
def virS_Q {A : Type*} [CommRing A] [Algebra R A] (ω : Finset W → R) (Λ : Finset W)
    (z : W → A) : A :=
  ∑ S ∈ Λ.powerset, algebraMap R A (ω S) * ∏ i ∈ S, z i

/-- `R_i(z) = Σ_{T ⊆ Λ \ {i}} ω(T ∪ {i}) ∏_{j ∈ T} z_j`, so that `z_i ∂_{z_i} Q_Λ = z_i R_i`
for `i ∈ Λ` (`Q_Λ` is affine in each `z_i`). -/
def virS_Qd {A : Type*} [CommRing A] [Algebra R A] (ω : Finset W → R) (Λ : Finset W)
    (z : W → A) (i : W) : A :=
  ∑ T ∈ (Λ.erase i).powerset, algebraMap R A (ω (insert i T)) * ∏ j ∈ T, z j

/-- The activities `z_j = ρ τ_j u_j` as power series in `ρ`. -/
def virS_z (τ : W → R) (u : W → PowerSeries R) (j : W) : PowerSeries R :=
  PowerSeries.X * PowerSeries.C (τ j) * u j

/-- **The fixed-density equations.** `u_i R_i(z) = Q_Λ(z)` for `i ∈ Λ`, `z = ρ τ u`: this is
`z_i ∂_{z_i} log Q_Λ(z) = ρ τ_i` divided by `ρ τ_i` (so that it keeps its meaning when
`τ_i = 0`); normalised by `u_i(0) = 1`, and `u_i = 1` off `Λ`. -/
def virS_IsAct (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) :
    Prop :=
  (∀ i, PowerSeries.constantCoeff (u i) = 1) ∧ (∀ i, i ∉ Λ → u i = 1) ∧
    ∀ i ∈ Λ, u i * virS_Qd ω Λ (virS_z τ u) i = virS_Q ω Λ (virS_z τ u)

/-- The fixed-density activities `u_i = z_i/ρ` (meaningful when `ω ∅ = ω {i} = 1`, by
`virS_act_existsUnique`). -/
def virS_act (ω : Finset W → R) (τ : W → R) (Λ : Finset W) : W → PowerSeries R :=
  Classical.epsilon (virS_IsAct ω τ Λ)

variable [Algebra ℚ R]

/-- The free-energy functional at arbitrary activities `u` (`u_i(0) = 1`):
`Σ_{i ∈ Λ} ρ τ_i log u_i - log Q_Λ(ρ τ u)`. The kernel evaluates it at truncated activities. -/
def virS_Fat (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) :
    PowerSeries R :=
  ∑ i ∈ Λ, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (u i) -
    PowerSeries.logOf (virS_Q ω Λ (virS_z τ u))

/-- **The fixed-density free energy** `F_Λ(ρ) = Σ_i ρ τ_i log(z_i/(ρ τ_i)) - log Q_Λ(z(ρ))`. -/
def virS_F (ω : Finset W → R) (τ : W → R) (Λ : Finset W) : PowerSeries R :=
  virS_Fat ω τ Λ (virS_act ω τ Λ)

/-- **The virial cluster coefficient** `V(A) = Σ_{B ⊆ A} (-1)^{|A \ B|} F_B`. -/
def virS_V (ω : Finset W → R) (τ : W → R) (A : Finset W) : PowerSeries R :=
  ∑ B ∈ A.powerset, (-1 : ℤ) ^ (A \ B).card • virS_F ω τ B

/-- **The activity cluster coefficient** `ℓ_i(A) = Σ_{i ∈ B ⊆ A} (-1)^{|A \ B|} log u_i^B`
(the kernel's rooted activity table is built from these). -/
def virS_ell (ω : Finset W → R) (τ : W → R) (i : W) (A : Finset W) : PowerSeries R :=
  ∑ B ∈ A.powerset.filter (fun B ↦ i ∈ B),
    (-1 : ℤ) ^ (A \ B).card • PowerSeries.logOf (virS_act ω τ B i)

end transform

/-! ### Existence and uniqueness (L1.0, L1.1) -/

section exist

variable {R : Type*} [CommRing R]

/-- **L1.0, formal contraction principle.** A map of families of power series that raises the
agreement order by one (`u ≡ v mod ρ^n` implies `T u ≡ T v mod ρ^{n+1}`) has exactly one fixed
point. -/
theorem virS_contract_fix {ι : Type*} (T : (ι → PowerSeries R) → ι → PowerSeries R)
    (hT : ∀ (n : ℕ) (u v : ι → PowerSeries R),
      (∀ i, ∀ j < n, PowerSeries.coeff j (u i) = PowerSeries.coeff j (v i)) →
        ∀ i, ∀ j < n + 1, PowerSeries.coeff j (T u i) = PowerSeries.coeff j (T v i)) :
    ∃! u, T u = u := by
  let s : ℕ → ι → PowerSeries R := fun n ↦ T^[n] 0
  have hs : ∀ n m, n ≤ m → ∀ i, ∀ j < n,
      PowerSeries.coeff j (s n i) = PowerSeries.coeff j (s m i) := by
    intro n
    induction n with
    | zero => intro m _ i j hj; omega
    | succ n ih =>
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [s, Function.iterate_succ_apply']
      exact hT n _ _ (ih m (by omega))
  let u : ι → PowerSeries R := fun i ↦ PowerSeries.mk fun j ↦ PowerSeries.coeff j (s (j + 1) i)
  have hu : ∀ n i, ∀ j < n, PowerSeries.coeff j (u i) = PowerSeries.coeff j (s n i) := by
    intro n i j hj
    simp only [u, PowerSeries.coeff_mk]
    exact hs (j + 1) n (by omega) i j (by omega)
  have hfix : T u = u := by
    funext i
    ext j
    rw [hT j u (s j) (hu j) i j (lt_add_one j), hu (j + 1) i j (lt_add_one j)]
    exact congrArg (fun f ↦ PowerSeries.coeff j (f i)) (Function.iterate_succ_apply' T j 0).symm
  refine ⟨u, hfix, fun v hv ↦ ?_⟩
  have hvu : ∀ n, ∀ i, ∀ j < n, PowerSeries.coeff j (v i) = PowerSeries.coeff j (u i) := by
    intro n
    induction n with
    | zero => intro i j hj; omega
    | succ n ih =>
      intro i j hj
      rw [← hv, ← hfix]
      exact hT n v u ih i j hj
  funext i
  ext j
  exact hvu (j + 1) i j (lt_add_one j)

variable {W : Type*} [DecidableEq W]

/-- Agreement of the first `n` coefficients is divisibility of the difference by `X ^ n`. -/
private theorem virS_aux_coeff_eq_iff_dvd (n : ℕ) (f g : PowerSeries R) :
    (∀ j < n, PowerSeries.coeff j f = PowerSeries.coeff j g) ↔
      (PowerSeries.X : PowerSeries R) ^ n ∣ f - g := by
  rw [PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

omit [DecidableEq W] in
/-- `Q_Λ` respects congruence modulo `X ^ n` of the activities. -/
private theorem virS_aux_Q_dvd (ω : Finset W → R) (Λ : Finset W) (n : ℕ)
    (z z' : W → PowerSeries R) (h : ∀ j, (PowerSeries.X : PowerSeries R) ^ n ∣ z j - z' j) :
    (PowerSeries.X : PowerSeries R) ^ n ∣ virS_Q ω Λ z - virS_Q ω Λ z' := by
  have hI : ∀ j, Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}) (z j) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}) (z' j) :=
    fun j ↦ Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h j))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  simp only [virS_Q, map_sum, map_mul, map_prod, hI]

/-- `R_i` respects congruence modulo `X ^ n` of the activities. -/
private theorem virS_aux_Qd_dvd (ω : Finset W → R) (Λ : Finset W) (n : ℕ)
    (z z' : W → PowerSeries R) (h : ∀ j, (PowerSeries.X : PowerSeries R) ^ n ∣ z j - z' j)
    (i : W) :
    (PowerSeries.X : PowerSeries R) ^ n ∣ virS_Qd ω Λ z i - virS_Qd ω Λ z' i := by
  have hI : ∀ j, Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}) (z j) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}) (z' j) :=
    fun j ↦ Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h j))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  simp only [virS_Qd, map_sum, map_mul, map_prod, hI]

omit [DecidableEq W] in
/-- The activities `z = ρ τ u` vanish at `ρ = 0`. -/
private theorem virS_aux_constantCoeff_z (τ : W → R) (u : W → PowerSeries R) (j : W) :
    PowerSeries.constantCoeff (virS_z τ u j) = 0 := by
  simp [virS_z]

omit [DecidableEq W] in
/-- `Q_Λ(ρ τ u)` has constant term `ω ∅`. -/
private theorem virS_aux_constantCoeff_Q (ω : Finset W → R) (τ : W → R) (Λ : Finset W)
    (u : W → PowerSeries R) :
    PowerSeries.constantCoeff (virS_Q ω Λ (virS_z τ u)) = ω ∅ := by
  simp only [virS_Q, map_sum, map_mul, map_prod, virS_aux_constantCoeff_z]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨k, hk⟩ := Finset.nonempty_of_ne_empty hS
    rw [Finset.prod_eq_zero hk rfl, mul_zero]
  · simp

/-- `R_i(ρ τ u)` has constant term `ω {i}`. -/
private theorem virS_aux_constantCoeff_Qd (ω : Finset W → R) (τ : W → R) (Λ : Finset W)
    (u : W → PowerSeries R) (i : W) :
    PowerSeries.constantCoeff (virS_Qd ω Λ (virS_z τ u) i) = ω {i} := by
  simp only [virS_Qd, map_sum, map_mul, map_prod, virS_aux_constantCoeff_z]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨k, hk⟩ := Finset.nonempty_of_ne_empty hS
    rw [Finset.prod_eq_zero hk rfl, mul_zero]
  · simp

/-- **L1.1, existence and uniqueness of the fixed-density activities**, for every set weight
with `ω ∅ = ω {i} = 1` and every density profile (via `virS_contract_fix` applied to
`u_i ↦ Q(z) - u_i (R_i(z) - 1)`). -/
theorem virS_act_existsUnique (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (Λ : Finset W) : ∃! u, virS_IsAct ω τ Λ u := by
  let T : (W → PowerSeries R) → W → PowerSeries R := fun u i ↦
    if i ∈ Λ then virS_Q ω Λ (virS_z τ u) - u i * (virS_Qd ω Λ (virS_z τ u) i - 1) else 1
  have hiff : ∀ u, virS_IsAct ω τ Λ u ↔ T u = u := by
    intro u
    constructor
    · rintro ⟨-, hoff, heq⟩
      funext i
      by_cases hi : i ∈ Λ
      · simp only [T, hi, ↓reduceIte]
        linear_combination -(heq i hi)
      · simp only [T, hi, ↓reduceIte, hoff i hi]
    · intro hfix
      have hpt : ∀ i, T u i = u i := fun i ↦ congrFun hfix i
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [← hpt i]
        by_cases hi : i ∈ Λ
        · simp only [T, hi, ↓reduceIte, map_sub, map_mul, map_one, virS_aux_constantCoeff_Q,
            virS_aux_constantCoeff_Qd, hω0, hω1, sub_self, mul_zero, sub_zero]
        · simp only [T, hi, ↓reduceIte, map_one]
      · rw [← hpt i]
        simp only [T, hi, ↓reduceIte]
      · have h := hpt i
        simp only [T, hi, ↓reduceIte] at h
        linear_combination -h
  have hT : ∀ (n : ℕ) (u v : W → PowerSeries R),
      (∀ i, ∀ j < n, PowerSeries.coeff j (u i) = PowerSeries.coeff j (v i)) →
        ∀ i, ∀ j < n + 1, PowerSeries.coeff j (T u i) = PowerSeries.coeff j (T v i) := by
    intro n u v huv i
    simp only [virS_aux_coeff_eq_iff_dvd] at huv ⊢
    have hz : ∀ j, (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
        virS_z τ u j - virS_z τ v j := by
      intro j
      have : virS_z τ u j - virS_z τ v j =
          PowerSeries.X * (PowerSeries.C (τ j) * (u j - v j)) := by
        simp only [virS_z]
        ring
      rw [this, pow_succ']
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (huv j) _)
    by_cases hi : i ∈ Λ
    · simp only [T, hi, ↓reduceIte]
      have hX : (PowerSeries.X : PowerSeries R) ∣ virS_Qd ω Λ (virS_z τ u) i - 1 := by
        rw [PowerSeries.X_dvd_iff, map_sub, virS_aux_constantCoeff_Qd, hω1, map_one, sub_self]
      have hsplit : virS_Q ω Λ (virS_z τ u) - u i * (virS_Qd ω Λ (virS_z τ u) i - 1) -
          (virS_Q ω Λ (virS_z τ v) - v i * (virS_Qd ω Λ (virS_z τ v) i - 1)) =
          (virS_Q ω Λ (virS_z τ u) - virS_Q ω Λ (virS_z τ v)) -
            ((u i - v i) * (virS_Qd ω Λ (virS_z τ u) i - 1) +
              v i * (virS_Qd ω Λ (virS_z τ u) i - virS_Qd ω Λ (virS_z τ v) i)) := by
        ring
      rw [hsplit]
      refine dvd_sub (virS_aux_Q_dvd ω Λ (n + 1) _ _ hz) (dvd_add ?_ ?_)
      · rw [pow_succ]
        exact mul_dvd_mul (huv i) hX
      · exact dvd_mul_of_dvd_right (virS_aux_Qd_dvd ω Λ (n + 1) _ _ hz i) _
    · simp only [T, hi, ↓reduceIte, sub_self, dvd_zero]
  obtain ⟨u, hu, huniq⟩ := virS_contract_fix T hT
  exact ⟨u, (hiff u).2 hu, fun v hv ↦ huniq v ((hiff v).1 hv)⟩

/-- The chosen activities solve the equations. -/
theorem virS_act_spec (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (Λ : Finset W) : virS_IsAct ω τ Λ (virS_act ω τ Λ) :=
  Classical.epsilon_spec (virS_act_existsUnique ω hω0 hω1 τ Λ).exists

/-- Any solution of the equations is the chosen one. -/
theorem virS_act_eq (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) (hu : virS_IsAct ω τ Λ u) :
    virS_act ω τ Λ = u :=
  (virS_act_existsUnique ω hω0 hω1 τ Λ).unique (virS_act_spec ω hω0 hω1 τ Λ) hu

end exist

end

end Ising3D
