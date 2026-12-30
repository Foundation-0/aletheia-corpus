import GaussianModel.Foundations.Existence.RationalFamilies.Defs
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Image

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Finset Module
variable {N X ι κ μ α β : Type} {𝓕 : Set (X → ℂ)} {r ε : ℝ}

theorem generic_le {u : X → ℝ} (h : ∀ ε > 0, ∀ᵍ x, u x ≤ r + ε) : ∀ᵍ x, u x ≤ r := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => h (1 / (n + 1)) (by positivity)] with x l
  simpa using ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_add r) l

namespace Rational

def Determines (z : β → X) (ψ : α → X → ℂ) [Fintype α] : Prop := ∀ c : α → ℂ, (∀ b, ∑ a, ψ a (z b) * c a = 0) → c = 0

theorem Determines.eq_zero [Fintype α] {z : β → X} {ψ : α → X → ℂ} (h : Determines z ψ) {V : Type*} [AddCommGroup V] [Module ℂ V] {v : α → V}
    (e : ∀ b, ∑ a, ψ a (z b) • v a = 0) (a) : v a = 0 :=
  (forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => congrFun (h (fun a => φ (v a)) fun b => by simpa using congrArg φ (e b)) a

def Independent [Fintype α] (ψ : α → X → ℂ) : Prop := ∀ c : α → ℂ, (∃ᶠ x in cocountable, ∑ a, ψ a x * c a = 0) → c = 0

theorem Independent.exists_points {m} {ψ : Fin m → X → ℂ} (h : Independent ψ) {p : X → Prop} (f : ∃ᶠ x in cocountable, p x) :
    ∃ n ≤ m, ∃ z : Fin n → X, (∀ b, p (z b)) ∧ Determines z ψ := by
  obtain ⟨v, k, e, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun x a => ψ a x) '' {x | p x})
  choose z k e' using k
  refine ⟨_, (Submodule.finrank_le _).trans (by simp), z, k, fun c o => h c (f.mono fun x k => ?_)⟩
  have : Submodule.span ℂ (.range v) ≤ LinearMap.ker (Fintype.linearCombination ℂ c) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun b => by rw [← e' b]; exact o b)
  exact this (e.ge (Submodule.subset_span ⟨x, k, rfl⟩))

def germ : (X → ℂ) →ₗ[ℂ] Germ (cocountable : Filter X) ℂ := ⟨⟨(↑), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable [Functions 𝓕]

variable (𝓕) in
def ring : Subalgebra ℂ (X → ℂ) where
  carrier := 𝓕
  mul_mem' := Functions.mul
  add_mem' := Functions.add
  algebraMap_mem' := Functions.const

theorem exists_basis {s : Set (X → ℂ)} (fin : s.Finite) (l : s ⊆ 𝓕) : ∃ ψ : Fin (finrank ℂ (Submodule.span ℂ (germ '' s))) → X → ℂ,
    (∀ a, ψ a ∈ s) ∧ Independent ψ ∧ ∀ φ ∈ s, ∃ c : _ → ℂ, ∀ᵍ x, φ x = ∑ a, ψ a x * c a := by
  have := FiniteDimensional.span_of_finite ℂ (fin.image germ)
  obtain ⟨v, m, e, i⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (germ '' s)
  choose ψ m e' using m
  have H (c : _ → ℂ) : ∑ a, c a • v a = germ (∑ a, c a • ψ a) := by simp [e']
  refine ⟨ψ, m, fun c f => funext (Fintype.linearIndependent_iff.1 i c ?_), fun φ k => ?_⟩
  · rw [H]
    exact Germ.coe_eq.2 ((Functions.zero_or (𝓕 := 𝓕) ((ring 𝓕).sum_mem fun a _ => (ring 𝓕).smul_mem (l (m a)) (c a))).resolve_right
      fun h => f (by simpa [mul_comm] using! h))
  · obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (Submodule.subset_span ⟨φ, k, rfl⟩))
    exact ⟨c, (Germ.coe_eq.1 (h.symm.trans (H c))).mono fun x h => by simpa [mul_comm] using! h⟩

theorem exists_slow {d : ℕ → ℝ} {m : ℕ} (p : 0 < ε) (h : 1 ≤ d 0) (b : ∀ n, d n ≤ (n + 1) ^ m) : ∃ n, 0 < d n ∧ d (n + 1) ≤ (1 + ε) * d n := by
  by_contra! c
  have l n : (1 + ε) ^ n ≤ d n := by
    induction n with
    | zero => simpa
    | succ n ih => grw [← c n (lt_of_lt_of_le (by positivity) ih), ← ih, pow_succ']
  obtain ⟨n, h⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt m (lt_add_of_pos_right 1 p)).comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (show 0 < 1 / (1 + ε) by positivity)).exists
  rw [Function.comp, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  exact h.not_ge (by push_cast; grw [← b, ← l, one_mul, pow_succ])

theorem exists_folner {m} {φ : Fin m → X → ℂ} (h : ∀ j, φ j ∈ 𝓕) (p : 0 < ε) : ∃ (a b : ℕ) (ψ : Fin a → X → ℂ) (χ : Fin b → X → ℂ),
    (0 : ℝ) < a ∧ b ≤ (1 + ε) * a ∧ (∀ i, ψ i ∈ 𝓕) ∧ Independent ψ ∧ Independent χ ∧ ∀ j i, ∃ c : _ → ℂ, ∀ᵍ x, φ j x * ψ i x = ∑ l, χ l x * c l := by
  let M n := Set.range fun e : Fin m → Fin (n + 1) => ∏ j, φ j ^ (e j).1
  have l n : M n ⊆ 𝓕 := Set.range_subset_iff.2 fun e => (ring 𝓕).prod_mem fun j _ => (ring 𝓕).pow_mem (h j) _
  choose ψ k i s using fun n => exists_basis (Set.finite_range _) (l n)
  obtain ⟨n, a, b⟩ := exists_slow (d := fun n => finrank ℂ (Submodule.span ℂ (germ '' M n))) (m := m) p
    (by
      have := Functions.uncountable 𝓕
      obtain ⟨c, e⟩ := s 0 1 ⟨0, by simp⟩
      obtain ⟨x, e⟩ := e.exists
      obtain ⟨a, -⟩ := exists_ne_zero_of_sum_ne_zero (e.symm.trans_ne one_ne_zero)
      exact Nat.one_le_cast.2 a.pos)
    fun n => by
      dsimp only [M]; rw [← Set.range_comp]
      exact mod_cast (finrank_range_le_card _).trans (by simp)
  refine ⟨_, _, ψ n, ψ (n + 1), a, b, fun _ => l n (k ..), i _, i _, fun j a => s (n + 1) (φ j * ψ n a) ?_⟩
  obtain ⟨e, h⟩ := k n a
  refine ⟨fun l => ⟨(if l = j then 1 else 0) + e l, by grind⟩, ?_⟩
  simp only [← h, pow_add, prod_mul_distrib]; simp

variable [Hermitian N] [Constants N] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]

variable (N κ) in
def ev (ψ : α → X → ℂ) (x : X) : Matrix κ (α × κ) N := ∑ a, ψ a x • (Mat.pull (a, ·)).over N

omit [Constants N] in
theorem ev_mul (ψ : α → X → ℂ) (x) (v : Matrix (α × κ) μ N) : ev N κ ψ x * v = ∑ a, ψ a x • v.submatrix (a, ·) id := by simp [ev, Matrix.sum_mul]

theorem excess_inf_le_sum₆ (T : (k N).Sub ι) (B : β → (k N).Sub ι) : exc T (univ.inf B) ≤ ∑ b, exc T (B b) :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ univ (fun _ => T) B)

theorem Determines.rk_le {z : β → X} {ψ : α → X → ℂ} (h : Determines z ψ) (T) : rk T ≤ ∑ b, rk (push (ev N κ ψ (z b)) T) := by
  have e : (univ.inf fun b => kernel (ev N κ ψ (z b))) = ⊥ := proj_injective <| Matrix.ext fun p q => by
    simpa using congrFun₂ (h.eq_zero (fun b => (ev_mul ..).symm.trans (le_kernel.1 (inf_le (f := fun b => kernel (ev N κ ψ (z b))) (mem_univ b)))) p.1) p.2 q
  simpa [e, rk_push] using excess_inf_le_sum₆ T fun b => kernel (ev N κ ψ (z b))

end Rational

open Rational
variable [Hermitian N] [Constants N] [Fintype ι] [Fintype κ] [Functions 𝓕] {f : X → Matrix ι κ N}

theorem HasCoeffs.exists_kernel (h : HasCoeffs 𝓕 f) (fr : ∃ᶠ x in cocountable, mrank (f x) ≤ r) (p : 0 < ε) :
    ∃ (μ : Type) (_ : Fintype μ) (g : X → Matrix κ μ N), HasCoeffs 𝓕 g ∧ ∀ᵍ x, f x * g x = 0 ∧ Fintype.card κ - r - ε ≤ mrank (g x) := by
  have r₀ : 0 ≤ r := let ⟨_, h⟩ := fr.exists; (mrank_nonneg _).trans h
  obtain ⟨δ, q, d⟩ := exists_pos_mul_lt p r
  obtain ⟨m, φ, A, k, e⟩ := h.exists_sum
  obtain ⟨a, b, ψ, χ, a₀, ab, k, i, i', s⟩ := exists_folner k q
  choose c s using s
  have s := eventually_all.2 fun j => eventually_all.2 (s j)
  obtain ⟨n, nb, z, hz, det⟩ := i'.exists_points (fr.and_eventually s)
  let T := univ.inf fun l => kernel (f (z l) * ev N κ ψ (z l))
  refine ⟨_, inferInstance, fun x => ev N κ ψ x * proj T, .matrix_mul (.sum fun i _ => .single (k i) _) (.const _), .and ?_ ?_⟩
  · have H x (s : ∀ j i, φ j x * ψ i x = ∑ l, χ l x * c j i l) :
        f x * (ev N κ ψ x * proj T) = ∑ l, χ l x • ∑ p : _ × _, c p.1 p.2 l • (A p.1 * (proj T).submatrix (p.2, ·) id) := by
      simp only [smul_sum, smul_smul]; rw [sum_comm, e, ev_mul, Matrix.sum_mul]
      simp only [← sum_smul, ← s, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (ψ _ _)]
    filter_upwards [s] with x s
    rw [H x s]
    refine sum_eq_zero fun l _ => smul_eq_zero_of_right _ (det.eq_zero (fun l => (H _ (hz l).2).symm.trans ?_) l)
    rw [← Matrix.mul_assoc, ← le_kernel]; exact inf_le (mem_univ l)
  by_contra! o
  obtain ⟨n', na, z', hz', det⟩ := i.exists_points o
  have s₀ : 0 ≤ Fintype.card κ - r - ε := let ⟨_, h⟩ := o.exists; (mrank_nonneg _).trans h.le
  have up : rk T ≤ a * (Fintype.card κ - r - ε) := by
    grw [(det.rk_le T).trans (sum_le_sum fun l _ => (rk_image _).trans_le (hz' l).le), Fin.sum_const, nsmul_eq_mul, na]
  have low : exc ⊤ T ≤ (1 + δ) * a * r := by
    grw [← ab, ← nb, ← nsmul_eq_mul, ← Fin.sum_const, excess_inf_le_sum₆]; gcongr with l
    grw [← rk_push, push_top, rk_image, mrank_mul_le_left, (hz l).1]
  simp only [excess_of_ge₂ le_top, rk_top, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at low
  nlinarith

theorem HasCoeffs.mrank_le (h : HasCoeffs 𝓕 f) (fr : ∃ᶠ x in cocountable, mrank (f x) ≤ r) : ∀ᵍ x, mrank (f x) ≤ r := generic_le fun ε p => by
  obtain ⟨μ, _, g, -, k⟩ := h.exists_kernel fr p
  filter_upwards [k] with x k
  have := rk_mono (image_le_kernel.2 k.1)
  rw [rk_image, rk_kernel] at this; linarith [k.2]

end GaussianFoundations.Existence
