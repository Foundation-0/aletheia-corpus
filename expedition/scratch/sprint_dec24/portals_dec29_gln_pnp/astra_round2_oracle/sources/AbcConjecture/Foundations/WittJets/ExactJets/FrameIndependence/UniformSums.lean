module
public import AbcConjecture.Foundations.WittJets.ExactJets.JetProjection
import AbcConjecture.Foundations.JetTheory.DigitChart.UniformFamilyDigits
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables
import AbcConjecture.Foundations.JetTheory.BandMoments.Rotation

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.JetFrame
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {γ γ' : ℝ → ℝ≥0}

theorem exists_bound (h : IsWindowProfile p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, hlam⟩ := h.1.exists_le
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ WindowInterval p
  · have pos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    exact hlam μ ⟨by linarith [hμ.1], by linarith [hμ.2, hμ.1]⟩
  · exact (h.2 μ hμ).trans_le zero_le

theorem leShift_sum {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (NameSampleSpace → Γ) → W.M.F} {Z : NameSampleSpace → Δ} {y : W.M.F}
    {s : Finset σ} {f : σ → Δ → Γ} (h : ∀ l ∈ s, LeShift 0 x Z (f l) y) :
    LeShift 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun E _ _ => by simp
  | insert a s ha ih =>
    intro E hE ind
    obtain ⟨hE', ind'⟩ := ShiftOrder.shift hE ind fun z => ∑ l ∈ s, f l z
    have first := dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) E hE ind)
    have second := dist_le_zero.1 (h a (Finset.mem_insert_self a s) _ hE' ind')
    simp only [Finset.sum_insert ha, add_comm (f a _), ← add_assoc]
    rw [second, first, dist_self]

variable (S : Sys D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → NameSampleSpace → ZMod (p ^ n)}
  {j j' : σ → ℕ}

omit [W.IsDense] in
theorem G_mem (hγ : IsWindowProfile p γ) (hi : i ≤ n) (E : NameSampleSpace → ZMod (p ^ n)) : Cone (S.gens n E) (S.G γ n i E) :=
  .gen (.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem variableFiltration_mem_cone (E : NameSampleSpace → ZMod (p ^ n)) : Cone (S.gens n E) (FZ W E) := .gen (.inr (.inr rfl))

variable (hZ : Unif fun ω l => Z l ω)
include hZ

theorem inner_boxSum {x y : σ → W.M.F} (hx : ∀ l, Cone (S.gens n (Z l)) (x l)) (hy : ∀ l, Cone (S.gens n (Z l)) (y l)) :
    ip (finsetBoxSum Finset.univ x) (finsetBoxSum Finset.univ y) = ∑ l, ip (x l) (y l) := by
  obtain ⟨ℒ, flat, mem, -, orth⟩ := S.exists_many hZ
  rw [flat.inner_boxF_boxF_eq_sum (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ e => orth l k _ _ e.symm (hx l) (hy k)) (by simp)

theorem inner_boxF_G_eq_pip_mul_sum_min (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    ip (finsetBoxSum Finset.univ fun l => S.G γ n (j l) (Z l)) (finsetBoxSum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      profileInnerProduct p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [inner_boxSum S hZ (fun l => G_mem S hγ (hj l) _) fun l => G_mem S hγ' (hj' l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram _ _ _ _ _ _ hγ hγ' (hj l) (hj' l) ((unif_pi_iff.1 hZ).1 l)

theorem mass_sum_G (hγ : IsWindowProfile p γ) (hj : ∀ l, j l ≤ n) :
    ip (FZ W fun ω l => Z l ω) (finsetBoxSum Finset.univ fun l => S.G γ n (j l) (Z l)) = profileLogIntegral p γ * ∑ l, (j l : ℝ) := by
  rw [variableFiltration_coords hZ Finset.univ fun _ _ => by simp [funext_iff],
    inner_boxSum S hZ (fun l => variableFiltration_mem_cone S _) fun l => G_mem S hγ (hj l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.G_mass hγ (hj l) ((unif_pi_iff.1 hZ).1 l)

theorem normal_and_fix_boxSum_jet (hγ : IsWindowProfile p γ) (hj : ∀ l, j l ≤ n) : InInvariantPolarCone (finsetBoxSum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
    Fix (fun ω l => Z l ω) (finsetBoxSum Finset.univ fun l => S.G γ n (j l) (Z l)) :=
  let ⟨_, flat, mem, hN, _⟩ := S.exists_many hZ
  hN _ (flat.finsetBoxSum_mem fun l _ => mem l _ (G_mem S hγ (hj l) _))

theorem sum_G_embed (hγ : IsWindowProfile p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (finsetBoxSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      finsetBoxSum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) :=
  let ⟨_, flat, mem, _⟩ := S.exists_many hZ
  flat.finsetBoxSum_embedding e (fun l => mem l _ (G_mem S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.G_zero hγ ((unif_pi_iff.1 hZ).1 l)]

theorem leShift_one (hγ : IsWindowProfile p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : LeShift 0 (S.G γ n i) (fun ω l => Z l ω) (fun z => c * z l)
      (finsetBoxSum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.exists_many hZ
  have mem' : ∀ k, S.G γ n (j k) (Z k) ∈ ℒ := fun k => mem k _ (G_mem S hγ (hj k) _)
  obtain ⟨χ, rfl⟩ := hc
  rw [← Finset.insert_erase (Finset.mem_univ l), finsetBoxSum_insert flat (Finset.notMem_erase l _) fun k _ => mem' k]
  refine LeShift.box (S.isNormalPoint_exactJet hγ hi) (hN _ (mem' l)).2 (hN _ (flat.finsetBoxSum_mem fun k _ => mem' k)).2
    fun E hE ind => dist_le_zero.2 ?_
  exact S.sh_pow hγ hi (hj l) (by omega) χ E (Z l) (unif_pair_iff.2 ⟨hE, (unif_pi_iff.1 hZ).1 l,
    ind.mono (ShiftOrder.funOf_refl E) fun _ _ e => congrFun e l⟩)

theorem le_inner_boxSum_jet (hγ : IsWindowProfile p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : Unif fun ω => ∑ l, c l * Z l ω) :
    i * profileInnerProduct p γ γ ≤ ip (S.G γ n i fun ω => ∑ l, c l * Z l ω) (finsetBoxSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, hlam⟩ := exists_bound hγ
  have key := norm_sq_sub_le_inner (S.isNormalPoint_exactJet hγ hi) (S.G_le_F hγ hlam hi) hZ.1 (f := fun z => ∑ l, c l * z l) hA
    (normal_and_fix_boxSum_jet S hZ hγ hj).2 (leShift_sum fun l _ => leShift_one S hZ hγ hj hi l (hc l))
  have norm := S.gram _ _ _ _ _ _ hγ hγ hi hi hA
  rw [min_self, coneInner_self] at norm
  rw [zero_mul, sub_zero] at key
  exact norm.ge.trans key

end AbcFoundations.WittJets.JetFrame
