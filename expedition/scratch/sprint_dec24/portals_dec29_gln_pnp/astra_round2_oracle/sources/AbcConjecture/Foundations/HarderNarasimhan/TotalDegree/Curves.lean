module

public import AbcConjecture.Foundations.HarderNarasimhan.TotalDegree.CurveLattice

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace TotalDegree
open CurveFiltration
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CurveFiltration Λ M}

structure Simple (ξ : CurveFiltration Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).dg ≠ ∞

theorem Simple.curveDegree_eq_of_simple (h : Simple ξ) : ξ.IntegratedDegree = ENNReal.ofReal (∫ a, (ξ.step a).dg.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (Fil.integrable_comp_step h.fin (fun x => x.dg.toReal) (by simp [degree_bot₂]) (by simp [curveDegree_top]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), IntegratedDegree]

theorem Simple.finDg (h : Simple ξ) : ξ.HasFiniteCurveDegree := h.curveDegree_eq_of_simple.trans_ne ENNReal.ofReal_ne_top

theorem Simple.Deg_eq (h : Simple ξ) : Deg N z ξ = Fil.choquet (latticeCurveDegree N z) ξ := by
  have bot : (Cv.dg (⊥ : Cv Λ M)).toReal = 0 := by simp [degree_bot₂]
  have top : (Cv.dg (⊤ : Cv Λ M)).toReal = 0 := by simp [curveDegree_top]
  unfold latticeCurveDegree
  rw [Fil.choquet_sub h.fin (by simp [con_bot]) bot, Fil.choquet_finsetSum h.fin N fun v => con_bot v (z v),
    Fil.choquet_of_top h.fin bot top, Deg, CurveFiltration.dg, h.curveDegree_eq_of_simple,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem simple_ind {x : Cv Λ M} (hx : x.dg ≠ ∞) : Simple (Fil.ind x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [Fil.ind_step]; split_ifs <;> simp)
  dg a := by
    rw [Fil.ind_step]
    split_ifs <;> simp [curveDegree_top, degree_bot₂, hx]

theorem Deg_ind {x : Cv Λ M} (hx : x.dg ≠ ∞) : Deg N z (Fil.ind x) = latticeCurveDegree N z x := by
  rw [(simple_ind hx).Deg_eq, Fil.choquet_ind (latticeCurveDegree_bot N z)]

theorem simple_toStrongCurve (c : Curve M) (f : ℕ) : Simple (c.toStrongCurve Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := degree_gen_ne_top f _ (c.deg a)

def finDeg (Λ : Lev K) (M : FiniteLengthSystem.{0} K) : Sublattice (Cv Λ M) where
  carrier := {x | x.dg ≠ ∞}
  supClosed' _ hx _ hy := (curveDegree_sup_inf_ne_top hx hy).1
  infClosed' _ hx _ hy := (curveDegree_sup_inf_ne_top hx hy).2

theorem Simple.box (h : Simple ξ) (h' : Simple η) :
    Simple (ξ ⊞₂ η) ∧ Deg N z ξ + Deg N z η ≤ Deg N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := Fil.choquet_box_on (latticeCurveDegree N z) (finDeg Λ M) (latticeCurveDegree_bot N z)
    (fun _ hx _ hy => latticeCurveDegree_supermodular N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : Simple (ξ ⊞₂ η) := ⟨Fil.finite_box h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.Deg_eq, h'.Deg_eq, simple.Deg_eq]⟩

theorem Simple.degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (h : Simple ξ) :
    Simple (ξ.degen d) ∧ Deg N z ξ ≤ Deg N (fun v => d.fil (z v)) (ξ.degen d) := by
  have simple : Simple (ξ.degen d) :=
    ⟨Fil.finite_mapVal _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (Cv.degree_degeneration_le d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.Deg_eq, simple.Deg_eq, CurveFiltration.degen, Fil.choquet_mapVal]
  refine Fil.choquet_le_choquet h.fin (latticeCurveDegree_bot N z) ?_ ?_ fun a => latticeCurveDegree_le_degen N z d (h.dg a)
  · rw [Fil.map_bot_of_val _ (Cv.val_degen d), latticeCurveDegree_bot]
  · simp only [Cv.degen_top, latticeCurveDegree_top, FiniteLengthSystem.Degen.fil, Fil.mean_mapVal]

theorem continuous_sum_con : Continuous fun ξ : CurveFiltration Λ M => ∑ v ∈ N, con v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (nrm (z v))
    fun ξ η => sub_le_iff_le_add'.1 (con_lip_right ξ η v (z v))).continuous

theorem le_Deg_of_tendsto {x : ℕ → CurveFiltration Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).HasFiniteCurveDegree) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ Deg N z (x n)) :
    ξ.HasFiniteCurveDegree ∧ c ≤ Deg N z ξ := by
  have lim := (((continuous_sum_con N z).tendsto ξ).comp hx).sub hc
  have dg_le : ∀ n, (x n).IntegratedDegree.toReal ≤ ∑ v ∈ N, con v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, con v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (dg_le n)
  have bound : ξ.IntegratedDegree ≤ ENNReal.ofReal (∑ v ∈ N, con v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.curveDegree_le_liminf x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (dg_le n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def finiteCurveDegree (Λ : Lev K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : Curve M) : ℝ :=
  ∑ v ∈ N, con v (z v) (c.toStrongCurve Λ f) - c.dg / Λ.Q f

theorem finiteCurveDegree_le_totalDegree (f : ℕ) (c : Curve M) : finiteCurveDegree Λ N z f c ≤ Deg N z (c.toStrongCurve Λ f) :=
  sub_le_sub_left (c.degree_toStrongCurve_le f).2 _

theorem exists_curves (h : ξ.HasFiniteCurveDegree) : ∃ (f : ℕ → ℕ) (c : ℕ → Curve M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).toStrongCurve Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (Deg N z ξ)) ∧
      ∀ n, low n ≤ finiteCurveDegree Λ N z (f n) (c n) := by
  choose f _ c near hdg using fun n : ℕ => ξ.exists_curve_degree_le h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).toStrongCurve Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ near n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (hdg n) _⟩
  simpa only [add_zero, Function.comp_apply, Deg] using (((continuous_sum_con N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.dg)

theorem Deg_box (h : ξ.HasFiniteCurveDegree) (h' : η.HasFiniteCurveDegree) : HasFiniteCurveDegree (ξ ⊞₂ η) ∧ Deg N z ξ + Deg N z η ≤ Deg N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, hlow, le⟩ := exists_curves N z h
  obtain ⟨f', c', low', lim', hlow', le'⟩ := exists_curves N z h'
  have box := fun n => (simple_toStrongCurve (Λ := Λ) (c n) (f n)).box N z (simple_toStrongCurve (c' n) (f' n))
  exact le_Deg_of_tendsto N z ((continuous_box.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.finDg) (hlow.add hlow') fun n =>
      (add_le_add ((le n).trans (finiteCurveDegree_le_totalDegree N z _ _)) ((le' n).trans (finiteCurveDegree_le_totalDegree N z _ _))).trans (box n).2

theorem Deg_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (h : ξ.HasFiniteCurveDegree) :
    (ξ.degen d).HasFiniteCurveDegree ∧ Deg N z ξ ≤ Deg N (fun v => d.fil (z v)) (ξ.degen d) := by
  obtain ⟨f, c, low, lim, hlow, le⟩ := exists_curves N z h
  have gr := fun n => (simple_toStrongCurve (Λ := Λ) (c n) (f n)).degen N z d
  exact le_Deg_of_tendsto N _ (((Fil.mapVal_lip _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (gr n).1.finDg) hlow fun n => ((le n).trans (finiteCurveDegree_le_totalDegree N z _ _)).trans (gr n).2

end TotalDegree
end HarderNarasimhan
end AbcFoundations
