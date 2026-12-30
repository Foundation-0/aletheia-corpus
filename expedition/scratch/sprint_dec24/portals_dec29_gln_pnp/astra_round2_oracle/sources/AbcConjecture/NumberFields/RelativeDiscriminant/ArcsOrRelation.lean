import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelSpecialisation
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.GenericPoint
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.RelationFromVanishing
import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
import AbcConjecture.NumberFields.TorusDescent.ChartAlgebra

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.Extra.Towers.Fibre (relationOfVanishing)
open AbcNumberFields.Extra.Towers.Fibre.GenericPoint (aeval_subst subst_algebraMap etaleAt_lift)
open AbcNumberFields.Extra.Towers.Fibre.ModelSpecialisation
  (etaleAt_of_algebraMap hasRelation_of_lowest hasRelation_mono)
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcVojtaHyperbolicity (ht)
open Height

namespace ArcsOrRelationOf

attribute [-instance] HahnSeries.powerSeriesAlgebra

def seriesEquiv (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def seriesPoint (k : Type) [Field k] : Point (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (seriesEquiv k).symm.toRingHom

variable {k : Type} [Field k]

theorem seriesPoint_val (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (seriesPoint k).A ∧
      (seriesPoint k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (seriesPoint k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (seriesPoint k).A) = seriesEquiv k f := rfl
  simp only [Point.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((seriesEquiv k).symm (seriesEquiv k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem seriesPoint_algebraMap (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (seriesPoint k).A ∧
      (seriesPoint k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using seriesPoint_val (PowerSeries.C r)

theorem map_aeval_of_algebraMap {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem ofPowerSeries_algebraMap (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem succ_le_of_step {b : ℕ} {G G' : ℕ → ℕ} (h : Four.Step b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, hfair⟩, h9⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := hfair y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [fair] at h1
    omega
  have hid : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have h29 : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le hid 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := h9 x
  omega

theorem tangent_of_basis {d : ℕ} {𝓛 : Locus (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (hv : IsTangentBasis 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = evalAt c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [AbcNumberFields.TorusTowers.pderiv_subst, aeval_subst]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := hv.2 b i hi
  calc ∑ l, c' b * v b l * evalAt c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, evalAt c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem hasRelation_of_arc {b : ℕ} {G G' : ℕ → ℕ} (hstep : Four.Step b G G')
    (hetale : EtaleParameters b G)
    [NumberField k] {d g : ℕ} {𝓛 : Locus (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.Size g) (hstate : IsState 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (hzero : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : Bounded g f) (hfa : aeval a f = 0) (hfγ : aeval γ f ≠ 0) :
    HasRelation (G' g) (G' g * height c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with hψdef
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    ofPowerSeries_algebraMap
  have hψℤ : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with hx'def
  have hx' : ∀ l, x' l ∈ (seriesPoint k).A ∧ (seriesPoint k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact seriesPoint_val (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := aeval_subst (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [subst_algebraMap, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (hzero i hi)
    rw [map_zero, map_aeval_of_algebraMap ψ hψ] at h
    rw [← key]
    exact h
  have het : EtaleAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    etaleAt_of_algebraMap _ c 𝓛.R x'
      (etaleAt_lift (seriesPoint k) c 𝓛.R a x' seriesPoint_algebraMap hx' hzero' hstate)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, hPrel⟩ := hetale g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (BoundedLaws.bounded_rename hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, map_aeval_of_algebraMap ψ hψℤ]
  rw [hy] at hPrel
  have hyA := seriesPoint_val (aeval γ f)
  have hyv : (seriesPoint k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, map_aeval_of_algebraMap (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact hfa
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    hfγ (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := hasRelation_of_lowest relationOfVanishing (seriesPoint k) seriesPoint_algebraMap
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv hPrel
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hGn := succ_le_of_step hstep g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast hGn
  refine hasRelation_mono hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * height c := rfl

end ArcsOrRelationOf

open ArcsOrRelationOf in
theorem arcsOrRelationOf : ArcsOrRelationOf := by
  intro harc b G G' hstep _ hetale k _ _ d g N 𝓛 c a v ξ hdb hsize hstate htan hξ
  classical
  by_cases hrel : HasRelation (G' g) (G' g * height c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, hzero⟩ := harc k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) hstate (tangent_of_basis htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra hne
  exact hrel (hasRelation_of_arc hstep hetale hdb hsize hstate γ (fun l => (hγ l).1) hzero (hξ i)
    hi hne)

end AbcNumberFields.Relative
