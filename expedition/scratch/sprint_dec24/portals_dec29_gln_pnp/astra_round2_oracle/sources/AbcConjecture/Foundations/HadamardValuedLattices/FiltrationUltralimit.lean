module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit.Operations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

open HCone
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, RkLat (L i)] {N : Type u} [RkLat N]
def Fil.UniformlySquareIntegrable (𝒰 : Ultrafilter I) (x : ∀ i, Fil (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).clip A) ≤ ε
namespace RkLat.IsUltra
variable (U : RkLat.IsUltra 𝒰 L N)
theorem isFil_lim {x : ∀ i, Fil (L i)} (h : Fil.UniformlySquareIntegrable 𝒰 x) :
    IsFil fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := FilUltralimit.isFil_limStep U h
open Classical in
def lim (x : ∀ i, Fil (L i)) : Fil N :=
  if h : Fil.UniformlySquareIntegrable 𝒰 x then Fil.of (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.isFil_lim h) else 0
variable {x y : ∀ i, Fil (L i)}
theorem lim_step (h : Fil.UniformlySquareIntegrable 𝒰 x) (a : ℝ) : (U.lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [lim, dite_eq_left h]
private theorem isLim (h : Fil.UniformlySquareIntegrable 𝒰 x) : FilUltralimit.IsLim U x (U.lim x) := ⟨h, U.lim_step h⟩
private theorem lim_eq {z : Fil N} (h : FilUltralimit.IsLim U x z) : Fil.UniformlySquareIntegrable 𝒰 x ∧ U.lim x = z := ⟨h.ui, (U.isLim h.ui).unique h⟩
theorem lim_congr (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.lim x = U.lim y := by
  by_cases hx : Fil.UniformlySquareIntegrable 𝒰 x
  · exact (U.lim_eq ((U.isLim hx).congr h)).2.symm
  · have hy : ¬ Fil.UniformlySquareIntegrable 𝒰 y := fun hy => hx (FilUltralimit.HasUniformSquareTails.congr hy (h.mono fun _ e => e.symm))
    rw [lim, lim, dite_eq_right hx, dite_eq_right hy]
theorem tendsto_inner_lim (hx : Fil.UniformlySquareIntegrable 𝒰 x) (hy : Fil.UniformlySquareIntegrable 𝒰 y) :
    Tendsto (fun i => ip (x i) (y i)) 𝒰 (𝓝 (ip (U.lim x) (U.lim y))) := (U.isLim hx).tendsto_inner_of_isLim₂ (U.isLim hy)
theorem tendsto_dist (hx : Fil.UniformlySquareIntegrable 𝒰 x) (hy : Fil.UniformlySquareIntegrable 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := (U.isLim hx).tendsto_dist (U.isLim hy)
theorem tendsto_nrm (hx : Fil.UniformlySquareIntegrable 𝒰 x) : Tendsto (fun i => nrm (x i)) 𝒰 (𝓝 (nrm (U.lim x))) :=
  (U.isLim hx).tendsto_nrm
theorem tendsto_mean (hx : Fil.UniformlySquareIntegrable 𝒰 x) : Tendsto (fun i => (x i).mean) 𝒰 (𝓝 (U.lim x).mean) :=
  (U.isLim hx).tendsto_mean
theorem _root_.AbcFoundations.Fil.UniformlySquareIntegrable.of_bounded (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).clip A = x i) : Fil.UniformlySquareIntegrable 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
theorem _root_.AbcFoundations.Fil.UniformlySquareIntegrable.of_near (h : ∀ ε > 0, ∃ y, Fil.UniformlySquareIntegrable 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    Fil.UniformlySquareIntegrable 𝒰 x := FilUltralimit.HasUniformSquareTails.of_near h
theorem _root_.AbcFoundations.Fil.UniformlySquareIntegrable.of_law {L' : I → Type u} [∀ i, RkLat (L' i)] {x' : ∀ i, Fil (L' i)} (hx : Fil.UniformlySquareIntegrable 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).law = (x i).law) : Fil.UniformlySquareIntegrable 𝒰 x' := FilUltralimit.HasUniformSquareTails.of_law hx h
theorem _root_.AbcFoundations.Fil.UniformlySquareIntegrable.of_const_law {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).law = μ) :
    Fil.UniformlySquareIntegrable 𝒰 x := FilUltralimit.HasUniformSquareTails.of_const_law h
theorem lim_box (hx : Fil.UniformlySquareIntegrable 𝒰 x) (hy : Fil.UniformlySquareIntegrable 𝒰 y) :
    Fil.UniformlySquareIntegrable 𝒰 (fun i => x i ⊞₂ y i) ∧ U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y :=
  U.lim_eq ((U.isLim hx).box (U.isLim hy))
theorem lim_smul (hx : Fil.UniformlySquareIntegrable 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    Fil.UniformlySquareIntegrable 𝒰 (fun i => t i • x i) ∧ U.lim (fun i => t i • x i) = τ • U.lim x := U.lim_eq ((U.isLim hx).smul ht)
theorem lim_addConst (hx : Fil.UniformlySquareIntegrable 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    Fil.UniformlySquareIntegrable 𝒰 (fun i => (x i).addConst (c i)) ∧
      U.lim (fun i => (x i).addConst (c i)) = (U.lim x).addConst γ := U.lim_eq ((U.isLim hx).addConst hc)
theorem lim_ind (S : ∀ i, L i) :
    Fil.UniformlySquareIntegrable 𝒰 (fun i => Fil.ind (S i)) ∧ U.lim (fun i => Fil.ind (S i)) = Fil.ind (U.cls S) :=
  U.lim_eq (.ind U S)
theorem lim_const (c : ℝ) : Fil.UniformlySquareIntegrable 𝒰 (fun i => (Fil.const c : Fil (L i))) ∧
    U.lim (fun _ => Fil.const c) = Fil.const c := U.lim_eq (.const U c)
theorem lim_clip (hx : Fil.UniformlySquareIntegrable 𝒰 x) (A : ℝ≥0) : U.lim (fun i => (x i).clip A) = (U.lim x).clip A :=
  (U.lim_eq ((U.isLim hx).clip A)).2
theorem lim_mapVal {L' : I → Type u} [∀ i, RkLat (L' i)] {N' : Type u} [RkLat N'] (U' : RkLat.IsUltra 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hv : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : Fil.UniformlySquareIntegrable 𝒰 x) : Fil.mapVal F hV hT (U.lim x) = U'.lim fun i => Fil.mapVal (f i) (hv i) (ht i) (x i) :=
  (U'.lim_eq ((U.isLim hx).mapVal U' f hv ht F hV hT hF)).2.symm
theorem lim_of_map {L₀ : Type*} [RkLat L₀] (f : ∀ i, L₀ →o L i) (hv : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Fil L₀) :
    Fil.mapVal F hV hT z = U.lim fun i => Fil.mapVal (f i) (hv i) (ht i) z :=
  (U.lim_eq (.of_map f hv ht F hV hT hF z)).2.symm
theorem exists_fil (C : ℝ) (_h : ∀ i, mass (L i) ≤ C) : ∃ lim : (∀ i, Fil (L i)) → Fil N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).clip A) ≤ ε ∧ dist (y i) ((y i).clip A) ≤ ε) →
      ip (lim x) (lim y) = ulim 𝒰 (fun i => ip (x i) (y i)) ∧ lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.lim, fun x y h => ?_⟩
  have hx : Fil.UniformlySquareIntegrable 𝒰 x := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.1
  have hy : Fil.UniformlySquareIntegrable 𝒰 y := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.2
  exact ⟨(ultralimit_eq_of_tendsto₂ (U.tendsto_inner_lim hx hy)).symm, (U.lim_box hx hy).2, U.lim_step hx⟩
end RkLat.IsUltra

end AbcFoundations
