module

public import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas
public import AbcConjecture.Foundations.HadamardValuedLattices.RealUltralimit
import AbcConjecture.Foundations.HadamardValuedLattices.LatticeUltraproduct.MetricUltraproduct

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure RkLat.IsUltra {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, RkLat (L i)] (N : Type u) [RkLat N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  val_cls : ∀ a, val (cls a) = ulim 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), mass (L i) ≤ C
theorem RkLat.exists_ultra' {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, RkLat (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), mass (L i) ≤ C) :
    ∃ (N : Type u) (_ : RkLat N), Nonempty (RkLat.IsUltra 𝒰 L N) :=
  letI := LatticeUltraproduct.LatticeMetricUltraproduct.rkLat h
  ⟨LatticeUltraproduct.LatticeMetricUltraproduct 𝒰 L, this, ⟨⟨LatticeUltraproduct.LatticeMetricUltraproduct.cls 𝒰 L, LatticeUltraproduct.LatticeMetricUltraproduct.mk_surj, fun _ => rfl, C, h⟩⟩⟩
theorem RkLat.exists_ultra {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, RkLat (L i)] (C : ℝ)
    (h : ∀ i, mass (L i) ≤ C) : ∃ (N : Type u) (_ : RkLat N), Nonempty (RkLat.IsUltra 𝒰 L N) :=
  RkLat.exists_ultra' 𝒰 L C (.of_forall h)
namespace RkLat.IsUltra
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, RkLat (L i)] {N : Type u} [RkLat N]
  (U : RkLat.IsUltra 𝒰 L N)
theorem tendsto_val (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.val_cls a ▸ LatticeUltraproduct.tendsto_ultralimit_val hC a
theorem tendsto_rel (a b : ∀ i, L i) :
    Tendsto (fun i => ValLat.rel (a i) (b i)) 𝒰 (𝓝 (ValLat.rel (U.cls a) (U.cls b))) := by
  rw [ValLat.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_val a).sub (U.tendsto_val (a ⊓ b))
theorem tendsto_d1 (a b : ∀ i, L i) :
    Tendsto (fun i => ValLat.d1 (a i) (b i)) 𝒰 (𝓝 (ValLat.d1 (U.cls a) (U.cls b))) := by
  simpa only [ValLat.d1_eq] using (U.tendsto_rel a b).add (U.tendsto_rel b a)
theorem cls_le_cls {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => ValLat.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => ValLat.rel_of_le h ▸ U.tendsto_rel a b,
    fun h => ValLat.le_of_rel (tendsto_nhds_unique (U.tendsto_rel a b) h).le⟩
theorem cls_congr {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  ValLat.eq_of_d1 (tendsto_nhds_unique (U.tendsto_d1 a b) (LatticeUltraproduct.Near.of_eventuallyEq h))
theorem cls_top : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem cls_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendsto_mass : Tendsto (fun i => mass (L i)) 𝒰 (𝓝 (mass N)) := by
  have h := U.tendsto_val ⊤
  rwa [U.cls_top] at h
theorem exists_map {L' : I → Type u} [∀ i, RkLat (L' i)] {N' : Type u} [RkLat N'] (U' : RkLat.IsUltra 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.cls_le_cls.2 (squeeze_zero' (.of_forall fun _ => ValLat.rel_nonneg ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.cls_le_cls.1 hab).const_mul C))
    exact (sub_le_sub_left (ValLat.val_mono (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_val _).sub (U'.tendsto_val _))
    (((U.tendsto_val a).sub (U.tendsto_val (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end RkLat.IsUltra

end AbcFoundations
