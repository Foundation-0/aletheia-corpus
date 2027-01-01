import V3Main.Combined
namespace V3Becker
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
open UniversalDet.Measure UniversalDet.TA UniversalDet.Boundary V3Reflection
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => κ.toZFSet
local notation "T₀" => Fixed M x

theorem contains_bits (m : ModelsZF D) (a₀ : Ω₀ ≤ α) :
    Cantor D ⊆ CountableIn D α.toZFSet := by
  intro A h
  obtain ⟨e,b⟩ := mem_powers.mp h
  have r : IsFunc W₀ W₀ (graphOn W₀ id) := graph_fn (fun _ a => a)
  apply count_of_lists m e (fun _ i => sub a₀ (b i))
  exact ⟨_,graph_mem m m.omega_mem (by unfold id; model),isFunc_unique r,
    fun _ i => ⟨_,b i,pair_graphOn.mpr ⟨b i,rfl⟩⟩⟩

theorem no_relabel (m : ModelsZF D) (a₀ : Ω₀ ≤ α) (a : AD D) :
    ¬ Wellorderable D (CountableIn D α.toZFSet) := by
  rintro ⟨L,l,o,F,f,_,g⟩
  apply V3Main.no_real_order m a
  let r := fun i => ev F i ∩ W₀
  have w := m.omega_mem
  have u : Fn D r := by unfold r; model
  refine ⟨L,l,o,_,graph_mem m l u,graph_fn (fun i h => mem_powers.mpr
    ⟨u.val (m.trans _ l h),fun _ b => (mem_inter.mp b).2⟩),?_⟩
  intro A e
  obtain ⟨i,h,b⟩ := g _ (contains_bits m a₀ e)
  refine ⟨i,h,?_⟩
  rw [ev_graph h]
  unfold r
  rw [b]
  exact ZFSet.ext fun _ => ⟨fun p => (mem_inter.mp p).1,
    fun p => mem_inter.mpr ⟨p,(mem_powers.mp e).2 p⟩⟩

end
end V3Becker
