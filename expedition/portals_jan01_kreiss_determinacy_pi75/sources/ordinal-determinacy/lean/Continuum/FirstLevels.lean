import Continuum.ListModels
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X

def InitialData (V K : Z) (ρ lam τ : UniversalDet.Ord) :=
  ModelsZF K ∧ K ⊆ V ∧ (Berkeley.N V).carrier ⊆ K ∧
  (∀ i : UniversalDet.Ord, i.toZFSet ∈ V ↔ i.toZFSet ∈ K) ∧
  (∀ f ∈ V, IsFunc ρ.toZFSet K f → f ∈ K) ∧ DC K ∧ HistoryDC K ρ ∧
  Next K Ω₀ lam ∧ Rows.Level K lam ∧ Next K ρ τ ∧ Rows.Level K τ ∧
  (∀ δ : UniversalDet.Ord, δ < τ → ∀ X ∈ K, ∀ F ∈ V, IsFunc δ.toZFSet X F → F ∈ K) ∧
  (∀ X ∈ K, Lists V ρ.toZFSet X → ∀ s : Strategy (Letter X), strategyZ s ∈ V → strategyZ s ∈ K) ∧
  (∀ δ : UniversalDet.Ord, δ < τ → ∀ A ∈ K, ∀ i, Wins V δ.toZFSet A i ↔ Weak.Can K δ.toZFSet A i) ∧
  ∀ X ∈ K, ∀ A ∈ K, ∀ i, Weak.Can K X A i → Wins V X A i

theorem ready (v : ModelsZFC V) (a : Next V Ω₀ α) (u : Next V ρ κ)
    (d : ListsFrom (listModel V ρ) V ρ) : InitialData V (listModel V ρ) ρ α κ := by
  have c := auxiliary v.1 (d.sub d.width)
  obtain ⟨f,g,h,k⟩ := d.two_levels a u
  refine ⟨d.ground,d.sub,c.inside,fun _ => ⟨c.world_ord,fun v => d.sub v⟩,d.closed,d.dc,
    d.histories d.width (Lists.idle v.1 (d.sub d.width)),f,g,h,k,?_,?_,?_,?_⟩
  · exact fun _ l _ x _ p j => d.graphs x
      (d.ground.trans _ h.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) p j (u.small _ l)
  · exact fun _ i l _ j => d.strategies i l j
  · exact fun _ l _ _ _ => d.small_referee
      (d.ground.trans _ h.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) (u.small _ l)
  exact fun _ x _ _ _ t => t.wins v d.sub d.plays x

theorem initial91 (v : ModelsZFC V) (a : Next V Ω₀ α) (b : Next V α β) (g : Next V β γ) :
    InitialData V (listModel V α) α α β ∧ InitialData V (listModel V β) β α γ ∧
    Next (listModel V β) α β := by
  obtain ⟨c,d⟩ := list_models v a b
  exact ⟨ready v a b c,ready v a g d,((d.successors a b g).2 (b.above v.1 a.mem).le).1⟩

def Test (φ : Form Empty) (V K : Z) :=
  (Holds V φ Empty.elim ↔ Psi K) ∧
    ∀ B, Prefixes K B → Class B ZFSet.IsOrdinal K → (UniversalOD B ↔ Holds V φ Empty.elim)

theorem test {φ : Form Empty} (s : Holds V φ Empty.elim ↔ Psi K) :
    Test φ V K :=
  ⟨s,fun _ p h => (p.exact_test h).trans s.symm⟩

theorem two_sentences : ∃ φ ψ : Form Empty, ∀ V, ModelsZF V → ∀ α β, Next V Ω₀ α → Next V α β →
    Test φ V (listModel V α) ∧ Test ψ V (listModel V β) := by
  obtain ⟨f,g,p⟩ := widths
  obtain ⟨L₁,w⟩ := world_language Berkeley.language f
  obtain ⟨L₂,z⟩ := world_language Berkeley.language g
  let sentence := fun L : Language => L.restrict psiFormula
  refine ⟨sentence L₁,sentence L₂,?_⟩
  intro V m α β a b
  obtain ⟨t,u⟩ := p V m α β a b
  obtain ⟨M,N⟩ := zf m a b
  have v : InModel V (Empty.elim : Empty → Z) := fun i => i.elim
  have k := w V (Berkeley.N V) _ (auxiliary m a.mem) (Berkeley.describes m) t
  have l := z V (Berkeley.N V) _ (auxiliary m b.mem) (Berkeley.describes m) u
  exact ⟨test ((Language.holds_restrict k psiFormula _ v).trans (psi_iff M)),
    test ((Language.holds_restrict l psiFormula _ v).trans (psi_iff N))⟩

end
end CanonicalContinuum.Long
