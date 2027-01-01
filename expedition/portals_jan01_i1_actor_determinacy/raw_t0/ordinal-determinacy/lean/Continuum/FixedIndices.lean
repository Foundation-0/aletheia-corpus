import Continuum.ImagePairs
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
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

theorem fixed_indices (m : ModelsZF J) (s : J ⊆ V)
    (a : Approx.Property V J δ) (d : δ.toZFSet ∈ J)
    (e : Tagged V Δ π κ η ν σ) (l : δ < κ) (z : graphOn src σ ∈ V)
    (stable : ∀ x ∈ src, x ∈ J → σ x ∈ J)
    (x : X ∈ J) (b : X.rank < η) : graphOn X σ ∈ J := by
  have g : graphOn X σ ∈ V := e.model.restrictGraph z (s x)
    fun _ i => rankIn_iff.mpr ⟨s (m.trans _ x i),(rank_lt_of_mem i).trans b⟩
  apply a _ g
  · intro p h
    obtain ⟨y,i,rfl⟩ := mem_graphOn.mp h
    have j := m.trans _ x i
    exact m.ordered j (stable _ (rankIn_iff.mpr ⟨s j,(rank_lt_of_mem i).trans b⟩) j)
  rintro S h ⟨β,u,F,f,r⟩
  have c := m.rank_mem (m.trans _ d (Ordinal.toZFSet_mem_toZFSet_iff.mpr u))
  let T := Approx.projection J (rankIn J β) X F
  have w : T ∈ J := Approx.projection_internal m c x f
  have inc : T ⊆ prod (rankIn J β) X := by
    unfold T Approx.projection filterPairs
    exact ZFSet.sep_subset
  have j : T ∈ src := rankIn_iff.mpr ⟨s w,(rank_mono inc).trans_lt
    (rank_prod_lt e.lim ((rankIn_le _ β).trans_lt (u.trans (l.trans e.src))) b)⟩
  have small (i) (k : i ∈ rankIn J β) : σ i = i :=
    e.fixed (s (rankIn_iff.mp k).1) ((rankIn_iff.mp k).2.trans (u.trans l))
  rw [Approx.read_eq m e.source e.target e.elem small h r j]
  exact Approx.read_internal m h c w (stable _ j w)

theorem berkeley_input (m : ModelsZFC V) (cnt : (V : Set Z).Countable)
    (u : UnboundedExtendibles V) :
    ModelsZF (Berkeley.N V).carrier ∧
      ∃ d : UniversalDet.Ord, d.toZFSet ∈ (Berkeley.N V).carrier ∧
        Approx.Property V (Berkeley.N V).carrier d := by
  have w := unbounded_supercompacts m.1 u
  have c := Berkeley.canonical_of_supply m cnt w (Concrete.tower_theorem _ m cnt w)
  obtain ⟨β,_,b⟩ := u _ m.1.omega_mem
  obtain ⟨d,h,y⟩ := u _ b.2.1.1
  exact ⟨c.zf,d,c.ordinals _ y.2.1.1 (isOrdinal_toZFSet _),
    Berkeley.tower_approximation Concrete.tower_theorem V m cnt u _ y ⟨β,h,b⟩⟩
end
end CanonicalContinuum.Long
