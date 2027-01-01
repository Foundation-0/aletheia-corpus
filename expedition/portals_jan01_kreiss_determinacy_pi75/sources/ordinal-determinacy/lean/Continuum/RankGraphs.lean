import Continuum.FixedIndices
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

/-- The bound is chosen once for the entire rank. The additional predicate
and the critical point are chosen after it. -/
def Graphs (V J K : Z) (ρ δ α : UniversalDet.Ord) :=
  ∃ b : UniversalDet.Ord, b.toZFSet ∈ V ∧ α ≤ b ∧
    ∀ (Δ : UniversalDet.Ord → Z) (π : Z → Prop) (κ η ν : UniversalDet.Ord) (σ : Z → Z),
      ρ < κ → δ < κ → b < η → Tagged V Δ π κ η ν σ →
      graphOn (rankIn V η) σ ∈ V →
      (∀ x ∈ rankIn V η, x ∈ J → σ x ∈ J) →
      (∀ x ∈ rankIn V η, x ∈ K → σ x ∈ K) →
      graphOn (rankIn K α) σ ∈ K ∧ ∀ X ∈ K, X.rank ≤ α → graphOn X σ ∈ K

theorem rank_graphs (m : ModelsZF K) (s : K ⊆ V)
    (u : ModelsZF J) (t : J ⊆ K) (d : δ.toZFSet ∈ J) (ap : Approx.Property V J δ)
    (i : Κ ∈ K) (a : A₀ ∈ K) (x : X ∈ J) (y : lists V Κ X ∈ K)
    (l : Lists K (lists V Κ X) (rankIn K α)) : Graphs V J K ρ δ α := by
  obtain ⟨F,f,w,c⟩ := l
  have a' := m.rank_mem a
  have b := Width.max_mem a (Width.max_mem (m.rankOrdinal (t x))
    (Width.max_mem (m.rankOrdinal y) (m.rankOrdinal f)))
  refine ⟨_,s b,le_max_left _ _,?_⟩
  intro Δ π κ η ν σ low high pad e z j k
  simp only [max_lt_iff] at pad
  obtain ⟨h,h₁,h₂,h₃⟩ := pad
  have r : rankIn K α ∈ rankIn V η := rankIn_iff.mpr ⟨s a',(rankIn_le _ _).trans_lt h⟩
  have p : X ∈ rankIn V η := rankIn_iff.mpr ⟨s (t x),h₁⟩
  have q : lists V Κ X ∈ rankIn V η := rankIn_iff.mpr ⟨s y,h₂⟩
  have g : F ∈ rankIn V η := rankIn_iff.mpr ⟨s f,h₃⟩
  have hg := fixed_indices u (fun _ b => s (t b)) ap d e high z j x h₁
  have fix' (b) (z : b ∈ Κ) : σ b = b := by
    obtain ⟨β,y,rfl⟩ := Ordinal.mem_toZFSet_iff.mp z
    exact e.jump.1 _ (y.trans low)
  have gl := list_graph m e.elem e.source e.target (e.ordinal (low.trans e.src)) p q
    (e.jump.1 _ low) fix' i (t x) (k _ p (t x)) y (k _ q y) (t hg)
  have full := enumerated_graph m e.elem e.source e.target r g w c a' (k _ r a') y f (k _ g f) gl
  exact ⟨full,fun _ z bound => m.restrictGraph full z fun _ hz =>
    rankIn_iff.mpr ⟨m.trans _ z hz,(rank_lt_of_mem hz).trans_le bound⟩⟩

theorem graphs (v : ModelsZF V) (c : Setup V J₀ Κ)
    (h : Search.Code.Describes L₀ V E₀) (o : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V → i.toZFSet ∈ J₀)
    (m : ModelsZF (world V J₀ Κ)) (l : Ω₀ ≤ ρ) (u : ModelsZF J₀) (d : δ.toZFSet ∈ J₀)
    (ap : Approx.Property V J₀ δ) (a : A₀ ∈ V) :
    Graphs V J₀ (world V J₀ Κ) ρ δ α := by
  obtain ⟨β,b,w⟩ := rank_enumeration v c h o m l a
  exact rank_graphs m subset u c.inside d ap (c.world_ord c.width) (c.world_ord a)
    (u.rank_mem (o _ b)) (part_in b (c.family_in b)) w

theorem both_graphs (v : ModelsZFC V) (cnt : (V : Set Z).Countable)
    (u : UnboundedExtendibles V) (a : Next V Ω₀ α) (b : Next V α β) :
    ∃ d : UniversalDet.Ord, d.toZFSet ∈ V ∧ ∀ i : UniversalDet.Ord, i.toZFSet ∈ V →
      Graphs V (Berkeley.N V).carrier (listModel V α) α d i ∧
      Graphs V (Berkeley.N V).carrier (listModel V β) β d i := by
  obtain ⟨j,d,h,ap⟩ := berkeley_input v cnt u
  obtain ⟨p,q⟩ := list_models v a b
  have o (i : UniversalDet.Ord) (k : i.toZFSet ∈ V) := Berkeley.ordinals v.1 k (isOrdinal_toZFSet _)
  exact ⟨_,Berkeley.sub V h,fun _ z =>
    ⟨graphs v.1 (auxiliary v.1 a.mem) (Berkeley.describes v.1) o p.ground p.infinite j h ap z,
     graphs v.1 (auxiliary v.1 b.mem) (Berkeley.describes v.1) o q.ground q.infinite j h ap z⟩⟩
end
end CanonicalContinuum.Long
