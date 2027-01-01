import Continuum.FirstLevels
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
variable {Q : Z} {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

theorem graph_by_pairs {r₀ : Z → Z → Prop} 
    (s : M.IsTransitive) (e : Elementary π M N σ) (a : A ∈ M)
    (h : filterPairs (prod A (σ A)) r₀ ∈ K)
    (eq : ∀ x ∈ A, ∀ y ∈ σ A, r₀ x y ↔ y = σ x) : graphOn A σ ∈ K := by
  suffices graphOn A σ = filterPairs (prod A (σ A)) r₀ by rwa [this]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hz
    have hy := (e.mem (s _ a hx) a).mp hx
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,(eq _ hx _ hy).mpr rfl⟩
  intro hz
  obtain ⟨p,x,y,rfl,_⟩ := mem_sep.mp hz
  obtain ⟨u,v⟩ := pair_mem_prod.mp p
  exact pair_graphOn.mpr ⟨u,(eq _ u _ v).mp (pair_filterPairs.mp hz).2⟩

def Entrywise (I X B G p q : Z) := IsFunc I B q ∧
  ∀ i ∈ I, ∀ x ∈ X, pair i x ∈ p → ∃ y ∈ B, pair x y ∈ G ∧ pair i y ∈ q

theorem entrywise_eq (e : Elementary π M N σ) (s : M.IsTransitive) (t : N.IsTransitive)
    (i : I ∈ M) (x : X ∈ M) (p : P ∈ M) (a : IsFunc I X P)
    (fix : σ I = I) (fix' : ∀ j ∈ I, σ j = j) :
    Entrywise I X (σ X) (graphOn X σ) P Q ↔ Q = σ P := by
  have w : IsFunc I (σ X) (σ P) := by
    have b : IsFunc (σ I) (σ X) (σ P) :=
      ((Expressible.mapping 0 1 2).transfer e s t ![I,X,P]
        (by intro n; fin_cases n; exact i; exact x; exact p)).mp a
    rwa [fix] at b
  have move (j) (u : j ∈ I) (b) (v : b ∈ X) (r : pair j b ∈ P) :
      pair j (σ b) ∈ σ P := by
    have j' : j ∈ M := s _ i u
    have b' : b ∈ M := s _ x v
    have f : pair (σ j) (σ b) ∈ σ P :=
      ((Expressible.link 0 1 2).transfer e s t ![j,b,P]
        (by intro n; fin_cases n; exact j'; exact b'; exact p)).mp r
    rwa [fix' _ u] at f
  constructor
  · rintro ⟨f,z⟩
    have share (j) (u : j ∈ I) : ∃ b, pair j b ∈ Q ∧ pair j b ∈ σ P := by
      obtain ⟨b,v,r⟩ := (isFunc_iff.mp a).2.2 _ u
      obtain ⟨y,_,d,l⟩ := z _ u b v r
      obtain rfl := (pair_graphOn.mp d).2
      exact ⟨_,l,move _ u _ v r⟩
    ext y
    constructor
    · intro q
      obtain ⟨j,u,b,_,rfl⟩ := mem_prod.mp (f.1 q)
      obtain ⟨b',r,h⟩ := share _ u
      rwa [isFunc_unique f q r]
    intro q
    obtain ⟨j,u,b,_,rfl⟩ := mem_prod.mp (w.1 q)
    obtain ⟨b',r,h⟩ := share _ u
    rwa [isFunc_unique w q h]
  rintro rfl
  exact ⟨w,fun j u b v r => ⟨_,(e.mem (s _ x v) x).mp v,
    pair_graphOn.mpr ⟨v,rfl⟩,move j u b v r⟩⟩

theorem list_graph (m : ModelsZF K) (e : Elementary π M N σ)
    (s : M.IsTransitive) (t : N.IsTransitive) (i : I ∈ M) (x : X ∈ M) (a : Y₀ ∈ M)
    (fix : σ I = I) (fix' : ∀ j ∈ I, σ j = j) (ki : I ∈ K) (kx : X ∈ K)
    (b : σ X ∈ K) (ka : Y₀ ∈ K) (kb : σ Y₀ ∈ K) (hg : graphOn X σ ∈ K) :
    graphOn Y₀ σ ∈ K := by
  have z : filterPairs (prod Y₀ (σ Y₀)) (Entrywise I X (σ X) (graphOn X σ)) ∈ K := by
    let c := fun n : Fin 4 => some (some (some n))
    have f : Expressible (fun _ (u : Three (Fin 4) → Z) =>
        Entrywise (u (c 0)) (u (c 1)) (u (c 2)) (u (c 3)) (u (some none)) (u none)) := by
      unfold Entrywise
      firstOrder
    exact filter_in m (m.product ka kb) f (show InModel K ![I,X,σ X,graphOn X σ] by
      intro n; fin_cases n; exact ki; exact kx; exact b; exact hg) (fun _ _ _ => Iff.rfl)
  exact graph_by_pairs s e a z fun p h _ _ =>
    entrywise_eq e s t i x (s _ a h) (lists_iff.mp h).2 fix fix'
end
end CanonicalContinuum.Long
