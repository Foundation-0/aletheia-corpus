import Continuum.ArrayClosure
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

def Unpair (I X S F a b g z : Z) := ∃ p ∈ S, ∃ q ∈ S, z = pair p q ∧
  Row I X F g a p ∧ Row I X F g b q

theorem unpair_code (i x s f a b g z : ι) :
    Expressible (fun _ v => Unpair (v i) (v x) (v s) (v f) (v a) (v b) (v g) (v z)) := by
  unfold Unpair
  iterate 2 apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  exact (row_code _ _ _ _ _ _).conj (row_code _ _ _ _ _ _)

theorem array_product (m : ModelsZF M) (h : M ⊆ V) (i : I ∈ M) (x : X ∈ M)
    (s : Y₀ ∈ M) (a' : a ∈ I) (b' : b ∈ I) (n : b ≠ a)
    (f : F ∈ M) (d : Approx.Surjects I (prod I I) F) :
    Lists M Y₀ (prod Y₀ Y₀) := by
  let T := filterPairs (prod Y₀ (prod Y₀ Y₀)) (Unpair I X Y₀ F a b)
  have t : T ∈ M := by
    let w := fun j : Fin 6 => some (some (some j))
    exact filter_in m (m.product s (m.product s s))
      (unpair_code (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (some none) none)
      (show InModel M ![I,X,Y₀,F,a,b] by
        intro k; fin_cases k; exact i; exact x; exact s; exact f; exact m.trans _ i a'; exact m.trans _ i b')
      (fun _ _ _ => Iff.rfl)
  have u : ∀ p ∈ Y₀, IsFunc I X p := fun _ j => (lists_iff.mp j).2
  refine ⟨T,t,?_,?_⟩
  · intro g y z k l
    obtain ⟨_,_,v,_,w,rfl,r,t⟩ := pair_filterPairs.mp k
    obtain ⟨_,_,v',_,w',rfl,r',t'⟩ := pair_filterPairs.mp l
    exact pair_inj.mpr ⟨row_unique d a' (u _ v) (u _ v') r r',
      row_unique d b' (u _ w) (u _ w') t t'⟩
  intro z l
  obtain ⟨p,v,q,w,rfl⟩ := mem_prod.mp l
  have e : IsFunc I Y₀ (two I Y₀ a p q) := two_func v w
  have y : spread I X Y₀ F (two I Y₀ a p q) ∈ Y₀ :=
    lists_iff.mpr ⟨h (spread_mem m i x s f (two_mem m i s a' v w)),spread_func u d.1 e⟩
  exact ⟨_,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y,l⟩,p,v,q,w,rfl,
    spread_row d.1 e (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a',v⟩,.inl ⟨rfl,rfl⟩⟩),
    spread_row d.1 e (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b',w⟩,.inr ⟨n,rfl⟩⟩)⟩⟩

theorem array_values (m : ModelsZF M) (h : M ⊆ V) (i : I ∈ M) (x : X ∈ M)
    (s : Y₀ ∈ M) (a' : a ∈ I) : Lists M Y₀ X := by
  let T := filterPairs (prod Y₀ X) fun g z => pair a z ∈ g
  have t : T ∈ M := by
    have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      pair (v (some (some (some 0)))) (v none) ∈ v (some none)) := by firstOrder
    exact filter_in m (m.product s x) e (show InModel M (fun _ : Fin 1 => a) from
      fun _ => m.trans _ i a') (fun _ _ _ => Iff.rfl)
  refine ⟨T,t,?_,?_⟩
  · intro g y z k l
    have w := (pair_mem_prod.mp (pair_filterPairs.mp k).1).1
    exact isFunc_unique (lists_iff.mp w).2 (pair_filterPairs.mp k).2 (pair_filterPairs.mp l).2
  intro z l
  have k : two I X a z z ∈ Y₀ := lists_iff.mpr ⟨h (two_mem m i x a' l l),two_func l l⟩
  exact ⟨_,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,l⟩,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a',l⟩,.inl ⟨rfl,rfl⟩⟩⟩⟩

end
end CanonicalContinuum.Long
