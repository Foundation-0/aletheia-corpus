import Continuum.OrdinalTags
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

def Number (F e a b : Z) := pair e (pair a b) ∈ F

def Node (K F e t i j k h : Z) :=
  ∃ u ∈ K, ∃ v ∈ K, ∃ w ∈ K, Number F e t w ∧ Number F w u v ∧
    Number F u i j ∧ Number F v k h

theorem number_expr (f e a b : ι) : Expressible (fun _ v =>
    Number (v f) (v e) (v a) (v b)) := by
  have h : Expressible (fun W (v : ι → Z) =>
      ∃ y ∈ W, y = pair (v a) (v b) ∧ pair (v e) y ∈ v f) := by firstOrder
  obtain ⟨φ,c⟩ := h
  refine ⟨φ,fun W m S v u => (c W m S v u).trans ?_⟩
  constructor
  · rintro ⟨_,_,rfl,hp⟩; exact hp
  exact fun hp => ⟨_,snd_in m (m _ (u f) hp),rfl,hp⟩

theorem node_expr (l f e t i j k h : ι) : Expressible (fun _ v =>
    Node (v l) (v f) (v e) (v t) (v i) (v j) (v k) (v h)) := by
  unfold Node
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.bounded
  exact (number_expr _ _ _ _).conj ((number_expr _ _ _ _).conj
    ((number_expr _ _ _ _).conj (number_expr _ _ _ _)))

theorem number_unique (v : UniqueValues F) (u : Number F i a b) (w : Number F i c d) :
    a = c ∧ b = d := pair_inj.mp (v u w)

theorem node_unique (v : UniqueValues F) (u : Node K F i a i₁ i₂ i₃ i₄)
    (w : Node K F i b j₁ j₂ j₃ j₄) : a = b ∧ i₁ = j₁ ∧ i₂ = j₂ ∧ i₃ = j₃ ∧ i₄ = j₄ := by
  obtain ⟨_,_,_,_,_,_,r,s,p,q⟩ := u
  obtain ⟨_,_,_,_,_,_,r',s',p',q'⟩ := w
  obtain ⟨rfl,rfl⟩ := number_unique v r r'
  obtain ⟨rfl,rfl⟩ := number_unique v s s'
  exact ⟨rfl,(number_unique v p p').1,(number_unique v p p').2,number_unique v q q'⟩

theorem no_atom (v : UniqueValues F) (u : Number F i (natZ 0) x)
    (w : Node K F i t i₁ i₂ i₃ i₄) (h : Named M t a b c d y) : False := by
  obtain ⟨_,_,_,_,_,_,r,_⟩ := w
  exact named_nonzero h (number_unique v r u).1

def Full (K F : Z) := ∀ x ∈ K, ∀ y ∈ K, ∃ e ∈ K, Number F e x y

theorem chart_full (m : ModelsZF M) (l : K ∈ M) (g : Chart M K F) :
    Full K F ∧ UniqueValues F := by
  obtain ⟨_,_,s,r⟩ := (chart_iff m l).mp g
  refine ⟨?_,isFunc_unique r.1.2.1⟩
  intro x a y b
  obtain ⟨i,i',p⟩ := r.2 _ (pair_mem_prod.mpr ⟨a,b⟩)
  exact ⟨i,s i',p⟩

theorem Full.node (v : Full K F) (u : t ∈ K) (a : i₁ ∈ K) (b : i₂ ∈ K)
    (c : i₃ ∈ K) (d : i₄ ∈ K) : ∃ e ∈ K, Node K F e t i₁ i₂ i₃ i₄ := by
  obtain ⟨x,h,p⟩ := v _ a _ b
  obtain ⟨y,j,q⟩ := v _ c _ d
  obtain ⟨z,k,r⟩ := v _ h _ j
  obtain ⟨e,l,s⟩ := v _ u _ k
  exact ⟨e,l,_,h,_,j,_,k,s,r,p,q⟩

end
end CanonicalContinuum.Referee
