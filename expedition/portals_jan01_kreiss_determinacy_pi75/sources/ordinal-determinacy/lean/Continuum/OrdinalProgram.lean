import Continuum.OrdinalNode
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

def Child (H r i x : Z) := ∃ s ∈ r, pair (pair s i) x ∈ H

def Action (M H r t i j k l x : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, Child H r i a ∧ Child H r j b ∧
    Child H r k c ∧ Child H r l d ∧ Named M t a b c d x

def Instruction (M K F H r i x : Z) :=
  (x ∈ K ∧ Number F i (natZ 0) x) ∨ ∃ t ∈ K, ∃ j ∈ K, ∃ k ∈ K, ∃ l ∈ K, ∃ h ∈ K,
    Node K F i t j k l h ∧ Action M H r t j k l h x

def Valid (M K F H : Z) :=
  ∀ r ∈ M, ∀ i ∈ K, ∀ x ∈ M, pair (pair r i) x ∈ H → Instruction M K F H r i x

def Computes (M K F i x : Z) := ∃ H ∈ M, Valid M K F H ∧ ∃ r ∈ M, pair (pair r i) x ∈ H

theorem child_code (h r i x : ι) : Expressible (fun _ v =>
    Child (v h) (v r) (v i) (v x)) := by
  unfold Child
  apply Expressible.bounded
  apply Limit.pair_link

theorem action_code (h r t a b c d x : ι) : Expressible (fun M v =>
    Action M (v h) (v r) (v t) (v a) (v b) (v c) (v d) (v x)) := by
  unfold Action
  iterate 4 apply Expressible.bound
  iterate 4 apply Expressible.conj (child_code _ _ _ _)
  apply named_code

theorem atom_code (f i x : ι) :
    Expressible (fun _ v => Number (v f) (v i) (natZ 0) (v x)) := by
  have h : Expressible (fun M (v : ι → Z) =>
      ∃ z ∈ M, z = natZ 0 ∧ Number (v f) (v i) z (v x)) := by
    apply Expressible.bound
    exact (number_code 0 _).conj (number_expr _ _ _ _)
  obtain ⟨φ,p⟩ := h
  refine ⟨φ,fun M m S v u => (p M m S v u).trans ?_⟩
  constructor
  · rintro ⟨_,_,rfl,e⟩; exact e
  exact fun e => ⟨_,fst_in m (snd_in m (m _ (u f) e)),rfl,e⟩

theorem instruction_code (k f h r i x : ι) : Expressible (fun M v =>
    Instruction M (v k) (v f) (v h) (v r) (v i) (v x)) := by
  unfold Instruction
  apply Expressible.disj ((Expressible.member _ _).conj (atom_code _ _ _))
  iterate 5 apply Expressible.bounded
  exact (node_expr _ _ _ _ _ _ _ _).conj (action_code _ _ _ _ _ _ _ _)

theorem computes_code (k f i x : ι) : Expressible (fun M v =>
    Computes M (v k) (v f) (v i) (v x)) := by
  unfold Computes Valid
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.boundedAll
    apply Expressible.univ
    exact (Limit.pair_link _ _ _ _).impl (instruction_code _ _ _ _ _ _)
  apply Expressible.bound
  apply Limit.pair_link

theorem computes_unique (m : ModelsZF M) (v : UniqueValues F) (l : i ∈ K)
    (p : Computes M K F i x) (q : Computes M K F i y) : x = y := by
  obtain ⟨H,h,u,r,a,e⟩ := p
  obtain ⟨G,g,w,s,b,t⟩ := q
  induction r using ZFSet.inductionOn generalizing i x y s with
  | _ r ih =>
    have k := snd_in m.trans (m.trans _ h e)
    have j := snd_in m.trans (m.trans _ g t)
    have child {z x' y' : Z} (f : z ∈ K) (p : Child H r z x') (q : Child G s z y') : x' = y' := by
      obtain ⟨r',r₀,r₁⟩ := p
      obtain ⟨s',s₀,s₁⟩ := q
      exact ih r' r₀ f (m.trans _ a r₀) r₁ s' (m.trans _ b s₀) s₁
    rcases u _ a _ l _ k e with ⟨_,z⟩|⟨_,_,_,l₁,_,l₂,_,l₃,_,l₄,z,_,_,_,_,_,_,_,_,a₁,b₁,c₁,d₁,e₁⟩ <;>
      rcases w _ b _ l _ j t with ⟨_,z'⟩|⟨_,_,_,_,_,_,_,_,_,_,z',_,_,_,_,_,_,_,_,a₂,b₂,c₂,d₂,e₂⟩
    · exact (number_unique v z z').2
    · exact (no_atom v z z' e₂).elim
    · exact (no_atom v z' z e₁).elim
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := node_unique v z z'
    obtain rfl := child l₁ a₁ a₂
    obtain rfl := child l₂ b₁ b₂
    obtain rfl := child l₃ c₁ c₂
    obtain rfl := child l₄ d₁ d₂
    exact named_unique e₂ e₁ k

end
end CanonicalContinuum.Referee
