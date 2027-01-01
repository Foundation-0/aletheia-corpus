import Continuum.UniformLabels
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

def Bit (I S F H k y : Z) := ∃ i ∈ I, ∃ j ∈ I, ∃ p ∈ S,
  Number F k i j ∧ pair i p ∈ H ∧ pair j y ∈ p

def spread (I X S F H : Z) := filterPairs (prod I X) (Bit I S F H)

def Row (I X F g i p : Z) := ∀ k ∈ I, ∀ j ∈ I, Number F k i j →
  ∀ y ∈ X, pair j y ∈ p ↔ pair k y ∈ g

theorem bit_code (i s f h k y : ι) :
    Expressible (fun _ v => Bit (v i) (v s) (v f) (v h) (v k) (v y)) := by
  unfold Bit
  iterate 3 apply Expressible.bounded
  apply Expressible.conj (number_expr _ _ _ _)
  firstOrder

theorem row_code (i x f g a p : ι) :
    Expressible (fun _ v => Row (v i) (v x) (v f) (v g) (v a) (v p)) := by
  unfold Row
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (number_expr _ _ _ _)
  firstOrder

theorem filter_in {i : Fin n → Z} {P₀ : Z → Z → Prop}
    {D₀ : Z → Env (Three (Fin n)) → Prop}
    (m : ModelsZF M) (a : A ∈ M) (e : Expressible D₀) (l : InModel M i)
    (p : ∀ x y z, D₀ M (bindVar y (bindVar x (bindVar z i))) ↔ P₀ x y) :
    filterPairs A P₀ ∈ M := by
  obtain ⟨φ,c⟩ := e
  apply m.filter a _ _ l φ
  exact fun _ x _ y _ t => (c _ m.trans (fun _ => False) _
    (((l.cons (m.trans _ a t)).cons x).cons y)).trans (p _ _ _)

theorem spread_mem (m : ModelsZF M) (i : I ∈ M) (x : X ∈ M) (s : S ∈ M)
    (f : F ∈ M) (h : H ∈ M) : spread I X S F H ∈ M := by
  let w := fun i : Fin 4 => some (some (some i))
  exact filter_in m (m.product i x) (bit_code (w 0) (w 1) (w 2) (w 3) (some none) none)
    (show InModel M ![I,S,F,H] by intro j; fin_cases j; exact i; exact s; exact f; exact h)
    (fun _ _ _ => Iff.rfl)

theorem read_bit (p₁ : UniqueValues F) (p₂ : UniqueValues H)
    (l : k ∈ I) (r : i ∈ I) (t : j ∈ I) (x : y ∈ X) (u : p ∈ S)
    (w : Number F k i j) (z : pair i p ∈ H) :
    pair k y ∈ spread I X S F H ↔ pair j y ∈ p := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,_,g,v,b⟩ := pair_filterPairs.mp h
    obtain ⟨rfl,rfl⟩ := number_unique p₁ w g
    obtain rfl := p₂ z v
    exact b
  exact fun b => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,x⟩,i,r,j,t,p,u,w,z,b⟩

theorem spread_func (s : ∀ p ∈ S, IsFunc I X p)
    (r : IsFunc I (prod I I) F) (w : IsFunc I S H) : IsFunc I X (spread I X S F H) := by
  refine ⟨by unfold spread filterPairs; exact sep_subset,?_⟩
  intro k l
  obtain ⟨a,u,v⟩ := (isFunc_iff.mp r).2.2 _ l
  obtain ⟨i,b,j,d,rfl⟩ := mem_prod.mp u
  obtain ⟨p,h,e⟩ := (isFunc_iff.mp w).2.2 _ b
  obtain ⟨x,z,t⟩ := (isFunc_iff.mp (s _ h)).2.2 _ d
  have g (y) (q : y ∈ X) := read_bit (isFunc_unique r) (isFunc_unique w) l b d q h v e
  refine ⟨x,(g x z).mpr t,?_⟩
  intro y q
  have f := (pair_mem_prod.mp (pair_filterPairs.mp q).1).2
  exact isFunc_unique (s _ h) ((g _ f).mp q) t

theorem spread_row (r : IsFunc I (prod I I) F) (w : IsFunc I S H) (e : pair i p ∈ H) :
    Row I X F (spread I X S F H) i p := by
  have a := pair_mem_prod.mp (w.1 e)
  intro k l j d v y x
  exact (read_bit (isFunc_unique r) (isFunc_unique w) l a.1 d x a.2 v e).symm

theorem row_unique (s : Approx.Surjects I (prod I I) F) (a : i ∈ I)
    (p₁ : IsFunc I X p) (q₁ : IsFunc I X q) (b : Row I X F g i p) (c : Row I X F g i q) :
    p = q := by
  have eq (j) (d : j ∈ I) (x) (v : x ∈ X) : pair j x ∈ p ↔ pair j x ∈ q := by
    obtain ⟨k,l,w⟩ := s.2 _ (pair_mem_prod.mpr ⟨a,d⟩)
    exact (b k l j d w x v).trans (c k l j d w x v).symm
  ext z
  constructor
  · intro y
    obtain ⟨i,u,x,v,rfl⟩ := mem_prod.mp (p₁.1 y)
    exact (eq i u x v).mp y
  intro y
  obtain ⟨i,u,x,v,rfl⟩ := mem_prod.mp (q₁.1 y)
  exact (eq i u x v).mpr y

end
end CanonicalContinuum.Long
