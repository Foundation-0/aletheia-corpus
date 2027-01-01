import Continuum.SmallProducts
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
open CanonicalContinuum.Gap CanonicalContinuum.Coding CanonicalContinuum.Matrix
variable {ρ μ : UniversalDet.Ord} {n : ℕ} {s₁ : Strategy (Letter X)}
local notation "Κ" => ρ.toZFSet

def AppendTest (L X i z q : Z) := ∃ p ∈ L, ∃ x ∈ X, z = pair p x ∧
  pair i x ∈ q ∧ (∀ t ∈ p, t ∈ q) ∧ ∀ t ∈ q, t = pair i x ∨ t ∈ p

theorem append_iff : AppendTest L X i z q ↔
    ∃ p ∈ L, ∃ x ∈ X, z = pair p x ∧ q = insert (pair i x) p := by
  constructor
  · rintro ⟨p,a,x,b,rfl,h,j,w⟩
    refine ⟨p,a,x,b,rfl,?_⟩
    ext t
    rw [mem_insert_iff]
    exact ⟨w _,by rintro (rfl|k); exact h; exact j _ k⟩
  rintro ⟨p,a,x,b,rfl,rfl⟩
  exact ⟨p,a,x,b,rfl,mem_insert_iff.mpr (.inl rfl),fun _ k => mem_insert_iff.mpr (.inr k),
    fun _ k => mem_insert_iff.mp k⟩

theorem append_map (m : ModelsZF V) (a : X ∈ V) (n : ℕ) :
    Lists V (prod (FixedLength V X (natZ n)) X) (FixedLength V X (natZ (n+1))) := by
  let D := FixedLength V X (natZ n)
  let E := FixedLength V X (natZ (n+1))
  let F := filterPairs (prod (prod D X) E) (AppendTest D X (natZ n))
  have d : D ∈ V := fixed_mem m a (natZ_mem m _)
  have e : E ∈ V := fixed_mem m a (natZ_mem m _)
  have f : F ∈ V := by
    let w := fun i : Fin 3 => some (some (some i))
    have r : Expressible (fun _ (v : Three (Fin 3) → Z) =>
        AppendTest (v (w 0)) (v (w 1)) (v (w 2)) (v (some none)) (v none)) := by
      unfold AppendTest; firstOrder
    obtain ⟨φ,k⟩ := r
    have u : InModel V ![D,X,natZ n] := by
      intro i; fin_cases i; exact d; exact a; exact natZ_mem m _
    have h := m.product (m.product d a) e
    apply m.filter h _ _ u φ
    exact fun _ i _ j _ t => k _ m.trans (fun _ => False) _ (((u.cons (m.trans _ h t)).cons i).cons j)
  refine ⟨_,f,?_,?_⟩
  · intro p x y h i
    obtain ⟨_,_,_,_,rfl,rfl⟩ := append_iff.mp (pair_filterPairs.mp h).2
    obtain ⟨_,_,_,_,w,rfl⟩ := append_iff.mp (pair_filterPairs.mp i).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w
    rfl
  intro q h
  have k := (mem_sep.mp h).2
  obtain ⟨x,l,v⟩ := (isFunc_iff.mp k).2.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))
  have c : natZ n ⊆ natZ (n+1) := (isOrdinal_toZFSet _).isTransitive _
    (natZ_lt.mpr (Nat.lt_succ_self n))
  have p := fixed_of m a (take_function k c)
  have y := pair_mem_prod.mpr ⟨p,l⟩
  refine ⟨_,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y,h⟩,_,p,x,l,rfl,v,
    fun _ z => by unfold takeBelow filterPairs at z; exact (mem_sep.mp z).1,?_⟩⟩
  intro t i
  obtain ⟨j,b,u,_,rfl⟩ := mem_prod.mp (k.1 i)
  obtain ⟨j,r,rfl⟩ := natZ_cases b
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with rfl|w
  · exact .inl (pair_inj.mpr ⟨rfl,isFunc_unique k i v⟩)
  exact .inr (take_pair.mpr ⟨i,natZ_lt.mpr w⟩)

theorem fixed_list (m : ModelsZF V) (k : Κ ∈ V) (l : Ω₀ ≤ ρ)
    (a : X ∈ V) (x : Lists V Κ X) (n : ℕ) : Lists V Κ (FixedLength V X (natZ n)) := by
  induction n with
  | zero =>
    have s : FixedLength V X (natZ 0) ⊆ Κ := by
      intro p i
      have h : p = ∅ := by
        ext z
        constructor
        · intro t
          obtain ⟨_,b,_,_,_⟩ := mem_prod.mp ((mem_sep.mp i).2.1 t)
          obtain ⟨n,u,_⟩ := natZ_cases b
          omega
        simp
      rw [h]
      simpa [natZ] using (show natZ 0 ∈ Κ from sub l (natZ_in_omega 0))
    exact (Lists.idle m k).adjust (fun _ i => i) s
  | succ n ih =>
    have d := fixed_mem m a (natZ_mem m n)
    exact (list_product m k l d a ih x).chain (append_map m a n) m k (m.product d a)
      (fixed_mem m a (natZ_mem m _))

end
end CanonicalContinuum.Referee
