import V3Reflection.DirectCodes
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
variable {x y : Play (Letter K)} (s : W₀ ⊆ K)

open Classical
local notation "O" => natZ 0
local notation "E₂" => rounds Seat.first
local notation "O₂" => rounds Seat.second
variable {F₁ : Strategy (Letter K)}

local notation "I₀" => programs M
local notation "P₀" => Positions M W₀
local notation "B₀" => Book M
theorem adj_code (i j : ι) : Expressible (fun _ v => v i = insert (v j) (v j)) := by
  let P := fun (_ : Z) (v : ι → Z) =>
    v j ∈ v i ∧ (∀ a ∈ v j, a ∈ v i) ∧ ∀ a ∈ v i, a = v j ∨ a ∈ v j
  have h : Expressible P := by unfold P;firstOrder
  apply Block.change h
  intro _ v
  constructor
  · rintro ⟨a,b,c⟩
    ext x
    rw [mem_insert_iff]
    exact ⟨c x,fun h => h.elim (fun e => e.symm ▸ a) (b x)⟩
  intro e
  unfold P
  rw [e]
  exact ⟨mem_insert _ _,fun _ => mem_insert_of_mem _,fun _ => mem_insert_iff.mp⟩

theorem program_code (w p h a b t : ι) (i : Seat) :
    Expressible (fun _ v => programRule (v w) (v p) (v h) (v a) (v b) (v t) i) := by
  cases i <;> unfold programRule <;> simp only [isFirst,ite_true,Bool.false_eq_true,ite_false] <;> firstOrder
  apply adj_code

def Entry (w K R S y f z : Z) :=
  ∀ n ∈ w, ∀ i ∈ w, pair n i ∈ f → ∃ a ∈ K, pair n a ∈ z ∧
    ∃ j ∈ w, (pair j i ∈ R ∧ pair j a ∈ y) ∨ (pair j i ∈ S ∧ a = j)

theorem entry_iff (h : IsFunc W₀ K z) :
    Entry W₀ K E₂ O₂ (playZ x) (tape f) z ↔ playZ (enum s x ∘ f) = z := by
  obtain ⟨q,rfl⟩ := isFunc_iff_play.mp h
  constructor
  · intro e
    apply congrArg playZ
    funext n
    obtain ⟨a,_,j,i,k,r⟩ := e _ (natZ_in_omega n) _ (natZ_in_omega (f n)) ((tape_eq _ _).mpr rfl)
    obtain rfl := (at_nat q n).mp j
    obtain ⟨i,rfl⟩ := omegaZ_cases k
    rw [Function.comp_apply]
    rcases r with ⟨b,d⟩|⟨b,d⟩
    · rw [← natZ_inj.mp ((rounds_at .first _ _).mp b),playerIndex,enum,even]
      exact Subtype.ext ((at_nat _ _).mp d)
    rw [← natZ_inj.mp ((rounds_at .second _ _).mp b),playerIndex,enum,odd]
    exact Subtype.ext d.symm
  intro e n h i _ b
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  obtain rfl := (tape_eq _ _).mp b
  rw [← e]
  refine ⟨_,(enum s x (f n)).property,(at_nat _ _).mpr rfl,?_⟩
  rcases Nat.even_or_odd (f n) with ⟨j,a⟩|⟨j,a⟩
  · rw [← two_mul] at a
    rw [a,enum,even]
    exact ⟨_,natZ_in_omega j,.inl ⟨(rounds_at .first _ _).mpr rfl,(at_nat _ _).mpr rfl⟩⟩
  rw [a,enum,odd]
  exact ⟨_,natZ_in_omega j,.inr ⟨(rounds_at .second _ _).mpr rfl,rfl⟩⟩

def Generates (w K R S I y Y : Z) :=
  (∀ z ∈ Y, IsFunc w K z ∧ ∃ f ∈ I, Entry w K R S y f z) ∧
    ∀ f ∈ I, ∃ z ∈ Y, Entry w K R S y f z

theorem generates_iff (m : ModelsZF M) :
    Generates W₀ K E₂ O₂ I₀ (playZ x) Y ↔ Y = words s x := by
  constructor
  · rintro ⟨a,b⟩
    ext z
    rw [word_eq]
    constructor
    · intro t
      obtain ⟨h,p,j,d⟩ := a z t
      obtain ⟨f,c,rfl⟩ := (recursive m).mp j
      exact ⟨f,c,(entry_iff s h).mp d⟩
    rintro ⟨f,c,rfl⟩
    obtain ⟨z,i,v⟩ := b _ ((recursive m).mpr ⟨f,c,rfl⟩)
    exact ((entry_iff s (a _ i).1).mp v).symm ▸ i
  rintro rfl
  constructor
  · intro z a
    obtain ⟨f,c,rfl⟩ := (word_eq s).mp a
    exact ⟨play_isFunc _,_,(recursive m).mpr ⟨f,c,rfl⟩,(entry_iff s (play_isFunc _)).mpr rfl⟩
  intro p a
  obtain ⟨f,c,rfl⟩ := (recursive m).mp a
  exact ⟨_,(word_eq s).mpr ⟨f,c,rfl⟩,(entry_iff s (play_isFunc _)).mpr rfl⟩

theorem generates_code (w k r t i y a : ι) :
    Expressible (fun _ v => Generates (v w) (v k) (v r) (v t) (v i) (v y) (v a)) := by
  unfold Generates Entry;firstOrder

def Test (w K R S I P H Y y p B C : Z) (i : Seat) :=
  ∀ f ∈ I, ∃ t ∈ I, programRule w P H p f t i ∧
    ∃ a ∈ Y, ∃ b ∈ Y, Entry w K R S y f a ∧ Entry w K R S y t b ∧
      (if isFirst i then (a ∈ C ↔ b ∉ B) else (a ∈ B ↔ b ∈ C))

theorem test_code (w k r t j d h a y p b c : ι) (i : Seat) :
    Expressible (fun _ v => Test (v w) (v k) (v r) (v t) (v j) (v d) (v h)
      (v a) (v y) (v p) (v b) (v c) i) := by
  cases i <;> unfold Test Entry programRule <;>
    simp only [isFirst,ite_true,Bool.false_eq_true,ite_false] <;> firstOrder
  apply adj_code

theorem acts_iff (m : ModelsZF M) (c : Computable g) (i : Seat) :
    Test W₀ K E₂ O₂ I₀ P₀ B₀ (words s x) (playZ x) (tape g) B C i ↔
      Signed s x i (readProgram g) B C := by
  have u : Computable (readProgram g) := c.comp d_prim.to_comp
  constructor
  · intro t f a
    obtain ⟨z,j,q,b,k,l,r,d,w,e⟩ := t _ ((recursive m).mpr ⟨f,a,rfl⟩)
    obtain ⟨z,_,rfl⟩ := (recursive m).mp j
    obtain rfl := (rule_iff m i _ _ _).mp q
    have valid (p) (h : p ∈ words s x) : IsFunc W₀ K p := by
      obtain ⟨_,_,rfl⟩ := (word_eq s).mp h;exact play_isFunc _
    obtain rfl := (entry_iff s (valid _ k)).mp d
    obtain rfl := (entry_iff s (valid _ r)).mp w
    cases i <;> exact e
  intro h q j
  obtain ⟨f,a,rfl⟩ := (recursive m).mp j
  obtain ⟨l,r⟩ := outputs s u a x i
  refine ⟨_,(recursive m).mpr ⟨_,recursive_output u a i,rfl⟩,(rule_iff m _ _ _ _).mpr rfl,
    _,l,_,r,(entry_iff s (play_isFunc _)).mpr rfl,(entry_iff s (play_isFunc _)).mpr rfl,?_⟩
  cases i <;> exact h f a

theorem absolute (m : ModelsZF M) (d : ModelsZF D) (i : Seat) :
    Test W₀ K E₂ O₂ I₀ P₀ B₀ Y u p B C i ↔
    Test W₀ K E₂ O₂ (programs D) (Positions D W₀) (Book D) Y u p B C i := by
  rw [abstracted m d,positions_eq m d d.omega_mem m.omega_mem,book_eq m d]
end Direct

end
end V3Reflection
