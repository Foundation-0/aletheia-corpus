import Continuum.TaggedStates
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
variable {π : Z → Prop}
local notation "o₀" => natZ 0
local notation "w₀" => omegaZ
local notation "Good" => WinningRule seat M w₀ o₀ X A
local notation "Pool" => Stock seat M X A Y
local notation "Σ₀" => states seat M X A Y
open CanonicalContinuum.Matrix

def Accept (b : Seat) (M w o X A Y P i j x : Z) :=
  ∃ B ∈ Y, ∃ h ∈ B, ∃ H ∈ Y, WinningRule b M w o X A B h H ∧
    ∃ r ∈ B, ∃ s ∈ B, ((i = o ∧ r = h) ∨ Tagged M B h H r i) ∧ Tagged M B h H s j ∧
      Message M H P r s x

theorem accept_code (b : Seat) (w o u a y p i j x : ι) :
    Expressible (fun M v => Accept b M (v w) (v o) (v u) (v a) (v y) (v p) (v i) (v j) (v x)) := by
  unfold Accept
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj (valid_code _ _ _ _ _ _ _ _)
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.disj
    · firstOrder
    apply tagged_code
  exact (tagged_code _ _ _ _ _).conj (message_code _ _ _ _ _)

def Line (b : Seat) (M w o X A Y L S z : Z) :=
  ∃ P ∈ L, ∃ i ∈ S, ∃ j ∈ S, ∃ x ∈ X, (∃ f ∈ M, ∃ g ∈ M, f = pair P i ∧
    g = pair j x ∧ z = pair f g) ∧ Accept b M w o X A Y P i j x

theorem line_code (b : Seat) (w o u a y l s z : ι) :
    Expressible (fun M v => Line b M (v w) (v o) (v u) (v a) (v y) (v l) (v s) (v z)) := by
  unfold Line
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply accept_code

def scripts (b : Seat) (M X A Y : Z) := M.sep
  (Line b M w₀ o₀ X A Y (space M (prod w₀ X)) (states b M X A Y))

theorem scripts_def (m : ModelsZF M) (o : ∀ x : Z, x.IsOrdinal → π x)
    (v : Def M π X) (a : Def M π A) (u : Def M π Y) (b : Seat) :
    Def M π (scripts b M X A Y) := by
  have w : Def M π w₀ := parameter m.omega_mem (o _ (isOrdinal_toZFSet _))
  have l := (w.product v m).power m
  have s := states_def m o v a u b
  have k : Class M π (scripts b M X A Y) := by
    have i : ∀ j, Def M π (![w₀,o₀,X,A,Y,space M (prod w₀ X),states b M X A Y] j) := by
      intro j; fin_cases j
      · exact w
      · exact zero_def m o
      · exact v
      · exact a
      · exact u
      · exact l
      exact s
    apply ((Pred.of_code m (line_code b (some 0) (some 1) (some 2) (some 3)
      (some 4) (some 5) (some 6) none)).constants i).change
    intro x h
    exact ⟨fun t => mem_sep.mpr ⟨h (),t⟩,fun t => (mem_sep.mp t).2⟩
  apply k.capture m (m.product (m.product l.1 s.1) (m.product s.1 v.1))
  intro z j
  obtain ⟨_,_,p,_,i,_,q,_,x,⟨_,_,_,_,rfl,rfl,rfl⟩,_⟩ := mem_sep.mp j
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨p,i⟩,pair_mem_prod.mpr ⟨q,x⟩⟩

local notation "H₀" => scripts seat M X A Y

theorem entry (k : pair j x ∈ Weak.request Σ₀ X H₀ P i) :
    Accept seat M w₀ o₀ X A Y P i j x := by
  obtain ⟨_,P',_,i',_,j',_,x',_,⟨_,_,_,_,rfl,rfl,e⟩,a⟩ := mem_sep.mp (mem_sep.mp k).2
  obtain ⟨r,r'⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r'
  exact a

theorem enter (m : ModelsZF M) (v : X ∈ M) (l : List (Letter X)) (d : i ∈ Σ₀)
    (e : j ∈ Σ₀) (u : x ∈ X) (a : Accept seat M w₀ o₀ X A Y (posZ l) i j x) :
    pair j x ∈ Weak.request Σ₀ X H₀ (posZ l) i := by
  have p := posZ_internal m v l
  have i₀ := m.ordered p (mem_sep.mp d).1
  have j₀ := m.ordered (mem_sep.mp e).1 (m.trans _ v u)
  have sub : posZ l ⊆ prod w₀ X := by
    intro y b
    obtain ⟨i,h,x,k,rfl⟩ := mem_prod.mp ((posZ_isFunc l).1 b)
    exact pair_mem_prod.mpr ⟨(isOrdinal_toZFSet Ω₀).isTransitive _ (natZ_in_omega _) h,k⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨e,u⟩,mem_sep.mpr
    ⟨m.ordered i₀ j₀,_,in_space.mpr ⟨sub,p⟩,_,d,_,e,_,u,
      ⟨_,i₀,_,j₀,rfl,rfl,rfl⟩,a⟩⟩

end
end CanonicalContinuum.Referee
