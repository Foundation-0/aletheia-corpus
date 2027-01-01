import V3Transfer.Matches
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

theorem family_lists (d₀ : Transport M V I) (x : NormalFamily M I X) :
    Lists V X (lifted M V I X) ∧ Lists V (lifted M V I X) X := by
  obtain ⟨F,f,⟨q,r⟩,n,_⟩ := d₀.bijection x
  exact ⟨⟨_,f,isFunc_unique q,r⟩,
    reverse_list d₀.tgt.1 (d₀.sub x.1) (d₀.family x).1 f q n⟩

theorem keep_family (d₀ : Secure M V κ) (x : NormalFamily M Λ X)
    (n : X.Nonempty) (l : κ ≤ δ) (d : Size M X δ) : Size V (lifted M V Λ X) δ := by
  have t := d₀.corr
  have m := t.tgt
  have v := m.1
  have s := t.sub x.1
  have y := (t.family x).1
  have z := d₀.same _ x.1 (fun _ k => mem_powers.mpr
    ⟨(x.2 _ k).internal,(x.2 _ k).onAlgebra⟩) n _ l d
  obtain ⟨a,b⟩ := family_lists t x
  refine ⟨z.mem,z.cover.chain a v z.mem s y,?_⟩
  intro α j f
  exact z.least _ j (f.chain b v (low v z.mem j) y s)

theorem keep_large (d₀ : Secure M V κ) (x : NormalFamily M Λ X) (l : Lists M X (powers M Λ)) :
    Lists V (lifted M V Λ X) (powers V Λ) := by
  have t := d₀.corr
  have v := t.tgt.1
  have h := t.sub (t.src.1.power _ t.mem)
  have y := (t.family x).1
  exact ((family_lists t x).2.chain (over t.sub l) v y (t.sub x.1) h).chain d₀.code v y h
    (v.power _ (t.sub t.mem))

theorem inject (m : ModelsZFC M) (x : X ∈ M) (y : Y ∈ M) (l : Lists M X Y) :
    ∃ F ∈ M, IsFunc Y X F ∧ Search.Code.Bounds.Injects Y X F := by
  obtain ⟨H,h,u,c⟩ := l
  have m₀ := m.1
  obtain ⟨F,f,q,p⟩ := choose m y x (f := fun i j => pair j i ∈ H) (by unfold Pred₂; zf) c
  exact ⟨_,f,q,(isFunc_iff.mp q).2.2,fun _ _ _ _ _ _ i j => u (p _ _ i) (p _ _ j)⟩

theorem antichain (m : ModelsZF M) (h : I ∈ M) (o : I.IsOrdinal) (x : NormalFamily M I X)
    (r : ∀ U ∈ X, AtRank M I U a) :
    ∀ U ∈ X, ∀ H ∈ X, ¬ Mitchell M I U H ∧ (U ≠ H → ¬ Boundary.Square M I I U H) := by
  have no (U) (i : U ∈ X) (H) (j : H ∈ X) (v : Mitchell M I U H) :=
    mem_irrefl a (increase m h o (x.2 _ i) (x.2 _ j) (r _ i) (r _ j) v)
  intro U i H j
  exact ⟨no _ i _ j,fun ne s => (Expanded.Strict.direction m o (x.2 _ i) (x.2 _ j) ne s).elim
    (no _ i _ j) (no _ j _ i)⟩

def FullFiber (D M I T a X : Z) := X ∈ M ∧
  ∀ U, U ∈ X ↔ OrdNormal M I U ∧ U ∩ powers D I = T ∧ AtRank M I U a

theorem FullFiber.normal (x : FullFiber D M I T a X) : NormalFamily M I X :=
  ⟨x.1,fun _ h => ((x.2 _).mp h).1⟩

theorem match_fiber (t₀ : Transport M V I) (s : D ⊆ M) (x : FullFiber D M I T a X) :
    FullFiber D V I T a (lifted M V I X) := by
  have p : powers D I ⊆ powers M I := fun _ u => upwards s u
  refine ⟨(t₀.family x.normal).1,?_⟩
  intro H
  rw [t₀.lifted_iff x.normal]
  constructor
  · rintro ⟨U,k,rfl⟩
    obtain ⟨u,e,r⟩ := (x.2 _).mp k
    exact ⟨t₀.up u,(t₀.trace u p).trans e,t₀.rank_up u r⟩
  rintro ⟨h,e,r⟩
  obtain ⟨U,u,rfl⟩ := t₀.onto h
  exact ⟨_,(x.2 _).mpr ⟨u,(t₀.trace u p).symm.trans e,(t₀.rank u).mp r⟩,rfl⟩

theorem exact_fiber_size (d₀ : Secure M V κ) (s : D ⊆ M) (x : FullFiber D M Λ T a X)
    (r : Expanded.Realized D M Λ T a) (l : κ ≤ δ) (d : Size M X δ) :
    ∃ Y, FullFiber D V Λ T a Y ∧ Bijection V Λ X Y ∧ Size V Y δ := by
  obtain ⟨U,u,e,z⟩ := r
  exact ⟨_,match_fiber d₀.corr s x,d₀.corr.bijection x.normal,keep_family d₀ x.normal
    ⟨_,(x.2 _).mpr ⟨u,e,z⟩⟩ l d⟩

end
end V3Transfer
