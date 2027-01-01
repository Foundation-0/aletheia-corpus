import Continuum.LowClubReader
namespace CanonicalContinuum.Low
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}
open CanonicalContinuum.Algebras
variable {ξ θ χ : Form (Fin 2)}
def ReadJ (χ ξ : Form (Fin 2)) (H x : Z) :=
  ∃ d ∈ H, Listing.OrdinalTest d ∧ ∃ C ∈ H, Holds H χ ![d,C] ∧
    ∃ X ∈ H, Berkeley.Base H C X ∧ Built ξ H C X x

theorem holds_binary (χ : Form (Fin 2)) (a b : ι) :
    Expressible (fun M v => Holds M χ ![v a,v b]) := by
  obtain ⟨q,k⟩ := pure_expr χ ![a,b]
  refine ⟨q,?_⟩
  intro M m P v h
  exact (k M m P v h).trans
    (Iff.of_eq (congrArg (Holds M χ) (funext fun i => by fin_cases i <;> rfl)))

theorem readJ_code (χ ξ : Form (Fin 2)) (a : ι) :
    Expressible (fun M v => ReadJ χ ξ M (v a)) := by
  unfold ReadJ
  apply Expressible.bound
  apply Expressible.conj
  · unfold Listing.OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (holds_binary _ _ _)
  apply Expressible.bound
  apply Expressible.conj (Berkeley.code_base _ _)
  apply built_code

theorem base_read (r : Bridge D H V) (c : C ∈ D) (x : X ∈ H) :
    Berkeley.Base H C X ↔ X = Berkeley.base C := by
  constructor
  · intro k
    ext z
    exact ⟨fun h => Berkeley.mem_base.mpr ((k _ (r.trans _ x h)).mp h),
      fun h => (k _ (r.trans _ (r.up (Berkeley.base_in r.inner c)) h)).mpr (Berkeley.mem_base.mp h)⟩
  rintro rfl z _
  exact Berkeley.mem_base

theorem cut_reader (r : Recognizes W M θ) (u : Reuse.Reflects M ε) :
    Recognizes W (rankIn M ε) θ := by
  intro η i C k
  exact (finite_transfer u.2.2 θ (v := ![η.toZFSet,C])
    (by intro j; fin_cases j; exact i; exact k)).trans (r _ (rankIn_iff.mp i).1 _ (rankIn_iff.mp k).1)

def Families (W D : Z) :=
  ∀ η : UniversalDet.Ord, η.toZFSet ∈ D → Berkeley.sets W η.toZFSet ∈ D

theorem readJ_iff (v : Window H M V α τ ε) (u : Canonical.Identity M V)
    (g : ClubReader ξ) (s : Recognizes W H χ) (t : Recognizes W (rankIn M ε) θ)
    (k : Families W (rankIn M ε)) :
    ReadJ χ ξ H x ↔ Rebuild θ (rankIn M ε) x := by
  have b := v.sides
  have r := v.sound
  have d := b.inner
  constructor
  · rintro ⟨i,j,l,C,c,o,X,h,p,y⟩
    rw [← (Listing.ordinal_iff.mp l).toZFSet_rank_eq] at j o
    obtain rfl := (s _ j _ c).mp o
    have z := v.ordinals j
    have w := k _ z
    obtain rfl := (base_read b w h).mp p
    have a := club_mem d w
    exact ⟨_,z,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,w,(t _ z _ w).mpr rfl,
      _,Berkeley.base_in d w,fun _ _ => Berkeley.mem_base,_,a,(codes_iff d w a).mpr rfl,
      (built_iff r v.ordinals (interprets_club v u g w) (Berkeley.base_in d w) a).mp y⟩
  rintro ⟨i,j,l,C,c,o,X,h,p,F,f,q,y⟩
  rw [← (Listing.ordinal_iff.mp l).toZFSet_rank_eq] at j o
  obtain rfl := (t _ j _ c).mp o
  obtain rfl := (Berkeley.base_iff d c h).mp p
  obtain rfl := (codes_iff d c f).mp q
  exact ⟨_,b.up j,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,b.up c,
    (s _ (b.up j) _ (b.up c)).mpr rfl,_,b.up h,fun _ _ => Berkeley.mem_base,
    (built_iff r v.ordinals (interprets_club v u g c) h f).mpr y⟩

end
end CanonicalContinuum.Low
