import Continuum.PositiveFormula
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Search.Code.Collapse
open CanonicalContinuum.Intermediate
local notation "C₀" => prod P Q
local notation "S₀" => pairOrder P R Q C₀
local notation "π₁" => Validation.first
local notation "π₂" => Coding.second
local notation "G₁" => project P R H π₁
local notation "G₂" => project Q (reverse Q) H π₂
local notation "Q₀" => Collapse.conditions M Λ Θ
local notation "C₁" => prod P Q₀
local notation "S₁" => pairOrder P R Q₀ C₁
local notation "H₁" => project Q₀ (reverse Q₀) H π₂
local notation "K₁" => CountableIn M Θ
local notation "W₁" => extension M G₁
local notation "W₂" => extension W₁ H₁
local notation "N₀" => mark Λ Θ K₁ P Q₀ T
local notation "A₀" => readBits K₁ G₁ T

theorem local_failure (b : Base M P R) (o : IsTop P R t) (g : Forcing.Generic M P R G)
    (i : I ∈ M) (x : X ∈ M) (k : K ∈ M) (u : T ∈ M) (v : U ∈ M)
    (a : Meets V₁ X (readBits K G T)) (d : Meets V₁ X (readBits K G U))
    (h : ¬ Success V₁ I X (readBits K G T) (readBits K G U)) :
    ∃ p ∈ G, ∀ H, Forcing.Generic M P R H → p ∈ H →
      Meets (extension M H) X (readBits K H T) ∧ Meets (extension M H) X (readBits K H U) ∧
      ¬ Success (extension M H) I X (readBits K H T) (readBits K H U) := by
  let F := fun M G (_ : Z) u => Bad M G u
  have c : Expressible (fun M (w : Option (Option (Fin 6)) → Z) =>
      F M (w none) (w (some none)) (fun j => w (some (some j)))) := by
    unfold F Bad
    apply Expressible.conj (positive_code _ _ _ _ _)
    apply Expressible.conj (positive_code _ _ _ _ _)
    apply Expressible.neg
    exact pass_code _ _ _ _ _ _ _
  have env : InModel M ![omegaZ,I,X,K,T,U] := by
    intro j; fin_cases j; exact b.model.omega_mem; exact i; exact x; exact k; exact u; exact v
  have n := filterName_mem b.model b.order.conditions
  obtain ⟨p,q,r⟩ := Persist.pair_truth (F := F) b o g c n n env (by
    rw [val_filterName (fun _ h => g.cond _ h)]
    exact (bad_iff (b.zf g) (b.ground g x)).mpr ⟨a,d,h⟩)
  refine ⟨p,q,fun H j y => ?_⟩
  have z := r H j y
  rw [val_filterName (fun _ h => j.cond _ h)] at z
  exact (bad_iff (b.zf j) (b.ground j x)).mp z

theorem reflect_extension (w : Step M P R t α) (l : Directed.Bounded M P R α)
    (mm : TwoNames M α) (g : Forcing.Generic M P R G) :
    OrdinalReflection V₁ α := by
  intro β c r A a u h B b v d
  have z := w.base
  have x := old_ordinal z c.1
  have p := w.agree g
  have eq := same_countable w.model.1 p.sub p.old x
  rw [eq] at u v
  have k := countable_in w.model.1 x
  obtain ⟨T,ht,_,rfl⟩ := (nice_iff z g k u).mp a
  obtain ⟨U,hu,_,rfl⟩ := (nice_iff z g k v).mp b
  have jt := (mem_inter.mp ht).2
  have ju := (mem_inter.mp hu).2
  by_contra bad
  obtain ⟨q,i,j⟩ := local_failure z w.top g w.first.mem x k jt ju h d bad
  have e : Collapse.Context M α β := ⟨w.model,Collapse.first_big w.model w.first,x,
    lt_trans (lt_trans Ordinal.omega0_pos (w.first.above w.model.1 w.model.1.omega_mem)) r⟩
  obtain ⟨y,m,t,f⟩ := force_both w l e (Limit.Packing.sub r.le) mm jt ju (g.cond _ i)
    (fun H gh v => ⟨(j H gh v).1,(j H gh v).2.1⟩)
  obtain ⟨H,k,a⟩ := z.through w.count m
  exact (j H k (k.upward _ a _ (g.cond _ i) t)).2.2 (f H k a)

end
end CanonicalContinuum.Reflection
