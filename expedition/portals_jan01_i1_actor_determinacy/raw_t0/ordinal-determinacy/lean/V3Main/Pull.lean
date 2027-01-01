import V3Main.Trace
import Continuum.ArbitraryTop
import V3Invariant.Escape
import V3Transfer.Many
import Continuum.Relative
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations
open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
open UniversalDet.Foundations.Berkeley UniversalDet.Expanded
open V3Invariant
variable {W₁ W₂ S₁ : Z}
local notation "Λ" => κ.toZFSet
local notation "J₀" => V3Invariant.J B
namespace Trace

open CanonicalContinuum.Referee
variable {π : Z → Prop} {σ : Type}

open V3Transfer
def Statement (B w I A T a V : Z) :=
  ∃ U ∈ B, (∀ X ∈ B, X ∈ U ↔ (∀ i ∈ X, i ∈ I) ∧ ∃ Y ∈ V, ∀ i ∈ Y, i ∈ X) ∧
    Descent.Query B I w A T a U

theorem statement_code {ι : Type} (w i b t a x : ι) :
    Expressible (fun B v => Statement B (v w) (v i) (v b) (v t) (v a) (v x)) := by
  unfold Statement
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  exact Descent.query_code _ _ _ _ _ _

theorem statement_iff (m : ModelsZF B) (i : I ∈ B) (a' : a ∈ B) :
    Statement B w₀ I A T a V ↔ OrdNormal B I (plus B I V) ∧ plus B I V ∩ A = T ∧
      AtRank B I (plus B I V) a := by
  have h (X) (x : X ∈ B) :
      X ∈ plus B I V ↔ (∀ j ∈ X, j ∈ I) ∧ ∃ Y ∈ V, ∀ j ∈ Y, j ∈ X := by
    rw [plus,mem_sep,mem_powers]
    exact ⟨fun ⟨⟨_,s⟩,Y,y,v⟩ => ⟨fun _ k => s k,Y,y,fun _ k => v k⟩,
      fun ⟨s,Y,y,v⟩ => ⟨⟨x,fun j => s j⟩,Y,y,fun j => v j⟩⟩
  constructor
  · rintro ⟨U,u,q,r⟩
    have e : U = plus B I V := by
      ext X
      by_cases x : X ∈ B
      · exact (q _ x).trans (h _ x).symm
      exact ⟨fun k => (x (m.trans _ u k)).elim,fun k => (x (mem_powers.mp (mem_sep.mp k).1).1).elim⟩
    rw [e] at r
    exact (query_iff m i a').mp r
  intro t
  exact ⟨_,t.1.toIsMeasure.internal,h,(query_iff m i a').mpr t⟩

theorem predicate (m : ModelsZF B) (i : I ∈ B) (o : I.IsOrdinal)
    (a' : a ∈ B) (aₒ : a.IsOrdinal) (b : Def B IsOrdinal A) (d : Def B IsOrdinal T) :
    Pred B IsOrdinal (fun v : Env Unit => Statement B w₀ I A T a (v ())) := by
  let j := fun i : Fin 5 => some i
  have t := Pred.of_code (T := IsOrdinal) m (statement_code (j 0) (j 1) (j 2) (j 3) (j 4) none)
  apply t.constants (f := ![w₀,I,A,T,a])
  intro k
  fin_cases k
  · exact parameter m.omega_mem (isOrdinal_toZFSet Ω₀)
  · exact parameter i o
  · exact b
  · exact d
  · exact parameter a' aₒ

theorem decision [Fintype σ] (m : ModelsZF M) (d : Def M π P) (e : Def M π R)
    (s : Def M π p) (t' : Def M π t) (φ : Form σ) :
    Pred M π (fun v => forces M P R p φ (check t ∘ v)) := by
  have h := Pred.of_code (T := π) m (forces_code φ (some none) (some (some none))
    none (fun i => some (some (some i))))
  let f : Forcing.Three σ → Env σ → Z := fun i v =>
    bindVar p (bindVar P (bindVar R (check t ∘ v))) i
  apply substitute_all h (f := f)
  rintro (_|_|_|i)
  · exact FunctionDef.constant s
  · exact FunctionDef.constant d
  · exact FunctionDef.constant e
  exact FunctionDef.check m (FunctionDef.constant t') (FunctionDef.coord i)

theorem pull (m : ModelsZFC W) (w : Forcing.Base W P R) (g : Generic W P R G)
    (od : ∀ y ∈ W, y.IsOrdinal → y ∈ D)
    (pd : P ∈ D) (rd : R ∈ D) (d : ModelsZF D)
    (family : Def W (fun x => x ∈ D) X) (u : U ∈ X) {S : Z → Prop}
    (test : Pred (extension W G) IsOrdinal (fun v : Env Unit => S (v ()))) (v : S U) :
    ∃ Y, U ∈ Y ∧ Def W (fun x => x ∈ D) Y ∧ Y ⊆ X ∧ ∀ H ∈ Y, S H := by
  have old : Geology.Ground W (extension W G) := ⟨m,_,_,_,w,g,rfl⟩
  have mem := w.ground g
  obtain ⟨n,φ,r,h,o,b⟩ := Pred.unpack (S := S) test
  have hr : InModel W r := by
    intro i
    rw [← (o i).toZFSet_rank_eq]
    exact old.ordinal ((o i).toZFSet_rank_eq.symm ▸ h i)
  obtain ⟨t,z⟩ := g.nonempty
  have k := g.cond _ z
  have ht := w.point k
  have truth (x) (hx : x ∈ W) :
      S x ↔ ∃ p ∈ G, forces W P R p φ (check t ∘ bindVar x r) := by
    have a : InModel W (check t ∘ bindVar x r) := fun i => check_mem m.1 ht (hr.cons hx i)
    rw [← w.truth g _ _ a]
    have eq : val G ∘ (check t ∘ bindVar x r) = bindVar x r := funext fun _ => val_check z _
    rw [eq]
    exact (b x (mem hx)).symm
  obtain ⟨p,hp,pf⟩ := (truth U (m.1.trans _ family.1 u)).mp v
  let Y := X.sep fun x => forces W P R p φ (check t ∘ bindVar x r)
  have defY : Def W (fun x => x ∈ D) Y := by
    have test₁ := decision (π := fun x => x ∈ D) m.1
      (parameter w.order.conditions pd) (parameter w.order.order rd)
      (parameter (w.point (g.cond _ hp)) (d.trans _ pd (g.cond _ hp)))
      (parameter ht (d.trans _ pd k)) φ
    have test₂ := test₁.constants (f := r) (fun i => parameter (hr i) (od _ (hr i) (o i)))
    have c : Definition.Class W (fun x => x ∈ D) Y :=
      (family.members.conj test₂).change (fun v _ => by unfold Y; rw [mem_sep])
    exact c.capture m.1 family.1 sep_subset
  exact ⟨Y,mem_sep.mpr ⟨u,pf⟩,defY,sep_subset,fun H y =>
    (truth _ (m.1.trans _ defY.1 y)).mpr ⟨p,hp,(mem_sep.mp y).2⟩⟩

end Trace
end
end V3Main
