import Descent.Height
import Literature.Base

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

def pack (L F G H : Z) := pair L (pair F (pair G H))
def pt (x z : Z) := ev (left (right x)) z
def un (x z : Z) := ev (left (right (right x))) z
def bin (x z : Z) := ev (right (right (right x))) z

def domain (D T : Z) :=
  let c := Cantor D
  prod T (prod (powers D (prod c T)) (prod
    (powers D (prod c (powers D T))) (powers D (prod c (powers D (prod T T))))))

def tuples (D T : Z) :=
  (domain D T).sep fun x => ∀ z ∈ Cantor D, pt x z ∈ left x

theorem right_fn (m : ModelsZF D) : Fn D right := by unfold right; model

theorem data_old (m : ModelsZF D) (t : T ∈ D) : domain D T ∈ D := by
  have a := cantor_mem m
  exact m.product t (m.product (m.power _ (m.product a t)) (m.product
    (m.power _ (m.product a (m.power _ t)))
    (m.power _ (m.product a (m.power _ (m.product t t))))))

theorem tuples_old (m : ModelsZF D) (t : T ∈ D) : tuples D T ∈ D := by
  have l := left_fn m
  have r := right_fn m
  have c := cantor_mem m
  apply Rel.sep m (data_old m t)
  unfold pt
  model

theorem size_mem (e : x ∈ tuples D T) : left x ∈ T := by
  obtain ⟨_,l,_,_,rfl⟩ := mem_prod.mp (mem_sep.mp e).1
  rwa [left_pair]

def Full (D L x : Z) :=
  left x = L ∧ (∀ a ∈ L, ∃ z ∈ Cantor D, pt x z = a) ∧
    (∀ A ∈ powers D L, ∃ z ∈ Cantor D, un x z = A) ∧
    (∀ E ∈ powers D (prod L L), ∃ z ∈ Cantor D, bin x z = E)

theorem data_exist (m : ModelsZF D) (ad : AD D) (t : Theta D T) (l : L ∈ T)
    (u : omegaZ ∈ L) : ∃ x ∈ tuples D T, Full D L x := by
  obtain ⟨F,f,i,a⟩ := t.2.2.2.2 _ l ⟨_,u⟩
  obtain ⟨G,g,j,b⟩ := Reduction.below_coding m ad t l ⟨_,u⟩
  obtain ⟨H,h,k,c⟩ := Exclusion.box m t ad l l u
  have s := t.2.1.subset_of_mem l
  have p : prod L L ⊆ prod T T := by
    intro z e
    obtain ⟨_,r,_,d,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨s r,s d⟩
  have d {X A B : Z} (x : X ∈ D) (r : IsFunc (Cantor D) A X) (s : A ⊆ B) :
      X ∈ powers D (prod (Cantor D) B) := by
    refine mem_powers.mpr ⟨x,?_⟩
    intro z e
    obtain ⟨_,q,_,v,rfl⟩ := mem_prod.mp (r.1 e)
    exact pair_mem_prod.mpr ⟨q,s v⟩
  have v {A B : Z} (s : A ⊆ B) : powers D A ⊆ powers D B :=
    fun _ e => mem_powers.mpr ⟨(mem_powers.mp e).1,fun _ j => s ((mem_powers.mp e).2 j)⟩
  refine ⟨pack L F G H,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨l,pair_mem_prod.mpr
    ⟨d f i s,pair_mem_prod.mpr ⟨d g j (v s),d h k (v p)⟩⟩⟩,?_⟩,?_⟩
  · simp only [pt,pack,left_pair,right_pair]
    exact fun _ e => value i e
  simp only [Full,pack,pt,un,bin,left_pair,right_pair]
  exact ⟨True.intro,a,b,c⟩

end
end VerificationMaster.Sample
