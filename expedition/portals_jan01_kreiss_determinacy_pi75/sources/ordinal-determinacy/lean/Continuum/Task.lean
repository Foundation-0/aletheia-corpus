import Continuum.Preserve
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

theorem all_short {P S : Z} (m : ModelsZFC M) (o : Base M P S) (a : λ₀ ∈ M)
    (x : X ∈ M) (w : Short M κ X) (c : ∀ α < κ, OrdinalClosed M P S α)
    (t : T ∈ M) (k : DenseAt X P S T) (p₀ : p ∈ P) :
    ∃ r ∈ P, relates S r p ∧ MeetsAt X P S T r := by
  obtain ⟨α,l,F,f,v⟩ := w
  have i := m.1.trans _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have g := m.1.compose_mem i x o.order.conditions f t
  have d : DenseAt α.toZFSet P S (compose α.toZFSet X P F T) := by
    intro j hj p hp
    obtain ⟨y,hy,b⟩ := (isFunc_iff.mp v.1).2.2 j hj
    obtain ⟨q,hq,u,z⟩ := k y hy p hp
    exact ⟨q,hq,u,pair_mem_compose.mpr ⟨hj,hq,y,hy,b,z⟩⟩
  obtain ⟨r,b,u⟩ := (dense_ordinal o i (history m i) (c α l) g d).2.1 _ p₀
  obtain ⟨r₀,k⟩ := mem_sep.mp b
  refine ⟨r,r₀,u,?_⟩
  intro y hy
  obtain ⟨j,hj,b⟩ := v.2 y hy
  obtain ⟨q,hq,t,z⟩ := k _ hj
  obtain ⟨_,_,x,_,s,r⟩ := pair_mem_compose.mp z
  exact ⟨q,hq,t,(isFunc_unique v.1 s b) ▸ r⟩

def Decides (P S T x r : Z) := pair x r ∈ T ∨ NoBit P S T x r

def Matches (W L t u : Z) :=
  ∃ J ∈ W, ∀ i ∈ J, ∀ a ∈ L, (pair i a ∈ t ↔ pair i a ∈ u)

def Task (P S X T W L x t u r s : Z) :=
  Decides P S T x r ∧ (Matches W L t u ∨ ∃ y ∈ X, Opposite P S T y r s)

def TaskAt (M I R K X T W H x C B t u : Z) :=
  Task (poset M I R K I) (inclusion (poset M I R K I)) X T W (C ∩ H) x t u
    (branchAt I C B H t) (branchAt I C B H u)

theorem Decides.mono {P S : Z} (o : Base M P S) (v : Down X S T)
    (a : x ∈ X) (w : Decides P S T x r) (l : relates S p r) : Decides P S T x p :=
  w.imp (v a l) (fun f => f.mono o l)

theorem matches_iff : Matches W L t u ↔ ∃ J ∈ W, Matrix.Agree (prod J L) t u := by
  constructor
  · rintro ⟨J,j,w⟩
    refine ⟨J,j,?_⟩
    intro x hx
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp hx
    exact w _ hi _ ha
  exact fun ⟨J,j,w⟩ => ⟨J,j,fun _ i _ a => w _ (pair_mem_prod.mpr ⟨i,a⟩)⟩

namespace Arena
variable (d : Arena M I R κ)
include d

theorem keep_le (b : Stage M I R κ C B) (f : Stage M I R κ D E)
    (k : Keeps C B H D E) (h : H ∈ λ₀) (ht : t ∈ F₀) :
    relates S₀ (branchAt I D E H t) (branchAt I C B H t) :=
  below_iff.mpr ⟨(d.branch f h ht).cond,(d.branch b h ht).cond,k.mono _ _⟩

theorem task_mono (b : Stage M I R κ C B) (f : Stage M I R κ D E)
    (k : Keeps C B H D E) (h : H ∈ λ₀) (ht : t ∈ F₀) (hu : u ∈ F₀)
    (v : Down X S₀ T) (a : x ∈ X) (p : TaskAt M I R λ₀ X T W H x C B t u) :
    TaskAt M I R λ₀ X T W H x D E t u := by
  have o := d.forcing d.toBoard.all.1
  have l := d.keep_le b f k h ht
  refine ⟨p.1.mono o v a l,?_⟩
  rcases p.2 with w|⟨y,i,j⟩
  · exact .inl (k.2.symm ▸ w)
  exact .inr ⟨y,i,j.mono o v i l (d.keep_le b f k h hu)⟩

theorem task_dense (b : Stage M I R κ C B) (h : H ∈ λ₀) (nl : ¬Limit.NoLast H)
    (ht : t ∈ F₀) (hu : u ∈ F₀) (v : Down X S₀ T) (a : x ∈ X)
    (l : relates S₀ B p) (w : Settled M I R λ₀ X T p) :
    ∃ D E, Stage M I R κ D E ∧ Keeps C B H D E ∧
      TaskAt M I R λ₀ X T (support M I R λ₀ X T p) H x D E t u := by
  have o := d.forcing d.toBoard.all.1
  obtain ⟨F,Y,f,k,y⟩ := d.decide_one b h nl ht x T
  let J := compatibleColumns I R F H t u
  have j : Region M I R J := (d.front_region f h ht hu).1
  by_cases z : J ∈ support M I R λ₀ X T p
  · have eq := (d.common f.club.mem (d.base.model.trans _ d.levels h)
      (in_space.mp ht).2 (in_space.mp hu).2).2.2 J j.2.1 j.2.2
    exact ⟨F,Y,f,k,y,.inl (matches_iff.mpr ⟨J,z,eq.mp (fun _ i => i)⟩)⟩
  have pr := o.chain (d.branch_le f h ht) (o.chain (below_iff.mpr ⟨f.cond,b.cond,k.1⟩) l)
  obtain ⟨D,E,e,g,q⟩ := d.separate f h nl ht hu v (w _ j z _ pr)
  exact ⟨D,E,e,k.trans g,Decides.mono o v a y (d.keep_le f e g h ht),.inr q⟩

end Arena

end
end CanonicalContinuum.Coding
