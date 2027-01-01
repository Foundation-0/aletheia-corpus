import Continuum.Indexed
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

def survivors (M I R K H G : Z) :=
  K.sep fun x => ∀ i ∈ H, ∀ C ∈ M, pair i C ∈ levelList M I R K H G → x ∈ C

def bound (M I R K H G : Z) :=
  Matrix.intersection M (prod I K) (bundle M I R K H G)

namespace Arena
variable (d : Arena M I R κ) (n : Nested M I R κ.toZFSet H G)
include d n

theorem survive : a ∈ survivors M I R λ₀ H G ↔
    a ∈ λ₀ ∧ ∀ i C B, pair i B ∈ G → Stage M I R κ C B → a ∈ C := by
  rw [survivors,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · intro w i C B p s
    exact w i (pair_mem_prod.mp (n.fn.1 p)).1 C s.club.mem ((d.level_iff n).mpr ⟨_,p,s⟩)
  intro w i _ C _ v
  obtain ⟨B,p,s⟩ := (d.level_iff n).mp v
  exact w i C B p s

theorem survive_club (h : Omega.Unbounded λ₀ (survivors M I R λ₀ H G)) :
    Omega.Club M κ (survivors M I R λ₀ H G) := by
  have m := d.base.model
  have e : Expressible (fun W (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v (some 0), ∀ C ∈ W, pair i C ∈ v (some 1) → v none ∈ C) := by firstOrder
  have v : survivors M I R λ₀ H G ∈ M :=
    e.sep m d.levels ![H,levelList M I R λ₀ H G] (by
      intro i; fin_cases i; exact n.index; exact (d.levels_list n).mem)
  refine (Omega.closed_iff v).mp ⟨fun _ p => ((d.survive n).mp p).1,h,?_⟩
  intro a ha lim w
  refine (d.survive n).mpr ⟨ha,?_⟩
  intro i C B p s
  apply s.closed.2.2 _ ha lim
  intro x hx
  obtain ⟨y,hy,l,g⟩ := w _ hx
  exact ⟨_,hy,l,((d.survive n).mp g).2 _ _ _ p s⟩

theorem bound_stage (h : Omega.Unbounded λ₀ (survivors M I R λ₀ H G)) :
    Stage M I R κ (survivors M I R λ₀ H G) (bound M I R λ₀ H G) := by
  have c := d.survive_club n h
  have s := prod_sub (show I ⊆ I from fun _ a => a) c.sub
  refine ⟨c,(d.chain n).bound (d.base.model.product d.toBoard.all.1 c.mem) s ?_⟩
  intro z hz
  obtain ⟨j,hj,a,ha,rfl⟩ := mem_prod.mp hz
  rw [pair_mem_prod,and_iff_right hj,d.survive n,and_iff_right ha]
  constructor
  · intro w U B p
    obtain ⟨_,_,t,b,rfl⟩ := (d.bundle_iff n).mp p
    exact pair_mem_prod.mpr ⟨hj,w _ _ _ t b⟩
  intro w i C B p b
  exact (pair_mem_prod.mp (w _ B ((d.bundle_iff n).mpr ⟨_,_,p,b,rfl⟩))).2

theorem bound_iff : x ∈ bound M I R λ₀ H G ↔
    x ∈ F₀ ∧ ∀ i B, pair i B ∈ G → x ∈ B := by
  rw [bound,Matrix.intersection,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · intro w i B p
    obtain ⟨C,c,u⟩ := club_iff.mp (pair_mem_prod.mp (n.fn.1 p)).2
    exact w _ u.free _ u.body ((d.bundle_iff n).mpr ⟨i,C,p,⟨c,u⟩,rfl⟩)
  intro w U _ B _ p
  obtain ⟨_,_,g,_⟩ := (d.bundle_iff n).mp p
  exact w _ _ g

theorem bound_le (h : Omega.Unbounded λ₀ (survivors M I R λ₀ H G))
    (p : pair i B ∈ G) : relates S₀ (bound M I R λ₀ H G) B :=
  below_iff.mpr ⟨(d.bound_stage n h).cond,(pair_mem_prod.mp (n.fn.1 p)).2,
    fun _ w => ((d.bound_iff n).mp w).2 _ _ p⟩

theorem short (s : H ∈ λ₀) : Omega.Unbounded λ₀ (survivors M I R λ₀ H G) := by
  have c := (d.levels_list n).diagonal d.zfc d.big
  have u := ((Omega.closed_iff c.mem).mpr c).2.1
  intro x hx
  obtain ⟨y,hy,k,l,v⟩ := above_two d.ordinal u hx s
  exact ⟨y,hy,k,mem_sep.mpr ⟨hy,fun _ i => (mem_sep.mp v).2 _
    ((d.ordinal.mem hy).isTransitive _ l i) i⟩⟩

theorem closed (s : H ∈ λ₀) :
    ∃ B ∈ P₀, ∀ i E, pair i E ∈ G → relates S₀ B E :=
  ⟨_,(d.bound_stage n (d.short n s)).cond,fun _ _ i => d.bound_le n (d.short n s) i⟩

end Arena

end
end CanonicalContinuum.Coding
