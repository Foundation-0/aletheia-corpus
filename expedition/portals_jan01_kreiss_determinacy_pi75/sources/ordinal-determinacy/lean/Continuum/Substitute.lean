import Continuum.Impose
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}

/-- V is the new set of free sites in the original indexing, T its image. -/
structure ImageOn (M A U V T : Z) (f : Z → Z) : Prop where
  domain : V ∈ M
  sub : V ⊆ A
  image : T ∈ M
  incl : T ⊆ U
  iff : ∀ i ∈ A, f i ∈ T ↔ i ∈ V

namespace Retime
variable (t : Retime M A L U f)
include t
local notation "ℱ" => graphOn A f
local notation "↓₀" => shrink M A U ℱ
local notation "↑₀" => impose A U ℱ B

theorem transport (b : Split M A L U B) (h : ImageOn M A U V T f)
    (r : Split M A L V E) : Split M A L T (↑₀ E) := by
  refine ⟨t.frame,h.image,fun _ a => t.sub (h.incl a),t.impose_mem b.body r.body,
    fun _ k => b.matrices (mem_sep.mp k).1,?_,?_⟩
  · intro z hz
    obtain ⟨x,k,a⟩ := t.extract hz
    obtain ⟨p,hp,w⟩ := r.total _ k
    obtain ⟨y,v,q⟩ := t.extend b (r.matrices hp)
    refine ⟨_,mem_sep.mpr ⟨v,_,hp,q⟩,?_⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := t.onto _ (h.incl hj)
    exact ((t.test.mp a) _ hi).symm.trans
      ((w _ ((h.iff _ hi).mp hj)).trans ((t.test.mp q) _ hi))
  intro i hi n x hx y hy l
  obtain ⟨p,z,hz,a⟩ := mem_sep.mp hx
  obtain ⟨q,w,hw,v⟩ := mem_sep.mp hy
  have step (j) (hj : j ∈ U) (u : j ∉ T) (e : Past L T j x y) : j ∈ x ↔ j ∈ y := by
    obtain ⟨k,hk,rfl⟩ := t.onto _ hj
    refine ((t.test.mp a) _ hk).symm.trans ((r.det _ hk (mt (h.iff _ hk).mpr u)
      _ hz _ hw ?_).trans ((t.test.mp v) _ hk))
    intro m hm s
    have c := h.sub hm
    exact ((t.test.mp a) _ c).trans ((e _ ((h.iff _ c).mpr hm)
      ((t.order _ c _ hk).mpr s)).trans ((t.test.mp v) _ c).symm)
  by_cases k : i ∈ U
  · exact step _ k n l
  apply b.det _ hi k _ p _ q
  intro j hj w'
  by_cases a' : j ∈ T
  · exact l _ a' w'
  exact step _ hj a' (fun _ h' i' => l _ h' (t.frame.trans i' w'))

theorem reflect (h : ImageOn M A U V T f)
    (r : Split M A L T D) : Split M A L V (↓₀ D) := by
  refine ⟨t.frame,h.domain,h.sub,t.shrink_mem r.body,sep_subset,?_,?_⟩
  · intro z hz
    obtain ⟨y,k,a,_⟩ := t.plant hz
    obtain ⟨w,hw,v⟩ := r.total _ k
    obtain ⟨x,hx,e⟩ := t.extract (r.matrices hw)
    refine ⟨_,mem_sep.mpr ⟨hx,_,hw,e⟩,?_⟩
    intro i hi
    have p := h.sub hi
    exact ((t.test.mp a) _ p).trans ((v _ ((h.iff _ p).mpr hi)).trans ((t.test.mp e) _ p).symm)
  intro i hi n x hx y hy l
  obtain ⟨_,z,hz,a⟩ := mem_sep.mp hx
  obtain ⟨_,w,hw,v⟩ := mem_sep.mp hy
  refine ((t.test.mp a) _ hi).trans ((r.det _ (t.sub (t.maps _ hi))
    (mt (h.iff _ hi).mp n) _ hz _ hw ?_).trans ((t.test.mp v) _ hi).symm)
  intro j hj u
  obtain ⟨k,hk,rfl⟩ := t.onto _ (h.incl hj)
  exact ((t.test.mp a) _ hk).symm.trans ((l _ ((h.iff _ hk).mp hj)
    ((t.order _ hk _ hi).mp u)).trans ((t.test.mp v) _ hk))

end Retime
end
end CanonicalContinuum.Cone
