import Foundations.SimultaneousReflect

/-! Arbitrarily far up the tower a dense set admits a local
capture procedure. The club of initial samples and the club of
possible answers both lie below the tower height. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

structure Local (M D X L B C : Z) : Prop where
  trans : L.IsTransitive
  empty : (∅ : Z) ∈ L
  pairs : prod L L ⊆ L
  contains : X ∈ L
  starts : ClosedUnbounded M (ambient M L) B
  answers : ClosedUnbounded M (ambient M L) C
  ready : ∀ b ∈ C, Ready L b
  next : ∀ a ∈ B, Good M L (D ∩ L) C a

theorem reflect_power (w : Focus M κ η ζ) (hl : L ∈ rankIn M η)
    (e : w.j L = rankIn M κ) :
    ambient M L ∈ rankIn M η ∧ w.j (ambient M L) = ambient M (rankIn M κ) := by
  have u : ambient M L = ambient (rankIn M η) L := (Simulation.power_eq hl).symm
  have y : ambient M L ∈ rankIn M η := by rw [u]; exact w.d.power _ hl
  have c : Expressible (fun W (r : Fin 2 → Z) => PowerStep W (r 0) (r 1)) := by
    unfold PowerStep
    firstOrder
  have q := (c.transfer w.e w.d.trans w.v.trans ![L,ambient M L] (by
    intro i; fin_cases i; exact hl; exact y)).mp ((power_iff w.d y).mpr u)
  have t := (power_iff w.v (w.e.maps y)).mp q
  exact ⟨y,t.trans ((Simulation.power_eq (w.e.maps hl)).trans
    (congrArg (ambient M) e))⟩

theorem localize (m : ModelsZFC M) (sk : SupercompactIn M κ)
    (unb : UnboundedSupercompacts M) (hd : D ∈ Subtower.opens M κ)
    (hx : X ∈ rankIn M κ) :
    ∃ L ∈ rankIn M κ, ∃ B ∈ rankIn M κ, ∃ C ∈ rankIn M κ, Local M D X L B C := by
  let K := rankIn M κ
  have k := Magidor.cut m.1 sk
  have hk := m.1.rank_mem sk.2.1.1
  have u := m.1.power _ hk
  have s := lower m.1 hk k.trans
  obtain ⟨T,t,z⟩ := ready_club m hk k u s
  obtain ⟨d,v⟩ := openSets_iff.mp hd
  obtain ⟨A,a,h⟩ := Tower.capture m sk unb u s d v.2.1 t
  obtain ⟨η,ζ,w,i,r,f⟩ := Focus.make m.1 sk unb hx
    (m.1.ordered (m.1.ordered hk d) (m.1.ordered a.member t.member))
  obtain ⟨j,o⟩ := w.split f
  obtain ⟨⟨L,hl,e⟩,E,he,y⟩ := w.split j
  obtain ⟨⟨B,hb,q⟩,C,hc,g⟩ := w.split o
  obtain ⟨tr,em,pa,fix⟩ := freeze w hl e k
  obtain ⟨l,p⟩ := reflect_power w hl e
  have ub := w.club l hb (by rw [p,q]; exact a)
  have uc := w.club l hc (by rw [p,g]; exact t)
  have sm {x} (x' : x ∈ rankIn M η) : x ∈ rankIn M κ :=
    rankIn_iff.mpr ⟨low x',(rankIn_iff.mp x').2.trans w.small⟩
  refine ⟨_,sm hl,_,sm hb,_,sm hc,tr,em,pa,(w.e.mem i hl).mpr
    (by rw [e,r]; exact hx),ub,uc,?_,?_⟩
  · intro b h'
    have bm := w.d.trans _ hc h'
    have x := (w.e.mem bm hc).mp h'
    rw [g] at x
    apply ready_back w hl bm
    rw [e]
    exact z _ x
  intro b h'
  have bm := w.d.trans _ hb h'
  have x := (w.e.mem bm hb).mp h'
  rw [q] at x
  obtain ⟨c,cc,ee,p',pp,rr⟩ := h _ x
  have pm := w.v.trans _ (w.e.maps he) (y.symm ▸ pp)
  have ac : Good (rankIn M ζ) (w.j L) (w.j E) (w.j C) (w.j b) := by
    rw [e,y,g]
    exact ⟨_,cc,ee,_,pp,Subtower.capture_down w.v pm rr⟩
  obtain ⟨b',bc,l',q',qe,cap⟩ := ((good_code (0 : Fin 4) 1 2 3).transfer
    w.e w.d.trans w.v.trans ![L,E,C,b] (by
      intro n; fin_cases n; exact hl; exact he; exact hc; exact bm)).mpr ac
  have qm := w.d.trans _ he qe
  have qd := (w.e.mem qm he).mp qe
  rw [y] at qd
  have qk := (mem_sep.mp (v.1 _ qd)).1
  have ql := (w.e.mem qm hl).mpr (by rw [e]; exact qk)
  rw [fix _ ql] at qd
  exact ⟨_,bc,l',_,mem_inter.mpr ⟨qd,ql⟩,Subtower.capture_up low cap⟩

end
end UniversalDet.Foundations.Simultaneous
