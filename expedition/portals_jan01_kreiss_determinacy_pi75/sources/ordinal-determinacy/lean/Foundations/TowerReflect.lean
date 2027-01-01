import Foundations.TowerOrdinary

/-! Reflection of a stationary family on an arbitrary ambient set to
a condition of the countable tower. The reflected embedding preserves
the trace below every small support in the image sample. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}

theorem positive_cut (d : ModelsZF (rankIn M η)) (hx : X ∈ rankIn M η) (ha : A ∈ rankIn M η) :
    Positive (rankIn M η) X A ↔ Positive M X A := by
  constructor
  · intro h
    have k := h.domain
    rw [← Cross.same d hx] at k
    refine ⟨low ha,k,?_⟩
    intro C c
    obtain ⟨D,l,s⟩ := (Cross.on_club d hx (A := C)).mpr ⟨_,c,fun _ e => e⟩
    obtain ⟨a,r,t⟩ := h.meets _ l
    exact ⟨_,s r,t⟩
  intro h
  refine ⟨ha,by rw [← Cross.same d hx]; exact h.domain,?_⟩
  intro C c
  obtain ⟨D,l,s⟩ := (Cross.on_club d hx (A := C)).mp ⟨_,c,fun _ e => e⟩
  obtain ⟨a,r,t⟩ := h.meets _ l
  exact ⟨_,s r,t⟩

theorem positive_map (w : ReflectionMap M κ η ζ) (hx : X ∈ rankIn M η) (ha : A ∈ rankIn M η) :
    Positive M X A ↔ Positive M (w.j X) (w.j A) := by
  rw [← positive_cut w.d hx ha,← positive_cut w.v (w.e.maps hx) (w.e.maps ha),
    ← stat_iff w.d hx ha,← stat_iff w.v (w.e.maps hx) (w.e.maps ha)]
  have k := (stat_code (0 : Fin 3) 1 2).transfer w.e w.d.trans w.v.trans ![omegaZ,X,A]
    (by intro i; fin_cases i; exact w.d.omega_mem; exact hx; exact ha)
  change Stat _ omegaZ X A ↔ Stat _ (w.j omegaZ) (w.j X) (w.j A) at k
  rwa [w.omega] at k

structure Mirror (M : Z) (κ : Ord) (U A X B : Z) (j : Z → Z) : Prop where
  small : X ∈ rankIn M κ
  positive : Positive M X B
  graph : graphOn X j ∈ M
  maps : IsFunc X U (graphOn X j)
  direct : ∀ a ∈ B, imageSupport j a ∈ A
  reflects : ∀ y ∈ X, j y ∈ rankIn M κ → ∀ x ∈ j y, x ∈ X ∧ j x = x

theorem mirror (m : ModelsZF M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hu : U ∈ M) (s : rankIn M κ ⊆ U) (p : Positive M U A) :
    ∃ X B j, Mirror M κ U A X B j := by
  obtain ⟨η,ek,α,ae,l,ζ,_,_,d,v,j,g,e,h,r,z,hz,o⟩ :=
    ranks m sk unb sk.1 (m.ordered hu p.member)
  have fix := fixes d v e ae h
  have wo : omegaZ.rank < α := (Ordinal.rank_toZFSet _).trans_lt l
  have n := fun i => fix (natZ i) (m.trans _ m.omega_mem (natZ_in_omega i))
    ((rank_lt_of_mem (natZ_in_omega i)).trans wo)
  let w : ReflectionMap M κ η ζ := ⟨m,d,v,ek,j,g,e,n,fix _ m.omega_mem wo⟩
  obtain ⟨⟨X,hx,u⟩,B,hb,b⟩ := Magidor.unpack e d.trans v.trans hz o
  have k := (positive_map w hx hb).mpr (by change Positive M (j X) (j B); rwa [u,b])
  have sx := rankIn_iff.mpr ⟨low hx,(rankIn_iff.mp hx).2.trans ek⟩
  refine ⟨X,B,j,sx,k,w.graph_in hx,?_,?_,?_⟩
  · rw [← u]
    exact w.acts hx
  · intro a ha
    have aa := k.domain ha
    have ad : a ∈ CountableIn (rankIn M η) X := (Cross.same d hx) ▸ aa
    have jh := (e.mem (d.trans _ hb ha) hb).mp ha
    rw [b] at jh
    have eq : j a = imageSupport j a := countable_image d w.image ad
    rwa [← eq]
  intro y hy lowy x lx
  have yi := d.trans _ hx hy
  have a : α.toZFSet ∈ rankIn M η := rankIn_iff.mpr
    ⟨m.trans _ sk.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ae.trans ek)),
      (Ordinal.rank_toZFSet _).trans_lt ae⟩
  have yr : y.rank < α := by
    apply Ordinal.toZFSet_mem_toZFSet_iff.mp
    apply (e.mem (d.rankOrdinal yi) a).mpr
    rw [map_rank e d v yi,r]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rankIn_iff.mp lowy).2
  rw [fix y (low yi) yr] at lx
  have xi := d.trans _ yi lx
  have xx := fix _ (low xi) ((rank_lt_of_mem lx).trans yr)
  have xm := rankIn_iff.mpr ⟨low xi,(rankIn_iff.mp xi).2.trans ek⟩
  exact ⟨(e.mem xi hx).mpr (by rw [xx,u]; exact s xm),xx⟩

end
end UniversalDet.Foundations.Tower
