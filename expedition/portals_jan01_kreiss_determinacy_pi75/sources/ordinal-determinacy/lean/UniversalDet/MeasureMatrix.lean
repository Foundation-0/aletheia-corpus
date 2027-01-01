import UniversalDet.MeasureTrace
import UniversalDet.MeasureLists

/-!
# From the individual measures to the moving graph on C

Transposing incidence once gives the full list of derived measures.
Transposing a second time recovers the graph on C. Both operations
are separation on actual products, with different ambient models.
-/
namespace UniversalDet.Measure
noncomputable section
open ZFSet
variable {M D J W K C I Y B R : Z} {q : Z → Z}
    {S : Ord → Z} {κ η ζ α : Ord} {E : Z → Prop}

def transpose (I B C Y R : Z) :=
  filterPairs (prod I B) fun ξ U =>
    (∀ a ∈ U, a ∈ C) ∧ ∀ a ∈ C, a ∈ U ↔ ∃ b ∈ Y, pair a b ∈ R ∧ ξ ∈ b

theorem transpose_mem (m : ModelsZF M) (hi : I ∈ M) (hB : B ∈ M) (hc : C ∈ M)
    (hy : Y ∈ M) (hr : R ∈ M) : transpose I B C Y R ∈ M := by
  let k := fun j : Fin 3 => some (some (some j))
  have p : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      (∀ a ∈ v none, a ∈ v (k 0)) ∧ ∀ a ∈ v (k 0), a ∈ v none ↔
        ∃ b ∈ v (k 1), pair a b ∈ v (k 2) ∧ v (some none) ∈ b) := by firstOrder
  obtain ⟨φ,hφ⟩ := p
  have hv : InModel M ![C,Y,R] := by intro j; fin_cases j; exact hc; exact hy; exact hr
  have b := m.product hi hB
  apply m.filter b _ _ hv φ
  intro x hx i h j hj
  exact hφ _ m.trans _ (bindVar i (bindVar x (bindVar j ![C,Y,R])))
    (((hv.cons (m.trans _ b hj)).cons hx).cons h)

theorem transpose_eq (hq : ∀ a ∈ C, q a ∈ Y) (hd : ∀ ξ ∈ I, derived C q ξ ∈ B) :
    transpose I B C Y (graphOn C q) = graphOn I (derived C q) := by
  ext p
  constructor
  · intro hp
    unfold transpose filterPairs at hp
    obtain ⟨h,ξ,U,rfl,s,t⟩ := mem_sep.mp hp
    refine pair_graphOn.mpr ⟨(pair_mem_prod.mp h).1,?_⟩
    ext a
    rw [derived,mem_sep]
    constructor
    · intro ha
      obtain ⟨b,_,hb,k⟩ := (t _ (s _ ha)).mp ha
      exact ⟨s _ ha,(pair_graphOn.mp hb).2 ▸ k⟩
    · rintro ⟨ha,k⟩
      exact (t _ ha).mpr ⟨_,hq a ha,pair_graphOn.mpr ⟨ha,rfl⟩,k⟩
  · intro hp
    obtain ⟨ξ,hξ,rfl⟩ := mem_graphOn.mp hp
    refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hξ,hd _ hξ⟩,
      fun _ t => (mem_sep.mp t).1,?_⟩
    intro a ha
    constructor
    · exact fun t => ⟨_,hq a ha,pair_graphOn.mpr ⟨ha,rfl⟩,(mem_sep.mp t).2⟩
    · rintro ⟨b,_,hb,k⟩
      exact mem_sep.mpr ⟨ha,(pair_graphOn.mp hb).2 ▸ k⟩

theorem double_transpose (hq : ∀ a ∈ C, q a ∈ Y) (hs : ∀ a ∈ C, q a ⊆ I)
    (hd : ∀ ξ ∈ I, derived C q ξ ∈ B) :
    transpose C Y I B (graphOn I (derived C q)) = graphOn C q := by
  have t (a : Z) (ha : a ∈ C) : derived I (derived C q) a = q a := by
    ext ξ
    rw [derived,mem_sep,derived,mem_sep]
    exact ⟨fun h => h.2.2,fun h => ⟨hs _ ha h,ha,h⟩⟩
  rw [transpose_eq hd (fun a ha => (t a ha).symm ▸ hq a ha)]
  ext p
  rw [mem_graphOn,mem_graphOn]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [t a ha]

theorem images_ordinal (e : Tagged K S E κ η ζ q)
    (h : α.toZFSet ∈ rankIn K η) :
    (q α.toZFSet).rank.toZFSet = q α.toZFSet := by
  rw [e.rank h,Ordinal.rank_toZFSet]

/-- The ordinal used for the list is q(α). Its membership in J and
its representation as an ordinal are verified separately. -/
theorem recovered_graph (e : Tagged K S E κ η ζ q)
    (m : ModelsZF D) (n : ModelsZF J) (sub : J ⊆ D) (dw : D ⊆ W) (dk : D ⊆ K)
    (old : OldPlays D W) (eq : OrdinalEquality D J) (lit : Measures W J)
    (hi : α.toZFSet ∈ J) (hc : C ∈ J) (alg : Algebra J α.toZFSet C)
    (pad : C.rank < η) (image : q C ∈ J) (hg : graphOn C q ∈ D) :
    graphOn C q ∈ J := by
  have algD : Algebra D α.toZFSet C := fun A =>
    (alg A).trans ⟨fun h => ⟨sub h.1,h.2⟩,fun h => ⟨eq _ (sub hi) A h.1 h.2,h.2⟩⟩
  have c := rankIn_iff.mpr ⟨dk (sub hc),pad⟩
  have hq : ∀ a ∈ C, q a ∈ q C :=
    fun _ ha => (e.elem.mem (e.source _ c ha) c).mp ha
  have hα := (alg _).mpr ⟨hi,fun _ h => h⟩
  have i := e.source _ c hα
  have qα := n.trans _ image (hq _ hα)
  obtain ⟨μ,hμ,B,hB,F,hF,rangeB,onto,one⟩ := lit.enumerate α hi _ hc alg
  have hd (ξ : Z) (hξ : ξ ∈ q α.toZFSet) : derived C q ξ ∈ B := by
    have hu := derived_mem m (sub hc) (sub (n.trans _ qα hξ)) hg
    have u := derived_ultra e m old dk (sub hc) algD (sub hi) pad hξ
    exact (rangeB _).mpr ⟨lit.absorb α hi C hc alg _ (dw hu) u,
      u.down (fun _ a => dw (sub a))⟩
  have listD := transpose_mem m (sub qα) (sub hB) (sub hc) (sub image) hg
  rw [transpose_eq hq hd] at listD
  have listJ : graphOn (q α.toZFSet) (derived C q) ∈ J := by
    have t := images_ordinal e i
    have b' : (q α.toZFSet).rank.toZFSet ∈ J := by rwa [t]
    rw [← t]
    apply eq.recovers m n sub b' hμ hB hF onto one
    · rwa [t]
    · rwa [t]
  have h := transpose_mem n hc image qα hB listJ
  have hs : ∀ a ∈ C, q a ⊆ q α.toZFSet :=
    fun a ha => subset_map e.elem e.source e.target (e.source _ c ha) i ((alg a).mp ha).2
  rwa [double_transpose hq hs hd] at h

end
end UniversalDet.Measure
