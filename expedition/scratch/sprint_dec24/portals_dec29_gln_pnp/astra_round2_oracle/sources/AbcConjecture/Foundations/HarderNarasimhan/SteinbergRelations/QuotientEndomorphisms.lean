module

public import AbcConjecture.Foundations.HarderNarasimhan.LaxMaps
public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.Blocks

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory
open PP HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (O : M.Sub Unit)

def cls : M.W →ₗ[K] (HarderNarasimhan.sq ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cls_surjective : Function.Surjective (cls O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem cls_eq_zero {w : M.W} : cls O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem cls_apply_eq_zero {f : M.toPP.defEnd} (hf : Stab f O) {w : M.W} (hw : cls O w = 0) : cls O (f.1 w) = 0 :=
  cls_eq_zero.2 (hf ⟨_, cls_eq_zero.1 hw, rfl⟩)

theorem mem_res {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (res ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => cls O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => cls O (x i)) ∈ (res ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ directSumSub fun _ => O).1 := by
    have h := (exists_res ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [directSumSub_top, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => cls_surjective O (y i)
    obtain rfl : (fun i => cls O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_sup.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, cls_eq_zero.2 ((mem_directSumSub _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem res_top : res ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := cls_surjective O (y ())
  exact mem_res.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem res_le_iff {S T : M.Sub Unit} : res ⊤ O le_top Unit S ≤ res ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := mem_res.1 (h (mem_res.2 ⟨x, hx, rfl⟩))
    refine Sub.mem_sup.2 ⟨a, ha, x - a, (cls_eq_zero (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_res.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_sup.1 (h hx)
    refine mem_res.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (cls_eq_zero (w := b i)).2 hb, add_zero]

theorem res_iSup {J : Sort*} (A : J → M.Sub Unit) :
    res ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, res ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (res ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := res_surjective ⊤ O le_top Unit (⨆ j, res ⊤ O le_top Unit (A j))
  rw [← hT, res_le_iff]
  exact iSup_le fun j => res_le_iff.1 (hT ▸ le_iSup (fun j => res ⊤ O le_top Unit (A j)) j)

theorem length_res_le (S : M.Sub Unit) : FiniteLengthSystem.lg (res ⊤ O le_top Unit S) ≤ FiniteLengthSystem.lg S := by
  rw [length_res, directSumSub_top, inf_top_eq]
  exact sub_le_self _ (FiniteLengthSystem.length_nonneg₃ _)

theorem exists_bar {f : M.toPP.defEnd} (hf : Stab f O) :
    ∃ g : (HarderNarasimhan.sq ⊤ O le_top).toPP.defEnd, ∀ w, g.1 (cls O w) = cls O (f.1 w) := by
  obtain ⟨s, hs⟩ := (cls O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (cls_surjective O))
  have key : ∀ w, (cls O ∘ₗ f.1 ∘ₗ s) (cls O w) = cls O (f.1 w) := fun w => by
    have h : cls O (s (cls O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using cls_apply_eq_zero hf h
  refine ⟨⟨cls O ∘ₗ f.1 ∘ₗ s, (res ⊤ O le_top _ (graph f)).1, (res ⊤ O le_top _ (graph f)).2, fun y => ?_⟩, key⟩
  rw [mem_res]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← mem_graph.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := cls_surjective O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, mem_graph.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem ext_cls {g g' : (HarderNarasimhan.sq ⊤ O le_top).toPP.defEnd} (h : ∀ w, g.1 (cls O w) = g'.1 (cls O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((cls_surjective O).forall.2 h))

variable (O) in
theorem exists_barHom : ∃ Φ : stabAlg O →ₐ[K] (HarderNarasimhan.sq ⊤ O le_top).toPP.defEnd,
    ∀ f w, (Φ f).1 (cls O w) = cls O (f.1.1 w) := by
  choose φ h using fun f : stabAlg O => exists_bar f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, ext_cls fun w => h 1 w⟩, fun f g => ext_cls fun w => ?_⟩, ext_cls fun w => ?_,
    fun f g => ext_cls fun w => ?_⟩ fun c f => ext_cls fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def barEnd : stabAlg O →ₐ[K] (HarderNarasimhan.sq ⊤ O le_top).toPP.defEnd := (exists_barHom O).choose

theorem bar_cls (f : stabAlg O) (w : M.W) : (barEnd O f).1 (cls O w) = cls O (f.1.1 w) :=
  (exists_barHom O).choose_spec f w

theorem mapEnd_bar (f : stabAlg O) (S : M.Sub Unit) :
    (res ⊤ O le_top Unit S).mapEnd (barEnd O f) = res ⊤ O le_top Unit (S.mapEnd f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_res.1 hz
    exact mem_res.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (bar_cls f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := mem_res.1 hy
    exact ⟨_, mem_res.2 ⟨x, hx, rfl⟩, funext fun i => bar_cls f _⟩

theorem im_bar (f : stabAlg O) : im (barEnd O f) = res ⊤ O le_top Unit (im f.1) := by
  rw [im, ← res_top, mapEnd_bar, im]

theorem bar_eq_zero {f : stabAlg O} (h : im f.1 ≤ O) : barEnd O f = 0 :=
  ext_cls fun w => (bar_cls f w).trans (cls_eq_zero.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.bar {f : stabAlg O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (barEnd O f) (res ⊤ O le_top Unit T) :=
  (mapEnd_bar f T).trans_le ((res ⊤ O le_top Unit).mono h)
end AbcFoundations.JetTheory
