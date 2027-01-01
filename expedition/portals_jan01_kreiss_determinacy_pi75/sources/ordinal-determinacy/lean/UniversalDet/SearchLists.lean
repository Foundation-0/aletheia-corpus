import UniversalDet.SearchReflection

/-!
# Recovering the actual filter from a pointwise list

All values and lists below are ZFSet objects. A list of lifted conditions in
the tower target gives a list of original conditions in the tower extension.
A ground ordinal coding and countable closure of the common canonical model
put that list in the Lévy extension. A final separation forms the filter.
-/
namespace UniversalDet.Search.Code
noncomputable section

variable {M W X Y : Z} {c : Parameters}

private def oriented (R : Z) (rev : Bool) (x y : Z) : Prop :=
  if rev then ZFSet.pair y x ∈ R else ZFSet.pair x y ∈ R

private def orientFormula {α : Type} (R : α) (rev : Bool) (x y : α) : Clause α :=
  if rev then .two y x R else .two x y R

private theorem orient_sem {α : Type} (R : α) (rev : Bool) (x y : α) (v : α → Z) :
    (orientFormula R rev x y).sem v ↔ oriented (v R) rev (v x) (v y) := by
  cases rev <;> rfl

/-- Composition with a relation in either direction by Separation on ω×Y. -/
private theorem composeSeq (m : ModelsZF W) (hw : omegaZ ∈ W)
    (hX : X ∈ W) (hY : Y ∈ W) {R : Z} (hR : R ∈ W)
    (x y : Play Z) (hx : ∀ n, x n ∈ X) (hy : ∀ n, y n ∈ Y) (hf : seqZ x ∈ W)
    (rev : Bool) (relation : ∀ n, ∀ z ∈ Y, oriented R rev (x n) z ↔ y n = z) :
    seqZ y ∈ W := by
  let P := fun i z => ∃ b ∈ X, ZFSet.pair i b ∈ seqZ x ∧ oriented R rev b z
  have eq : seqZ y = filterPairs (ZFSet.prod omegaZ Y) P := by
    ext q
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp h
      exact pair_filterPairs.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨natZ_in_omega n,hy n⟩,
        x n,hx n,(seqZ_apply _ _ _).mpr rfl,(relation _ _ (hy n)).mpr rfl⟩
    · intro h
      obtain ⟨hprod,i,z,rfl,b,_,hb,hrel⟩ := ZFSet.mem_sep.mp h
      obtain ⟨hi,hz⟩ := ZFSet.pair_mem_prod.mp hprod
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := (seqZ_apply _ _ _).mp hb
      exact (seqZ_apply _ _ _).mpr ((relation n z hz).mp hrel)
  rw [eq]
  let v : Fin 3 → Z := ![X,seqZ x,R]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hX
    · exact hf
    · exact hR
  let f : Clause (Option (Option (Option (Fin 3)))) :=
    .ex (some (some (some 0)))
      (.conj (.two (some (some none)) none (some (some (some (some 1)))))
        (orientFormula (some (some (some (some 2)))) rev none (some none)))
  have hprod := m.product hw hY
  apply m.filter hprod P v hv f.form
  intro i hi z hz a ha
  let w := bindVar z (bindVar i (bindVar a v))
  have hw' : InModel W w := by
    rintro (_|(_|(_|k)))
    · exact hz
    · exact hi
    · exact m.trans _ hprod ha
    · exact hv k
  refine (f.sat m.trans _ _ hw').trans ?_
  apply exists_congr
  intro b
  exact and_congr Iff.rfl (and_congr Iff.rfl (orient_sem _ rev _ _ (bindVar b w)))

theorem map_seq (m : ModelsZF W) (hw : omegaZ ∈ W)
    (hX : X ∈ W) (hY : Y ∈ W) {f : Z → Z} (hgraph : graphOn X f ∈ W)
    (x : Play Z) (hx : ∀ n, x n ∈ X) (hy : ∀ n, f (x n) ∈ Y)
    (hf : seqZ x ∈ W) : seqZ (f ∘ x) ∈ W := by
  apply composeSeq m hw hX hY hgraph x (f ∘ x) hx hy hf false
  intro n z _
  change ZFSet.pair (x n) z ∈ graphOn X f ↔ f (x n) = z
  rw [pair_graphOn,and_iff_right (hx n),eq_comm]

theorem recover_seq (m : ModelsZF W) (hw : omegaZ ∈ W)
    (hX : X ∈ W) (hY : Y ∈ W) {f : Z → Z} (hgraph : graphOn X f ∈ W)
    (inj : ∀ a ∈ X, ∀ b ∈ X, f a = f b → a = b)
    (x : Play Z) (hx : ∀ n, x n ∈ X) (hy : ∀ n, f (x n) ∈ Y)
    (hf : seqZ (f ∘ x) ∈ W) : seqZ x ∈ W := by
  apply composeSeq m hw hY hX hgraph (f ∘ x) x hy hx hf true
  intro n z hz
  change ZFSet.pair z (f (x n)) ∈ graphOn X f ↔ x n = z
  rw [pair_graphOn,and_iff_right hz]
  exact ⟨inj _ (hx n) _ hz,congrArg f⟩

def filterZ {U : Z} (g : Set (El U)) : Z :=
  ZFSet.sep (fun q => ∃ h : q ∈ U, (⟨q,h⟩ : El U) ∈ g) U

theorem filterZ_mem {U : Z} (g : Set (El U)) {q : Z} (hq : q ∈ U) :
    q ∈ filterZ g ↔ (⟨q,hq⟩ : El U) ∈ g := by
  rw [filterZ,ZFSet.mem_sep]
  exact ⟨fun h => by obtain ⟨_,hg⟩ := h.2; exact hg,fun h => ⟨hq,hq,h⟩⟩

/-- Obtaining the generated filter uses the actual ground order tables. -/
theorem filter_in (m : ModelsZF W) (w : Ground M c) (extension : M ⊆ W)
    (r : El (c 0)) (p : Play (El (c 0))) (hp : playZ p ∈ W) :
    filterZ (generated (tbl w) r p) ∈ W := by
  have hc : InModel W c := fun i => extension (w.inside i)
  let v : Fin 6 → Z := ![r.val,c 3,c 4,playZ p,c 0,c 12]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact m.trans _ (hc 0) r.property
    · exact hc 3
    · exact hc 4
    · exact hp
    · exact hc 0
    · exact hc 12
  let f : Clause (Option (Fin 6)) :=
    .conj (.two (some 0) none (some 1))
      (.ex (some 5) (.ex (some (some 4))
        (.conj (.two (some none) none (some (some (some 3))))
          (.three (some (some (some 0))) none (some (some none)) (some (some (some 2)))))))
  apply m.chooseSubset (hc 0) (ZFSet.sep_subset) v hv f.form
  intro q hq
  have hvq : InModel W (bindVar q v) := by
    rintro (_|i)
    · exact m.trans _ (hc 0) hq
    · exact hv i
  refine (f.sat m.trans _ _ hvq).trans ?_
  refine Iff.trans ?_ (filterZ_mem (generated (tbl w) r p) hq).symm
  change (ZFSet.pair r.val q ∈ c 3 ∧ ∃ i ∈ c 12, ∃ z ∈ c 0,
    ZFSet.pair i z ∈ playZ p ∧ ZFSet.pair (ZFSet.pair r.val z) q ∈ c 4) ↔ _
  rw [w.num.omega]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨i,hi,z,_,hz,hb⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (at_nat p n).mp hz
    exact ⟨n,hb⟩
  · rintro ⟨n,hn⟩
    exact ⟨_,natZ_in_omega n,_,(p n).property,(at_nat p n).mpr rfl,hn⟩

end
end UniversalDet.Search.Code
