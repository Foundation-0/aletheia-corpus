module

public import AbcConjecture.Foundations.JetTheory.SubspacePoints.Defs
public import AbcConjecture.Foundations.JetTheory.SubspacePoints.GeneralLinear

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : FinitaryGLZModPow p j} {s s' : Finset ℕ} {Bs Bs' : Submodule (ZMod p) (Vec p)}

namespace SubspacePoints
theorem two_le (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def cls : FinitaryGLZModPow p j →* FinitaryGLRing (ZMod p) := (exists_finitaryGL_reduction (p := p) (n := j)).choose
theorem cls_reduceVecModP (g : FinitaryGLZModPow p j) (a : AA p j) : (cls g).1 (reduceVecModP a) = reduceVecModP (g.1 a) :=
  (exists_finitaryGL_reduction (p := p) (n := j)).choose_spec.2.1 g a
theorem exists_lift {h : FinitaryGLRing (ZMod p)} (hh : FinitaryGLRing.MemFiniteLevel h d) : ∃ g : FinitaryGLZModPow p j, cls g = h ∧ FinitaryGLRing.MemFiniteLevel g d :=
  (exists_finitaryGL_reduction (p := p) (n := j)).choose_spec.2.2 h d hh

theorem digit_natCast₃ (n : ℕ) : dig p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [dig, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem digit_zero_val_cast (x : ZMod p) : dig p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [digit_natCast₃, ZMod.natCast_zmod_val]
theorem reduceVecModP_apply (a : AA p j) (l : ℕ) : reduceVecModP a l = dig p 0 (a l) := rfl
theorem reduceVecModP_eA (l : ℕ) : reduceVecModP (eA l : AA p j) = Finsupp.single l 1 := by
  rw [reduceVecModP, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), digit_natCast₃, Nat.cast_one]
theorem reduceVecModP_add (a b : AA p j) : reduceVecModP (a + b) = reduceVecModP a + reduceVecModP b := Finsupp.ext fun _ => digit_zero_add _ _
theorem reduceVecModP_smul (c : ZMod (p ^ (j + 1))) (a : AA p j) : reduceVecModP (c • a) = dig p 0 c • reduceVecModP a :=
  Finsupp.ext fun _ => digit_zero_mul _ _
theorem reduceVecModP_surjective : Function.Surjective (reduceVecModP : AA p j → Vec p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => digit_zero_val_cast (v l)⟩
theorem reduceVecModP_mem {a : AA p j} (h : a.support ⊆ s) : reduceVecModP a ∈ sp (ZMod p) s :=
  mem_coordinateSpan.2 (Finsupp.support_mapRange.trans h)
theorem cls_single (g : FinitaryGLZModPow p j) (l : ℕ) : (cls g).1 (Finsupp.single l 1) = reduceVecModP (fr g l) := by
  rw [← cls_reduceVecModP, reduceVecModP_eA]
theorem reduceVecModP_fr_ne (g : FinitaryGLZModPow p j) (l : ℕ) : reduceVecModP (fr g l) ≠ 0 := by
  rw [← cls_single]
  simp
theorem in_cls (hg : FinitaryGLRing.MemFiniteLevel g d) : FinitaryGLRing.MemFiniteLevel (cls g) d :=
  ⟨fun l hl => by rw [cls_single, fr, hg.1 l hl, reduceVecModP_eA],
    fun l hl => by rw [cls_single]; exact mem_coordinateSpan.1 (reduceVecModP_mem (hg.2 l hl))⟩
theorem Ad_mono {d d' : ℕ} (h : d ≤ d') : SubspaceAtIndex p d ≤ SubspaceAtIndex p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem adapted_iff : Adapted g s d Bs ↔
    FinitaryGLRing.MemFiniteLevel g d ∧ s ⊆ Finset.range d ∧ Bs = (sp (ZMod p) s).map (cls g).1.toLinearMap := by
  simp only [Adapted, sp_eq_span_single, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, cls_single]
theorem adapted_range (hg : FinitaryGLRing.MemFiniteLevel g d) : Adapted g (Finset.range d) d (SubspaceAtIndex p d) :=
  adapted_iff.2 ⟨hg, subset_rfl, (map_coordinateSpan_range (in_cls hg)).symm⟩
theorem adapted_empty (hg : FinitaryGLRing.MemFiniteLevel g d) : Adapted g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem adapted_single (hg : FinitaryGLRing.MemFiniteLevel g d) {i : ℕ} (hi : i < d) :
    Adapted g {i} d (Submodule.span (ZMod p) {reduceVecModP (fr g i)}) := ⟨hg, by simpa using hi, by simp⟩
end SubspacePoints
open SubspacePoints

namespace Adapted
theorem finrank (h : Adapted g s d Bs) : Module.finrank (ZMod p) Bs = s.card := by
  rw [(adapted_iff.1 h).2.2, LinearEquiv.finrank_map_eq, finrank_coordinateSpan]
theorem mono (h : Adapted g s d Bs) {d' : ℕ} (hd : d ≤ d') : Adapted g s d' Bs :=
  ⟨in_mono h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem sup (h : Adapted g s d Bs) (h' : Adapted g s' d Bs') : Adapted g (s ∪ s') d (Bs ⊔ Bs') := by
  refine adapted_iff.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(adapted_iff.1 h).2.2, (adapted_iff.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem inf (h : Adapted g s d Bs) (h' : Adapted g s' d Bs') : Adapted g (s ∩ s') d (Bs ⊓ Bs') := by
  refine adapted_iff.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(adapted_iff.1 h).2.2, (adapted_iff.1 h').2.2, ← Submodule.map_inf _ (cls g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : Adapted g s d Bs) (hg : FinitaryGLRing.MemFiniteLevel g' d) (e : ∀ a, reduceVecModP a ∈ Bs ↔ reduceVecModP (g'.1 a) ∈ Bs') :
    Adapted (g' * g) s d Bs' := by
  refine adapted_iff.2 ⟨in_mul hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := reduceVecModP_surjective (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (adapted_iff.1 h).2.2, ← cls_reduceVecModP, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (cls g').1.injective.eq_iff.symm
end Adapted

theorem exists_adapted₂ {Bs Bs' : Submodule (ZMod p) (Vec p)} {d : ℕ} (h : Bs ≤ SubspaceAtIndex p d) (h' : Bs' ≤ SubspaceAtIndex p d) :
    ∃ (g : FinitaryGLZModPow p j) (s s' : Finset ℕ), Adapted g s d Bs ∧ Adapted g s' d Bs' ∧ Adapted g (s ∪ s') d (Bs ⊔ Bs') ∧
      Adapted g (s ∩ s') d (Bs ⊓ Bs') := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := exists_adapted_field h h'
  obtain ⟨g, rfl, hg⟩ := exists_lift (j := j) hk
  have a := adapted_iff.2 ⟨hg, hs, e⟩
  have a' := adapted_iff.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.sup a', a.inf a'⟩
theorem exists_adapted {Bs : Submodule (ZMod p) (Vec p)} {d : ℕ} (h : Bs ≤ SubspaceAtIndex p d) :
    ∃ (g : FinitaryGLZModPow p j) (s : Finset ℕ), Adapted g s d Bs :=
  let ⟨g, s, _, a, _⟩ := exists_adapted₂ (j := j) h h
  ⟨g, s, a⟩

namespace SubspacePoints
theorem exists_adapted_vec (h : Bs ≤ SubspaceAtIndex p d) {a : AA p j} (ha : reduceVecModP a ≠ 0) (had : a.support ⊆ Finset.range d) :
    ∃ (g : FinitaryGLZModPow p j) (s : Finset ℕ) (i : ℕ), Adapted g s d Bs ∧ i < d ∧ fr g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := exists_adapted₂ (j := j) (Bs' := Submodule.span (ZMod p) {reduceVecModP a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (reduceVecModP_mem had)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrank.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {reduceVecModP a} = Submodule.span (ZMod p) {reduceVecModP (fr g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have hv : reduceVecModP v = c • Finsupp.single i 1 := (cls g).1.injective (by rw [cls_reduceVecModP, map_smul, cls_single, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - eA i)) := by
    have : dig p 0 (v i) = c := by simpa [reduceVecModP_apply] using congrArg (· i) hv
    rw [isUnit_iff_digit_zero_ne_zero]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (eA l : AA p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := dil _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : FinitaryGLRing.MemFiniteLevel k d := in_dil _ _ fin
    (sub_mem (mem_of_in_map hs.1 (mem_coordinateSpan.2 had)) (single_mem_coordinateSpan (Finset.mem_range.2 hi)))
  have self : fr (g * k) i = g.1 v := congrArg g.1 (by simp [k, dil_apply])
  have other : ∀ l ≠ i, fr (g * k) l = fr g l := fun l hl => congrArg g.1 (by
    simp [k, dil_apply, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨in_mul hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem exists_matrix (h : Adapted g s d Bs) (h' : Adapted g' s' d Bs) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → dig p 0 (M α β) = 0) ∧
      ∀ α, fr g' (π α) = ∑ β, M α β • fr g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrank, ← h'.finrank])
  have hk := in_mul (in_inv h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, isUnit_matrix hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : reduceVecModP (fr g' (e.extendSubtype α)) ∈ Bs :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (adapted_iff.1 h).2.2.le mem
    rw [fr, ← back, ← cls_reduceVecModP] at ex
    rw [(cls g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (mem_coordinateSpan.1 hx hm)
  · rw [fr, ← back, eq_sum_fin (in_map hk (single_mem_coordinateSpan (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem exists_hyp_frame {φ : Form p} (hφ : FinForm p φ) : ∃ (g : FinitaryGLZModPow p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, fr g l = eA l) ∧ fr g i = eA i ∧
    (∀ l, (fr g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → Adapted g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ SubspaceAtIndex p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (eA l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (eA l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (eA i) = 0 := by simp [hψ, c]
  have far : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (eA l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := dil ψ (eA i) (by simp [self]) (eventually_atTop.2 ⟨_, far _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, fr g l = eA l + ψ (eA l) • eA i := fun l => dil_apply _ _ _
  have gi : fr g i = eA i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact mem_coordinateSpan.1 (add_mem (single_mem_coordinateSpan (by simp)) (Submodule.smul_mem _ _ (single_mem_coordinateSpan (by simp))))
  have hin : FinitaryGLRing.MemFiniteLevel g d := in_dil _ _ (far d hd) (single_mem_coordinateSpan (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((cls g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (cls g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((cls g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [cls_single, hg, reduceVecModP_add, reduceVecModP_smul, reduceVecModP_eA, reduceVecModP_eA, hψ, digit_zero_val_cast, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine adapted_iff.2 ⟨hin, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (cls g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, mem_coordinateSpan.2 (Finset.subset_erase.2 ⟨mem_coordinateSpan.1 (mem_of_in_map (in_cls hin) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (cls g).1.injective e
    have := Finset.subset_erase.1 (mem_coordinateSpan.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, in_map (in_cls hin) (mem_coordinateSpan.2 this.1)⟩
end SubspacePoints

end AbcFoundations.JetTheory
