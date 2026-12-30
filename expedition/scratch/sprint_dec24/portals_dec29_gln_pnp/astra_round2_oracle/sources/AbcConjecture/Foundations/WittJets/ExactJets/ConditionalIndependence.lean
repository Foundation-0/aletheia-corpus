module
public import AbcConjecture.Foundations.WittJets.ExactJets.SmithNormalForm
import AbcConjecture.Foundations.WittJets.ExactJets.ConditionalIndependence.UniformImages
import AbcConjecture.Foundations.WittJets.ExactJets.ConditionalIndependence.Duality

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev fm (a : AA p m) : NameSampleSpace → ZMod (p ^ (m + 1)) := form _ ι a
def submoduleValues (N : Sm p m) : NameSampleSpace → N → ZMod (p ^ (m + 1)) := fun ω a => fm ι a.1 ω

private def evAt (ω : NameSampleSpace) : AA p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := fm ι a ω
  map_add' a b := congrFun (form_add ι a b) ω
  map_smul' c a := congrFun (form_smul ι c a) ω

private def formOf {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : AA p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def formRestriction (N : Sm p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => formOf x a.1) fun x y => funext fun a => by simp [formOf, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : Sm p m} {g : FinitaryGLZModPow p m} {d : ℕ} {j : Fin d → ℕ}

private theorem two_le_q : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem submoduleValues_eq_iff {ω ω' : NameSampleSpace} : submoduleValues ι N ω = submoduleValues ι N ω' ↔ N ≤ (evAt ι ω).eqLocus (evAt ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem formOf_eq (ψ : AA p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : AA p m} (ha : a ∈ low p m d) :
    formOf (fun l : Fin d => ψ (eA l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [formOf, Finsupp.single_apply, Fin.val_inj]

private theorem mem_ker_formRestriction {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (formRestriction N d).ker ↔ ∀ a ∈ N, formOf x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem submoduleValues_eq_formRestriction (h : N ≤ low p m d) :
    submoduleValues ι N = formRestriction N d ∘ fun ω (l : Fin d) => coord (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← form_single]
  exact (formOf_eq (evAt ι ω) (h a.2)).symm

private theorem ker_formRestriction_inf (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (formRestriction (N ⊓ N') d).ker = (formRestriction N d).ker ⊔ (formRestriction N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, onN, onN'⟩ := Conditional.exists_form (formOf x) (mem_ker_formRestriction.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (eA l), ?_, fun l => ψ (eA l), ?_, sub_add_cancel _ _⟩
    · exact (formRestriction N d).sub_mem_ker_iff.2 (funext fun a => ((formOf_eq ψ (h a.2)).trans (onN a a.2)).symm)
    · exact mem_ker_formRestriction.2 fun a ha => (formOf_eq ψ (h' ha)).trans (onN' a ha)
  · exact mem_ker_formRestriction.2 fun a ha => mem_ker_formRestriction.1 hx a ha.1
  · exact mem_ker_formRestriction.2 fun a ha => mem_ker_formRestriction.1 hx a ha.2

private theorem pow_mul_eq_iff {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      red p i x = red p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, red, red, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem submoduleValues_diag_eq_iff (hj : ∀ l, j l ≤ m + 1) {ω ω' : NameSampleSpace} : submoduleValues ι (diag g j) ω = submoduleValues ι (diag g j) ω' ↔
    ∀ l, red p (j l) (fm ι (JetTheory.fr g l) ω) = red p (j l) (fm ι (JetTheory.fr g l) ω') := by
  rw [submoduleValues_eq_iff, diag, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [ln, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact pow_mul_eq_iff (hj l) _ _

theorem unif_frame (g : FinitaryGLZModPow p m) (d : ℕ) : Unif fun ω (l : Fin d) => fm ι (JetTheory.fr g l) ω := by
  convert (unif_coord (two_le_q (p := p) (m := m)) (Fin.valEmbedding.trans ι)).variableMap₃ (rho _ ι g) using 1
  funext ω l
  rw [fm, JetTheory.fr, ← rho_form ι two_le_q, form_single]
  rfl
theorem unif_form_of_unimodular {a : AA p m} (h : IsUnimodularVector a) : Unif (fm ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (unif_pi_iff.1 (unif_frame g 1)).1 0
theorem submoduleValues_dependsOn (h : N ≤ low p m d) : DependsOn (submoduleValues ι N) (nms (p ^ (m + 1)) ι d : Set Name) :=
  fun _ _ agree => funext fun a => form_dependsOn ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem funOf_submoduleValues (h : N ≤ N') : FunOf (submoduleValues ι N) (submoduleValues ι N') :=
  fun _ _ e => submoduleValues_eq_iff.2 (h.trans (submoduleValues_eq_iff.1 e))
theorem funOf_submoduleValues_diag (hj : ∀ l, j l ≤ m + 1) :
    FunOf (submoduleValues ι (diag g j)) (fun ω (l : Fin d) => red p (j l) (fm ι (JetTheory.fr g l) ω)) ∧
    FunOf (fun ω (l : Fin d) => red p (j l) (fm ι (JetTheory.fr g l) ω)) (submoduleValues ι (diag g j)) :=
  ⟨fun _ _ e => (submoduleValues_diag_eq_iff hj).2 (congrFun e), fun _ _ e => funext ((submoduleValues_diag_eq_iff hj).1 e)⟩
theorem vmv_rho_fm_eq_fm_apply (g : FinitaryGLZModPow p m) (a : AA p m) : variableMap₂ (rho _ ι g) (fm ι a) = fm ι (g.1 a) := rho_form ι two_le_q g a
theorem condIndep_submoduleValues (h : N.FG) (h' : N'.FG) : CondIndep (submoduleValues ι N) (submoduleValues ι N') (submoduleValues ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 (h.sup h')
  obtain ⟨low₁, low₂⟩ := sup_le_iff.1 hd
  rw [submoduleValues_eq_formRestriction low₁, submoduleValues_eq_formRestriction low₂, submoduleValues_eq_formRestriction (inf_le_left.trans low₁)]
  exact Conditional.condIndep_hom (unif_coord two_le_q (Fin.valEmbedding.trans ι)) _ _ _ (ker_formRestriction_inf low₁ low₂)

end AbcFoundations.WittJets
