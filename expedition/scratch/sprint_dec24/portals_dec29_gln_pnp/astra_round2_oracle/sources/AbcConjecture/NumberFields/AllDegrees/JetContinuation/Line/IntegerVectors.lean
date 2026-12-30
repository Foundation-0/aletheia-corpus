import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace LineBase
variable {p m : ℕ}

theorem eq_zero_of_smul_unimodular_eq_zero {a : AA p m} (ha : IsUnimodularVector a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • eA 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem span_basis_inf_line_eq_bot {a : AA p m} (h0 : a 0 = 0) (j : ℕ) : sp (eA 0) ⊓ ln a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem span_add_inf_span_eq_line {a : AA p m} (h0 : a 0 = 0) (ha : IsUnimodularVector a) {j : ℕ} (hj : j ≤ m + 1) :
    sp (eA 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ sp (eA 0) = ln (eA 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, ModBox.pow_eq_zero le_rfl, zero_smul]
  rw [ln, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ sp (eA 0) ⊓ ln a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (eA 0 : AA p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [span_basis_inf_line_eq_bot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := eq_zero_of_smul_unimodular_eq_zero ha hcb
    rw [mul_comm, ← ModBox.pow_top_dvd, ModBox.pow_dvd_pow_mul le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (sp (eA 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem liftVec_smul_congr (a : AA p m) (k : ℕ) :
    (liftVec ((p : ZMod (p ^ (m + 1))) ^ k • a)).Congr (m + 1) ((p : Witt p) ^ k • liftVec a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : Witt p) = ((p ^ (m + 1) : ℕ) : Witt p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : Witt p) ^ k * ((a l).val : Witt p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : Witt p), ?_⟩
  simp only [liftVec, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

theorem wordPoint_rootWord_single {b : AA p m} (hb : b 0 = 0) (D : ℕ) :
    X.pw D (rootWord D [(b, 1)]) = X.ζ (sp (eA 0 + b)) := by
  have h1 : Units.mk0 (1 : Kb p) one_ne_zero = 1 := Units.ext rfl
  have hr : rootLetter (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (Kb p) p D).symm
  simp only [rootWord, List.map_cons, List.map_nil, hr, ExactModuleSystem.pw, ExactModuleSystem.gw, List.prod_cons, List.prod_nil, mul_one]
  rw [ExactModuleSystem.gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.a_zeta _ (Or.inl (Submodule.fg_span_singleton _)), map_span_singleton₂, basisShear_apply, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem pt_eq (hL : NearLimit) (O : OrbitPoints X) {a : AA p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : Witt p) ^ k • liftVec a) = X.ζ (sp (eA 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with hbd
  have hb : b 0 = 0 := by simp [hbd, h0]
  have hw : (wordVec [(b, (1 : Kb p))]).Congr (m + 1) ((p : Witt p) ^ k • liftVec a) := by
    simpa [wordVec] using liftVec_smul_congr a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : TendsNear p (fun D => X.pw D (rootWord D [(b, 1)])) (X.ζ (sp (eA 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [wordPoint_rootWord_single hb]; exact Near.refl _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end LineBase

open LineBase in
theorem lineBase : LineBase := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hbd
  have fg : ∀ v : AA p m, IsAdmissibleModule (sp v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : ln (eA 0 : AA p m) (m + 1 - j) ≤ sp (eA 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disj := span_basis_inf_line_eq_bot h0 j
  refine ⟨ExactModuleSystem.Over.zeta (X := X) (show LivesOffFrameVector 1 0 (ln a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp.2 (by simp [h0]))
  have hLE : ln a j ⊓ ln (eA 0 : AA p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disj ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : ln a j ⊔ ln (eA 0 : AA p m) (m + 1 - j) ⊔ sp (eA 0) = sp (eA 0 + b) ⊔ sp (eA 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (eA 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (eA 0 : AA p m)) :
          (eA 0 : AA p m) ∈ sp (eA 0 + b) ⊔ sp (eA 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (ln a j ⊔ ln (eA 0 : AA p m) (m + 1 - j)) ⊓ sp (eA 0) = ln (eA 0 : AA p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disj, sup_bot_eq]
  rw [X.laws.mod (ln a j) (ln (eA 0 : AA p m) (m + 1 - j)) (fg _) (fg _), hLE, X.laws.bot, box_zero,
    X.laws.mod (ln a j ⊔ ln (eA 0 : AA p m) (m + 1 - j)) (sp (eA 0 : AA p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    pt_eq hL O h0, X.laws.mod (sp (eA 0 + b)) (sp (eA 0 : AA p m)) (fg _) (fg _), hsup, hinf, span_add_inf_span_eq_line h0 ha hj]

end AbcNumberFields.DegreeFree.Continued.Line
