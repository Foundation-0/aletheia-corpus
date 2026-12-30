module
public import AbcConjecture.Foundations.WittJets.ExactJets.Words
public import AbcConjecture.Foundations.WittJets.ExactJets.FrameLaws
public import AbcConjecture.Foundations.WittJets.ExactJets.BaseCurves
import AbcConjecture.Foundations.WittJets.ExactJets.Words.BlockRenaming

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ WindowInterval p) {lam : ℝ≥0} (ok : Ok p (gam U) lam)
namespace Sys
include hU hI ok

theorem zLaws (m : ℕ) (ι : ℕ ↪ ℕ) : ExactModuleLaws m (profileInnerProduct p (gam U) (gam U)) (S.zM (gam U) lam ι) where
  toExactModuleModularLaw := S.zCore ok
  flat := S.flatCone_zeta_split ok
  normal := S.normal_of_mem_cone_zeta_split ok
  base g := (S.base hU hI ok g).1
  base_fib g := (S.base hU hI ok g).2

theorem exists_inverseDoubleCosetSystem (m : ℕ) (ι : ℕ ↪ ℕ) : ∃ (Ω : FiniteLengthSystem.{0} (Kb p)) (X : ExactModuleSystem m Ω (profileInnerProduct p (gam U) (gam U)))
    (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ),
      ∀ N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (X.ζ N) = S.zM (gam U) lam ι N :=
  WittJets.exists_inverseDoubleCosetSystem (S.zLaws hU hI ok m ι) (S.valueInv ok) fun l _ hj => S.exists_opp ok l hj

omit hU hI in
private theorem smul_zeta_line {m : ℕ} (ι : ℕ ↪ ℕ) (g : Ren) {a : AA p m} (ha : IsUnimodularVector a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.zM (gam U) lam ι (ln a i) = S.G (gam U) (m + 1) i (variableMap₂ g (fm ι a)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line a i), S.frameZeta_lineModule ok.pf ha hi, (S.isNormalPoint_exactJet ok.pf hi).eqv g _ (unif_form_of_unimodular ha)]

omit hU hI in
private theorem inner_zeta_eq_zero_of_disjoint_names {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : Sm p m} {N' : Sm p m'}
    (hN : IsAdmissibleModule N) (hN' : IsAdmissibleModule N') : ip (S.zM (gam U) lam ι N) (S.zM (gam U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.zM_inN_and_exists_livesOn ok hN
  let ⟨_, _, on'⟩ := S.zM_inN_and_exists_livesOn ok hN'
  inner_eq_zero_of_inN_of_livesOn (disjoint_names₃ h _ _ _ _) n on on'

variable [NeZero p]

omit hU hI in
private theorem G_red {m n : ℕ} (hm : m < n) {L : NameSampleSpace → ZMod (p ^ n)} (hL : Unif fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (red p (m + 1) ∘ L) =
      S.comb (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.comb_single ok.pf hL, ← S.G_up (Nat.succ_le_succ hi) hm]

theorem blocks {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n))
    (hj : ∀ β, j β < n) (hE : Unif fun ω α => E α ω) :
    Nonempty (Blocks (S.comb (gam U) n) (profileInnerProduct p (gam U) (gam U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := exists_block_renaming hj hE
  choose Ω X φ hφ e using fun β => S.exists_inverseDoubleCosetSystem hU hI ok (j β) (ι β)
  have lg : ∀ β, FiniteLengthSystem.PreservesLength ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.act_length g)
  have val : ∀ β N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ _ (lg β Unit) ((X β).ζ N) = g • S.zM (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, lg, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', inner_smul_invariant]
    exact S.inner_zeta_eq_zero_of_disjoint_names ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (fg_line _ _)), S.smul_zeta_line ok _ g (isUnimodularVector_eA_zero_add_smul _) (Nat.succ_le_succ hi),
      ← S.G_red ok (hj β) (unif_add_smul hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [fm, form_add, form_smul, form_single, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      red_add (hj β), red_mul (hj β), Z, X]
  · rw [val β _ (.inl (fg_line _ _)), S.smul_zeta_line ok _ g isUnimodularVector_eA_one (Nat.succ_le_succ hi),
      ← S.G_red ok (hj β) (unif_second_coordinate hE β) hi, fm, form_single, ← hg β true, Bool.toNat_true]

theorem exact (n : ℕ) : Exact (S.comb (gam U) n) (profileInnerProduct p (gam U) (gam U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.isZeta ok.pf ok.le⟩
  normal _ a hE := S.normal_comb ok.pf hE a
  blocks := S.blocks hU hI ok

end Sys
end AbcFoundations.WittJets
