import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

section Blocks
open AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Dg : Digits W} [W.IsDense] (S : Sys Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : Ok p (gam U) lam)
include ok

private theorem smul_modelZeta_line {m : ℕ} (ι : ℕ ↪ ℕ) (g : JetTheory.Ren) {a : AA p m} (ha : IsUnimodularVector a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.zM (gam U) lam ι (ln a i) = S.G (gam U) (m + 1) i (variableMap₂ g (fm ι a)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line a i), S.frameZeta_lineModule ok.pf ha hi, (S.isNormalPoint_exactJet ok.pf hi).eqv g _ (unif_form_of_unimodular ha)]

private theorem inner_modelZeta_eq_zero_of_disjoint {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : Sm p m} {N' : Sm p m'}
    (hN : IsAdmissibleModule N) (hN' : IsAdmissibleModule N') : ip (S.zM (gam U) lam ι N) (S.zM (gam U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.zM_inN_and_exists_livesOn ok hN
  let ⟨_, _, on'⟩ := S.zM_inN_and_exists_livesOn ok hN'
  JetTheory.inner_eq_zero_of_inN_of_livesOn (disjoint_names₃ h _ _ _ _) (S.zM_inN_and_exists_livesOn ok hN).1 on on'

variable [NeZero p]

private theorem G_red {m n : ℕ} (hm : m < n) {L : NameSampleSpace → ZMod (p ^ n)} (hL : Unif fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (JetTheory.red p (m + 1) ∘ L) =
      S.comb (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.comb_single ok.pf hL, ← S.G_up (Nat.succ_le_succ hi) hm]

private def blocksOf {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : Unif fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : JetTheory.Ren)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, variableMap₂ g (JetTheory.coord (p ^ (j β + 1)) (ι β (Bool.toNat b))) = JetTheory.red p (j β + 1) ∘ E (β, b))
    (Ω : σ → FiniteLengthSystem.{0} (Kb p)) (X : ∀ β, ExactModuleSystem (j β) (Ω β) (profileInnerProduct p (gam U) (gam U)))
    (φ : ∀ β, (Ω β).toPP.Hom W.M.toPP) (hφ : ∀ β, FiniteLengthSystem.PreservesLength (φ β))
    (e : ∀ β N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ (φ β) (hφ β Unit) ((X β).ζ N) = S.zM (gam U) lam (ι β) N) :
    Blocks (S.comb (gam U) n) (profileInnerProduct p (gam U) (gam U)) j E :=
  have val : ∀ β N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.act_length g)) Unit) ((X β).ζ N) =
      g • S.zM (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), lg := fun β => (hφ β).comp (W.act_length g)
    orth := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', inner_smul_invariant]
      exact inner_modelZeta_eq_zero_of_disjoint S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    lineZ := fun β y i hi => by
      rw [val β _ (.inl (fg_line _ _)), smul_modelZeta_line S ok _ g (isUnimodularVector_eA_zero_add_smul _) (Nat.succ_le_succ hi),
        ← G_red S ok (hj β) (unif_add_smul hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [fm, form_add, form_smul, form_single, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        JetTheory.red_add (hj β), JetTheory.red_mul (hj β), Z, X]
    lineX := fun β i hi => by
      rw [val β _ (.inl (fg_line _ _)), smul_modelZeta_line S ok _ g isUnimodularVector_eA_one (Nat.succ_le_succ hi),
        ← G_red S ok (hj β) (unif_second_coordinate hE β) hi, fm, form_single, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem isFrame_pairRow (z : Witt p) : IsFrame (pairRow z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [pairRow] at this

private theorem isFrame_lineRow {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : Witt p) :
    IsFrame (lineRow β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [lineRow] at this

private def pick {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem pairRow_mul_pick {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : Witt p) :
    pairRow z * (pick β).map (Int.cast : ℤ → Witt p) = lineRow β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, pairRow, lineRow, pick, h]

private theorem sum_pick {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → NameSampleSpace → ZMod q)
    (b : Bool) (ω : NameSampleSpace) : ∑ α, ((pick β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [pick]

end Action

theorem actionOfPlanes : ActionOfPlanes := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree planes ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := exists_block_renaming hj hE
  choose Ω X φ hφ e using fun β => S.exists_inverseDoubleCosetSystem hU hI ok (j β) (ι β)
  refine ⟨blocksOf S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨ξ', hξ'⟩ := full (j β)
  obtain ⟨c, hc⟩ := planes (j β) ξ' (ι β) (Ω β) (X β) (φ β) (hφ β) hξ' (e β) z
  have hZ : Unif fun ω α => JetTheory.red p (j β + 1) (E α ω) := unif_red_pi hE fun _ => hj β
  have hpair : Unif fun ω b => JetTheory.red p (j β + 1) (E (β, b) ω) :=
    hZ.comp (JetTheory.balanced_hom (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hpoint : ∀ b ω, pairVars (fm (ι β) (eA 0 : AA p (j β))) (fm (ι β) (eA 1 : AA p (j β))) 0 b (g.1.symm ω) =
      JetTheory.red p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [pairVars, fm, JetTheory.form_single] using this
  have hV0 : Unif fun ω b => pairVars (fm (ι β) (eA 0 : AA p (j β))) (fm (ι β) (eA 1 : AA p (j β))) 0 b ω := by
    convert hpair.variableMap₃ g⁻¹ using 1
    funext ω b
    simp [← hpoint, Equiv.Perm.inv_def]
  have rhs : ξ E (lineRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • ξ' (pairVars (fm (ι β) (eA 0 : AA p (j β))) (fm (ι β) (eA 1 : AA p (j β))) 0) (pairRow z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (lineRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = ξ' (fun α ω => JetTheory.red p (j β + 1) (E α ω)) (lineRow β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ ξ' hξ hξ' E (lineRow β z) hE (isFrame_lineRow β z) trivial).symm
      _ = ξ' (fun α ω => JetTheory.red p (j β + 1) (E α ω)) (pairRow z * (pick β).map (Int.cast : ℤ → Witt p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [pairRow_mul_pick]
      _ = ξ' (fun b ω => ∑ α, ((pick β b α : ℤ) : ZMod (p ^ (j β + 1))) * JetTheory.red p (j β + 1) (E α ω))
          (pairRow z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hξ'.2.pull _ _ _ _ hZ (by convert hpair using 1; funext ω b; exact sum_pick β (fun α ω => JetTheory.red p (j β + 1) (E α ω)) b ω) (isFrame_pairRow z)).symm
      _ = ξ' (fun b => variableMap₂ g (pairVars (fm (ι β) (eA 0 : AA p (j β))) (fm (ι β) (eA 1 : AA p (j β))) 0 b))
          (pairRow z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_pick β (fun α ω => JetTheory.red p (j β + 1) (E α ω)) b ω).trans (hpoint b ω).symm
      _ = _ := (hξ'.2.frameRuleEquivariant _ _ _ g hV0 (isFrame_pairRow z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have near := (near_homFiltration (W.act_length g)).2 (hD x hx)
  rw [homFiltration_unit_smul (W.act_length g), map_wittUnipotent _ _ (W.act_length g)] at near
  beta_reduce
  rw [rhs]
  exact near

end AbcNumberFields.DegreeFree.Continued
