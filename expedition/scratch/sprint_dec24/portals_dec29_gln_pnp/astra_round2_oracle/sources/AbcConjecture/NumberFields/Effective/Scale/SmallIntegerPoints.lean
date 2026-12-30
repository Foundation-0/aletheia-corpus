import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

private theorem loc_of_values {σ : Type} [Fintype σ] (Z : σ → IVar) (hZ : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (JetTheory.Loc.pi hZ).comp f

private theorem fr_apply {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : BlockVariableName dep → IVar) (α : BlockVariableName dep) (ω : NameSampleSpace) :
    G.fr dep z E α ω = G.fr dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem fr_eq {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : BlockVariableName dep → IVar) :
    G.fr dep z E = fun α ω => G.fr dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => fr_apply z E α ω

private theorem moveFamily_frame {ι : Type} {dep : ι → ℕ} (g : GG) (z : ι → ℤ) (E : BlockVariableName dep → IVar) :
    mvF g (G.fr dep z E) = G.fr dep z (mvF g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem anchorSmallOf : AnchorSmallOf := by
  intro kits _ hShear hShearMove hLattice A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hMap, -, -, -, -, hOffMv, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hLimitIsoSymmetric, hTransferStatement₂,
    -, -, -, -, -⟩ := kits.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨gL, hLoff, hLd⟩, hKeep, -⟩ := hLattice K dep τ hN hS R q m hG
  have hSL := hShear K dep τ hN hS
  have hZ : ∀ α, Loc (R.Z α) := R.conf.1
  have hπ := hN.prob.1
  have hSep : Sep (fun β : Blk dep => (Sum.inr (β, false) : EffectiveVariableIndex K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have hSize : ∀ β : Blk dep, |((y (G.Blk.l β) : ℤ) : ℝ)| * Real.exp (sz K dep (.inr (β, true)) + K.zX) ≤
      Real.exp (sz K dep (.inr (β, false))) := by
    intro β
    simp only [sz]
    calc |((y (G.Blk.l β) : ℤ) : ℝ)| * Real.exp (K.zX + K.zX)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.zX + K.zX) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.zX) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.zW := Real.exp_le_exp.2 hN.zs.2.2.2.1
  obtain ⟨gW, hWoff⟩ := hShearMove K hN (fun β : Blk dep => (Sum.inr (β, false) : EffectiveVariableIndex K dep))
    (fun β => .inr (β, true)) (fun β => y (G.Blk.l β)) R.Z (sz K dep) hSep hS.card R.conf hSize
  have hWinl : Off (mvF gW (R.Z ∘ Sum.inl)) (fun (x : EffectiveUpperChainIndex K dep) (ω : NameSampleSpace) => app (shW K dep y) R.Z (.inl x) ω)
      (K.π / 4) := hMap _ _ _ hWoff fun (x : EffectiveUpperChainIndex K dep) v => v (.inl x)
  have eInl : (fun (x : EffectiveUpperChainIndex K dep) (ω : NameSampleSpace) => app (shW K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact hSL.shW_inl y _ x
  rw [eInl] at hWinl
  have hWd : dist (gW • R.pt q m) (R.pt q m) ≤ m * (3 * K.er 60) :=
    hKeep gW (le_trans hWinl (by linarith))
  refine ⟨gL⁻¹ * gW * gL, ?_, ?_⟩
  ·
    have hdist : dist ((gL⁻¹ * gW * gL) • R.pt q m) (R.pt q m) ≤
        2 * dist (gL • R.pt q m) (R.pt q m) + dist (gW • R.pt q m) (R.pt q m) := by
      calc dist ((gL⁻¹ * gW * gL) • R.pt q m) (R.pt q m)
          = dist (gW • gL • R.pt q m) (gL • R.pt q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul gL, smul_inv_smul]
        _ ≤ dist (gW • gL • R.pt q m) (gW • R.pt q m) + dist (gW • R.pt q m) (R.pt q m) +
            dist (R.pt q m) (gL • R.pt q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (gL • R.pt q m) (R.pt q m) + dist (gW • R.pt q m) (R.pt q m) := by
            rw [_root_.dist_smul, dist_comm (R.pt q m)]; ring
    have hlog : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hmlog : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.zs.1])
    have hJ := hN.J_pos
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.er 11 * K.J := by
      have h1 : K.L * K.er 0 = K.er 13 * K.J := Ctx.Nums.L_mul_errorUnit 0
      have h2 : (K.Q : ℝ) ^ 2 * K.er 13 = K.er 11 := hN.pow_mul_errorUnit rfl
      rw [Ctx.Nums.errorUnit_zero] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.er 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have e73 : K.L * K.er 60 = K.er 73 * K.J := Ctx.Nums.L_mul_errorUnit 60
    have h73 : K.er 73 ≤ K.er 11 := hN.er_anti_of_le (by norm_num)
    have h11 : 100 * K.er 11 ≤ K.er 10 := hN.hundred_mul_er_le_of_lt (by norm_num)
    have h11p := hN.errorUnit_pos₂ 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.er 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.Q_pos.le 2) hN.lam_pos.le))
        (mul_nonneg (by norm_num) (hN.errorUnit_pos₂ 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((gL⁻¹ * gW * gL) • R.pt q m) (R.pt q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.er 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hlog
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.er 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.er 60) := mul_le_mul_of_nonneg_right hmlog hB
      _ = (4 * K.er 11 + 3 * K.er 73) * K.J := by
          linear_combination 4 * e11 + 3 * e73
      _ ≤ K.er 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJ.le
  ·
    have E1 : Off (mvF gL R.F)
        (fun α ω => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (base K dep τ α)) (K.π / 4) :=
      hMap _ _ _ hLoff fun α v => v (base K dep τ α)
    have hLocF : ∀ α, Loc (mvF gL R.F α) := fun α => (hZ _).variableMap₅ gL
    have hLocL : ∀ α, Loc ((fun α ω => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (base K dep τ α) : BlockVariableName dep → IVar) α) :=
      fun α => loc_of_values R.Z hZ fun v => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) v (base K dep τ α)
    have E2 := hOffMv _ _ _ gW hLocF hLocL E1
    have E4 : Off (mvF gW (fun α ω => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (base K dep τ α)))
        (fun α ω => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) (shW K dep y fun α' => R.Z α' ω) (base K dep τ α))
        (K.π / 4) :=
      hMap _ _ _ hWoff fun α v => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) v (base K dep τ α)
    have E5 : (fun α (ω : NameSampleSpace) => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) (shW K dep y fun α' => R.Z α' ω)
          (base K dep τ α)) =
        G.fr dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rr K τ l))
          (fun α ω => effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (base K dep τ α)) := by
      funext α ω
      rw [fr_apply]
      have h := congrFun (hSL.ladder_shear (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [E5] at E4
    have E6 := hMap _ _ _ (hLimitIsoSymmetric _ _ _ E1) fun α v => G.fr dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rr K τ l)) v α
    rw [← fr_eq, ← fr_eq] at E6
    have T := hTransferStatement₂ _ _ _ _ _ (hTransferStatement₂ _ _ _ _ _ E2 E4) E6
    have hLoc1 : ∀ α, Loc (mvF gW (mvF gL R.F) α) := fun α => ((hZ _).variableMap₅ gL).variableMap₅ gW
    have hLoc2 : ∀ α, Loc (G.fr dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rr K τ l)) (mvF gL R.F) α) := by
      intro α
      rw [fr_eq]
      exact loc_of_values (mvF gL R.F) hLocF fun v => G.fr dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rr K τ l)) v α
    have E7 := hOffMv _ _ _ gL⁻¹ hLoc1 hLoc2 T
    have hInv : mvF gL⁻¹ (mvF gL R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : mvF (gL⁻¹ * gW * gL) R.F = mvF gL⁻¹ (mvF gW (mvF gL R.F)) := by
      rw [hComp, hComp]
    rw [moveFamily_frame, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end AbcNumberFields.E.Scale
