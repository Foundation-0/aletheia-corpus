import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF)
open AbcNumberFields.E.Scale (app Sep)
open AbcNumberFields.G (Blk BlockVariableName)

private theorem loc_of_values {σ : Type} [Finite σ] (Z : σ → IVar) (hZ : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (JetTheory.Loc.pi hZ).comp f

private theorem rename_app_comm {σ τ : Type} (g : GG) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IVar) :
    mvF g (app φ Z) = app φ (mvF g Z) :=
  rfl

theorem anchorSmallOf : AnchorSmallOf := by
  intro hRung hShear hBox hLattice A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hMap, -, -, -, -, hOffMv, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hLimitIsoSymmetric,
    hTransferStatement₂, -, -, -, -, -⟩ := AbcNumberFields.E.varTop
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨gL, hLoff, hLd⟩, hKeep, -⟩ := hLattice K dep τ hN hS R q m hG
  have hRL := hRung K dep τ hN hS
  have hSL := hShear K dep τ hN hS
  have hZ : ∀ α, Loc (R.Z α) := R.conf.1
  have hπ := hN.prob.1
  have hSep : Sep (fun β : Blk dep => (Sum.inr (β, false) : VariableIndex K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have hSize : ∀ (β : Blk dep) (I : K.C), |((y (G.Blk.l β) I : ℤ) : ℝ)| *
      Real.exp (sz K dep (.inr (β, true)) + 2 * K.x * K.r + K.zX) ≤
        Real.exp (sz K dep (.inr (β, false))) := by
    intro β I
    simp only [sz]
    calc |((y (G.Blk.l β) I : ℤ) : ℝ)| * Real.exp (K.zX + 2 * K.x * K.r + K.zX)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.zX + 2 * K.x * K.r + K.zX) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.zX + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.zW := Real.exp_le_exp.2 (by linarith [hN.zs.1, hN.zs.2.2.2.1])
  obtain ⟨gW, hWoff⟩ := ((hBox K hN).2 R.Z (sz K dep) R.conf hRL.card.1).2.2
    (fun β : Blk dep => (Sum.inr (β, false) : VariableIndex K dep)) (fun β => .inr (β, true))
    (fun β => y (G.Blk.l β)) hSep hSize
  have hW : Off (mvF gW R.Z) (app (shW K dep y) R.Z) (K.π / 4) := hWoff
  have hWinl : Off (mvF gW (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : UpperChainIndex K dep × K.C) (ω : NameSampleSpace) => app (shW K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hMap _ _ _ hW fun (x : UpperChainIndex K dep × K.C) v => v (.inl x.1, x.2)
  have eInl : (fun (x : UpperChainIndex K dep × K.C) (ω : NameSampleSpace) => app (shW K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hSL.shW_inl y _ x.1 x.2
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
      have h1 : K.L * K.er 0 = K.er 13 * K.J := Ctx.Nums.L_mul_geomScale 0
      have h2 : (K.Q : ℝ) ^ 2 * K.er 13 = K.er 11 := hN.pow_mul_geomScale rfl
      rw [Ctx.Nums.geomScale_zero] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.er 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have e73 : K.L * K.er 60 = K.er 73 * K.J := Ctx.Nums.L_mul_geomScale 60
    have h73 : K.er 73 ≤ K.er 11 := hN.geomScale_antitone (by norm_num)
    have h11 : 100 * K.er 11 ≤ K.er 10 := hN.hundred_mul_geomScale_le (by norm_num)
    have h11p := hN.geomScale_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.er 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.Q_pos.le 2) hN.lam_pos.le))
        (mul_nonneg (by norm_num) (hN.geomScale_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((gL⁻¹ * gW * gL) • R.pt q m) (R.pt q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.er 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hlog
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.er 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.er 60) := mul_le_mul_of_nonneg_right hmlog hB
      _ = (4 * K.er 11 + 3 * K.er 73) * K.J := by
          linear_combination 4 * e11 + 3 * e73
      _ ≤ K.er 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJ.le
  ·
    have E1 : Off (mvF gL R.F) (fun (x : BlockVariableName dep × K.C) (ω : NameSampleSpace) =>
        each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base K dep τ x.1, x.2))
        (K.π / 4) :=
      hMap _ _ _ hLoff fun (x : BlockVariableName dep × K.C) v => v (base K dep τ x.1, x.2)
    have hLocF : ∀ x, Loc (mvF gL R.F x) := fun x => (hZ _).variableMap₅ gL
    have hLocL : ∀ x : BlockVariableName dep × K.C, Loc (fun ω : NameSampleSpace =>
        each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base K dep τ x.1, x.2)) :=
      fun x => loc_of_values R.Z hZ fun v =>
        each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) v (base K dep τ x.1, x.2)
    have E2 := hOffMv _ _ _ gW hLocF hLocL E1
    have E4 : Off (mvF gW (fun (x : BlockVariableName dep × K.C) (ω : NameSampleSpace) =>
          each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base K dep τ x.1, x.2)))
        (fun (x : BlockVariableName dep × K.C) (ω : NameSampleSpace) =>
          each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) (shW K dep y fun α => R.Z α ω)
            (base K dep τ x.1, x.2)) (K.π / 4) :=
      hMap _ _ _ hW fun (x : BlockVariableName dep × K.C) v =>
        each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) v (base K dep τ x.1, x.2)
    have E5 : (fun (x : BlockVariableName dep × K.C) (ω : NameSampleSpace) =>
          each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) (shW K dep y fun α => R.Z α ω)
            (base K dep τ x.1, x.2)) =
        app (frV K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rr K τ l))
          (fun (x : BlockVariableName dep × K.C) (ω : NameSampleSpace) =>
            each (chainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (hSL.ladder_shear (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [E5] at E4
    have E6 := hMap _ _ _ (hLimitIsoSymmetric _ _ _ E1) fun (x : BlockVariableName dep × K.C) v =>
      frV K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rr K τ l)) v x
    have T : Off (mvF gW (mvF gL R.F))
        (app (frV K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rr K τ l)) (mvF gL R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      hTransferStatement₂ _ _ _ _ _ (hTransferStatement₂ _ _ _ _ _ E2 E4) E6
    have hLoc1 : ∀ x, Loc (mvF gW (mvF gL R.F) x) := fun x => ((hZ _).variableMap₅ gL).variableMap₅ gW
    have hLoc2 : ∀ x, Loc (app (frV K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rr K τ l))
        (mvF gL R.F) x) := fun x =>
      loc_of_values (mvF gL R.F) hLocF fun v =>
        frV K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rr K τ l)) v x
    have E7 := hOffMv _ _ _ gL⁻¹ hLoc1 hLoc2 T
    have hInv : mvF gL⁻¹ (mvF gL R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : mvF (gL⁻¹ * gW * gL) R.F = mvF gL⁻¹ (mvF gW (mvF gL R.F)) := by
      rw [hComp, hComp]
    rw [rename_app_comm, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end AbcNumberFields.DegreeFree.Layer.Bounded
