module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.Displacement

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Θ}

theorem sh_indep (hX : Unif X) (hi : Indep X Z) (f : Θ → ℤ) :
    Unif (sh X fun ω => f (Z ω)) ∧ Indep (sh X fun ω => f (Z ω)) Z :=
  hi.shear hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem funOf_sh (f : Θ → ℤ) : FunOf (sh X fun ω => f (Z ω)) (pair X Z) := fun _ _ e => by
  simp only [sh, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem funOf_fst {A : NameSampleSpace → Γ} : FunOf A (pair A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem funOf_snd {A : NameSampleSpace → Γ} : FunOf Z (pair A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem funOf_refl : FunOf Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tower W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (NameSampleSpace → ZMod q) → W.M.F} {Θ : Type} {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Θ}

theorem up_label (h : Sh T j δ yo) (hX : Unif X) (hi : Indep X Z) {X' : NameSampleSpace → ZMod q} (hX' : Unif X')
    (hi' : Indep X' (pair X Z)) {g : Ren} (gX : variableMap₂ g X = fun ω => X ω + X' ω) (gX' : variableMap₂ g X' = X') (gZ : variableMap₂ g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : Fix Z y) :
    dist (g • (hiN η lam • FZ W X' ⊞₂ (yo (sh X fun ω => f (Z ω)) ⊞₂ y)))
      (hiN η lam • FZ W X' ⊞₂ (yo (sh X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := sh_indep hX hi f
  have fixF : Fix X' (hiN η lam • FZ W X') := fix_smul (fix_varFiltration hX'.1) _
  have moved : variableMap₂ g (sh X fun ω => f (Z ω)) = fun ω => (sh X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun gX ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun gZ ω
    simp only [sh, Function.comp, e₁, e₂, add_right_comm]
  rw [(N_cancel_var hi' ((inInvariantPolarCone_variableFiltration hX'.1).smul _) fixF ((h.eqv.fix hV).mono (funOf_sh f)) (hy.mono funOf_snd)).2,
    g_box, g_box, fixF g gX', hy g gZ, h.eqv g _ hV, moved]
  refine (dist_box _ _ _ _).trans ?_
  rw [dist_self, add_zero, box_comm, box_comm _ (yo (sh _ _))]
  exact h.up _ _ (unif_pair_iff.2 ⟨hV, hX', (hi'.mono funOf_refl (funOf_sh f)).symm⟩)

theorem up_step (h : Sh T j δ yo) (hX : Unif X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : Fix Z y) {L : CurveLat W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : Fix (pair X Z) u) (hs : Splits L ν ϑ R τ D (pair X Z) (fun i => yo (sh X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (hiN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : NameSampleSpace → ZMod q, Unif X' → hiN η lam * dist (FZ W X') ((FZ W X').clip a) ≤ τ) :
    LeUpToDist (δ + 2 * τ + D) (readOn X (prZ X u)) fun X => hiN η lam • FZ W X := by
  obtain ⟨X', hX', hi'⟩ := exists_indep (ZMod q) (hX.1.pair hi.2.1)
  obtain ⟨g, gX, gZ⟩ := exists_shear hX (hi'.assoc hi).2 fun c => Equiv.addRight c.1
  have gX' : variableMap₂ g X' = X' := congrArg (Prod.fst ∘ ·) gZ
  set x := hiN η lam • FZ W X'
  set xc := hiN η lam • (FZ W X').clip a
  have inN : InInvariantPolarCone x := (inInvariantPolarCone_variableFiltration hX'.1).smul _
  have fix : Fix X' x := fix_smul (fix_varFiltration hX'.1) _
  have range : InRange xc R := ((inRange_clip_self a _).smul _).mono ha
  have near : dist xc x ≤ τ := by rw [HCone.dist_smul, dist_comm]; exact clip X' hX'
  have moved := hs X' (fun _ => x) (fun _ => xc) x (L.constCurve xc) g (δ + 2 * τ) hX' hi' (fun _ => ⟨inN, fix, range, near⟩)
    inN fix ((L.inRange_evalFil 0).1 (by rwa [L.evalFil_constCurve])) (by simp [L.degreeFil_constCurve]) (by simp [L.degreeFil_constCurve])
    (fun _ => by rw [L.evalFil_constCurve]; linarith) (by rw [L.evalFil_constCurve]; linarith) fun i => by
      have unclip := dist_box xc (yo (sh X fun ω => f i (Z ω)) ⊞₂ y) x (yo (sh X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at unclip
      linarith [dist_move_le g (xc ⊞₂ (yo (sh X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (sh X fun ω => f i (Z ω)) ⊞₂ y)),
        up_label h hX hi hX' hi' gX gX' (congrArg (Prod.snd ∘ ·) gZ) (f i) hy]
  have pairMove : variableMap₂ g (pair X' X) = pair X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun gX' ω) (congrFun gX ω)
  have proj := (dist_smul_proj_le (g := g) (Z := pair X' X) (pairMove ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (pairMove ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans moved
  obtain ⟨eqv, self⟩ := readOn_eqv hX (fix_proj X u)
  rw [proj_pair_box_left hi' funOf_fst inN fix hu, g_box, fix g gX', ← self, eqv g X hX, gX, box_comm, box_comm x] at proj
  exact leUpToDist_of_unif_pair eqv (fun g E hE => by rw [smul_comm, smul_varFiltration g hE.1])
    (unif_pair_iff.2 ⟨hX, hX', (hi'.mono funOf_refl funOf_fst).symm⟩) proj

end AbcFoundations.JetTheory.MinimizerSplitting
