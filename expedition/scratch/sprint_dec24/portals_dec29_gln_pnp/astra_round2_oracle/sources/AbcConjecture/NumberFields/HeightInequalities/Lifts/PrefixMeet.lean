import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

private theorem unif_of_inv {α β : Type} [Fintype α] [Fintype β] {V : NameSampleSpace → α} (h : Unif V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : Unif fun ω => f (V ω) :=
  GradedStructure.unif_bij h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem box_pull {Γ Δ : Type} {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x) (hy : Fix Z' y) (hy' : Fix Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [box_comm y' (x ⊞₂ y), (N_cancel_var h hN hx hy hy').2]

theorem prefixMeet : PrefixMeet := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', hE', ind⟩ := exists_indep (ZMod (p ^ (j + 1))) hE.1
  have u : Unif (pair E E') := unif_pair_iff.2 ⟨hE, hE', ind.symm⟩
  obtain ⟨κ, hκ⟩ := hiD_add (p := p) j
  have four : Unif fun ω => ((dig p 0 (E ω), dig p 0 (E' ω)), (hiD p j (E ω), hiD p j (E' ω))) :=
    (GradedStructure.unif_bij u ((bijective_digit_hiD j).prodMap (bijective_digit_hiD j))).comp
      (balanced_equiv (Equiv.prodProdProdComm _ _ _ _))
  let N : NameSampleSpace → ZMod p := dig p 0 ∘ E
  let N' : NameSampleSpace → ZMod p := dig p 0 ∘ E'
  let L : NameSampleSpace → ZMod (p ^ j) := hiD p j ∘ E
  let L' : NameSampleSpace → ZMod (p ^ j) := hiD p j ∘ E'
  let S : NameSampleSpace → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : Unif (pair N (pair N' (pair L' S))) := unif_of_inv four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : Unif (pair N' (pair N (pair S L'))) := unif_of_inv four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : Unif (pair N (pair N' (pair L L'))) := unif_of_inv four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨uN, hA₁, iA⟩ := unif_pair_iff.1 hA
  obtain ⟨uN', hA₂, iA'⟩ := unif_pair_iff.1 hA₁
  obtain ⟨uL', uS, -⟩ := unif_pair_iff.1 hA₂
  obtain ⟨-, hB₁, iB⟩ := unif_pair_iff.1 hB
  obtain ⟨-, -, iB'⟩ := unif_pair_iff.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := unif_pair_iff.1 hC
  obtain ⟨-, uLL, iC'⟩ := unif_pair_iff.1 hC₁
  obtain ⟨uEE, -, iEE⟩ := unif_pair_iff.1 (GradedStructure.unif_add u)
  have part₁ : FunOf (pair N' fun ω => E ω + E' ω) (pair N' (pair N S)) := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (bijective_digit_hiD j).1 ?_⟩
    simp only [Prod.mk.injEq, digit_zero_add, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have part₂ : FunOf (pair N' (pair N S)) (pair N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (dig p 0) e.2
    have h := congrArg (hiD p j) e.2
    rw [digit_zero_add, digit_zero_add, e.1] at d
    have eN := add_right_cancel d
    rw [hκ, hκ, e.1, eN] at h
    exact ⟨e.1, eN, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (variableMap₂ g E)
    rw [smul_comm, hq.eqv g E hE]
  have eqvP : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (unif_pair_iff (E := dig p 0 ∘ E) (E' := hiD p j ∘ E)).1
      (GradedStructure.unif_bij hE (bijective_digit_hiD j))
    show g • ρ • pre R q E = ρ • pre R q (variableMap₂ g E)
    rw [smul_comm, pre, pre, g_box, smul_comm g R, smul_varFiltration g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := FZ W N'
  set Q := ρ • q L'
  set F' := l • FZ W fun ω => E ω + E' ω with hF'
  have na : InInvariantPolarCone a := inInvariantPolarCone_variableFiltration uN'.1
  have fa : Fix N' a := fix_varFiltration uN'.1
  have nb : InInvariantPolarCone (l • FZ W N) := (inInvariantPolarCone_variableFiltration uN.1).smul l
  have fb : Fix N (l • FZ W N) := (cone_fix N).1.smul l _ (fix_varFiltration uN.1)
  have fc : Fix S (l • FZ W S) := (cone_fix S).1.smul l _ (fix_varFiltration uS.1)
  have fQ : Fix L' Q := (cone_fix L').1.smul ρ _ (hq.eqv.fix uL')
  have nF : InInvariantPolarCone F' := (inInvariantPolarCone_variableFiltration uEE.1).smul l
  have fF : Fix (fun ω => E ω + E' ω) F' := (cone_fix _).1.smul l _ (fix_varFiltration uEE.1)
  have oE : FunOf N' E' := fun _ _ e => congrArg (dig p 0) e
  have oE' : FunOf L' E' := fun _ _ e => congrArg (hiD p j) e
  have fsa : ∀ c : ℝ≥0, Fix N' (c • a) := fun c => (cone_fix N').1.smul c _ fa
  have fY : Fix E' (Q ⊞₂ s • a) := (cone_fix E').1.box _ (fQ.mono oE') _ ((fsa s).mono oE)
  have key : ρ • pre R q E' ⊞₂ F' = l • FZ W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • FZ W S)) := by
    have iNS : Indep N' (pair N S) := iB.mono (ShiftOrder.funOf_refl _) fun _ _ e => by
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • FZ W N ⊞₂ l • FZ W S) := by
      rw [hF', ← smul_box, ← smul_box, ← smul_box, ← (varFiltration_pair (iEE.symm.mono oE (ShiftOrder.funOf_refl _))).1,
        varFiltration_congr part₁ part₂, (varFiltration_pair iNS).1, (varFiltration_pair (iB'.mono (ShiftOrder.funOf_refl _) (ShiftOrder.funOf_fst _ _))).1]
    have o₁ : FunOf S (pair N' (pair L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : FunOf N' (pair N' (pair L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have o₃ : FunOf L' (pair N' (pair L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have fDB : Fix (pair N' (pair L' S)) (l • FZ W S ⊞₂ l • a) := (cone_fix _).1.box _ (fc.mono o₁) _ ((fsa l).mono o₂)
    have fY' : Fix (pair N' (pair L' S)) (Q ⊞₂ s • a) := (cone_fix _).1.box _ (fQ.mono o₃) _ ((fsa s).mono o₂)
    have prod := (N_prod_var iA' (na.smul l) (na.smul s) (by rw [smul_box_smul]; exact na.smul _) (fsa l) (fsa s)
      (fc.mono (ShiftOrder.funOf_snd _ _)) (fQ.mono (ShiftOrder.funOf_fst _ _))).2.2
    rw [pre, smul_box, smul_smul, box_comm _ Q, ← hs, ← ConeCalculus.box_ray_box,
      box_comm (Q ⊞₂ s • a ⊞₂ l • a) F', box_comm (Q ⊞₂ s • a) (l • a),
      ← box_pull iEE nF fF ((fsa l).mono oE) fY, box_comm F' (l • a), split,
      box_pull iA nb fb (fc.mono o₁) ((fsa l).mono o₂), box_pull iA nb fb fDB fY', box_comm (l • FZ W S) (l • a),
      box_comm Q (s • a), prod, smul_box_smul, add_comm l s, box_comm (l • FZ W S) Q]

  have fU : Fix (pair L L') (Q ⊞₂ l • FZ W S) := (cone_fix _).1.box _ (fQ.mono (ShiftOrder.funOf_snd _ _)) _
    (fc.mono fun _ _ e => by simp only [pair, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have oEN : FunOf E (pair N L) := fun _ _ e => (bijective_digit_hiD j).1 e
  have oNE : FunOf (pair N L) E := fun _ _ e => by simp only [pair, N, L, Function.comp, e]
  calc meet W l (fun E => ρ • pre R q E) E = prZ E (ρ • pre R q E' ⊞₂ F') := meet_eq eqvP l u
    _ = prZ (pair N L) (l • FZ W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • FZ W S))) := by rw [key, proj_congr_of_funOf oEN oNE]
    _ = l • FZ W N ⊞₂ prZ L (Q ⊞₂ l • FZ W S) :=
      proj_pair_box_box iC iC' (ShiftOrder.funOf_fst _ _) nb fb (na.smul _) (fsa _) fU
    _ = pre l (meet W l fun E => ρ • q E) E := by rw [pre, meet_eq eqv l uLL]

end AbcNumberFields.E.LiftsP
