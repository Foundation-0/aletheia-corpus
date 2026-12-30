module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.UpperError

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

variable {Γ Δ Θ : Type}

theorem funOf_pair {Γ' : Type} {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {Z : NameSampleSpace → Γ'} (hA : FunOf A Z) (hB : FunOf B Z) :
    FunOf (pair A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem box_rearrange {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {Z : NameSampleSpace → Θ}
    (hA : Indep A (pair B Z)) (hB : Indep B Z) {a b y d : W.M.F} (na : InInvariantPolarCone a) (fa : Fix A a) (nb : InInvariantPolarCone b)
    (fb : Fix B b) (fy : Fix Z y) (fd : Fix Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have fb' : Fix (pair B Z) b := fb.mono funOf_fst
  have fy' : Fix (pair B Z) y := fy.mono funOf_snd
  have fd' : Fix (pair B Z) d := fd.mono funOf_snd
  rw [← (N_cancel_var hA na fa fb' (fix_box fy' fd')).2, ← (N_cancel_var hA na fa fy' (fix_box fb' fd')).2,
    box_comm y (b ⊞₂ d), ← (N_cancel_var hB nb fb fd fy).2, box_comm d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tower W n lam η}
  {j : ℕ} {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)}

abbrev Phi (T : Tower W n lam η) (j : ℕ) (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (ln E₁ E₂ s) ⊞₂ hiN η lam • T.G j E₂

omit [Fact p.Prime] in
theorem unif_ln_and_indep {Z : NameSampleSpace → Θ} (h₁ : Unif E₁) (hi : Indep E₁ (pair E₂ Z)) (s : ℤ) :
    Unif (ln E₁ E₂ s) ∧ Indep (ln E₁ E₂ s) (pair E₂ Z) :=
  hi.shear h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem unif_pair_line (h : Unif (pair E₁ E₂)) (s : ℤ) : Unif (pair (ln E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := unif_pair_iff.1 h
  obtain ⟨u, i⟩ := unif_ln_and_indep h₁ (hi.mono funOf_refl (funOf_pair funOf_refl funOf_refl)) s
  exact unif_pair_iff.2 ⟨u, h₂, i.mono funOf_refl funOf_fst⟩

theorem phi_exact (hj : j < n) (h : Unif (pair E₁ E₂)) (s : ℤ) :
    InInvariantPolarCone (Phi T j E₁ E₂ s) ∧ Fix (pair E₁ E₂) (Phi T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := unif_pair_iff.1 (unif_pair_line h s)
  have fq := (T.q_normalPoint j hj).eqv.fix u
  have fG := fix_smul ((T.GIsNormalPoint j hj.le).eqv.fix h₂) (hiN η lam)
  refine ⟨(N_box_var i ((T.q_normalPoint j hj).inN _ u) fq fG).2 (((T.GIsNormalPoint j hj.le).inN _ h₂).smul _),
    fix_box (fq.mono fun _ _ e => ?_) (fG.mono funOf_snd)⟩
  simp only [ln, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (NameSampleSpace → ZMod q) → W.M.F} {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Θ}

abbrev res (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem dn_label (hj : j < n) (h : Sh T j δ yo) (hX : Unif X) (hi : Indep X Z) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E)
    (fE : FunOf E Z) (h₁ : Unif E₁) (h₂ : Unif E₂) (i₁ : Indep E₁ (pair E₂ (pair X Z))) (i₂ : Indep E₂ (pair X Z))
    {g : Ren} (g₁ : variableMap₂ g E₁ = fun ω => E₁ ω + res p n (X ω)) (g₂ : variableMap₂ g E₂ = fun ω => E₂ ω + E ω)
    (gZ : variableMap₂ g (pair X Z) = pair X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : pr (fun ω => res p n (X ω) + s * E ω ≠ res p n (sh X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', Unif L → Unif L' → pr (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (Phi T j E₁ E₂ s ⊞₂ (yo (sh X fun ω => f (Z ω)) ⊞₂ hiN η lam • T.G j E)))
      (Phi T j E₁ E₂ s ⊞₂ (yo (sh X fun ω => f (Z ω)) ⊞₂ hiN η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := sh_indep hX hi f
  obtain ⟨hL, iL⟩ := unif_ln_and_indep h₁ i₁ s
  set V := sh X fun ω => f (Z ω)
  have fV : FunOf V (pair X Z) := funOf_sh f
  have fE' : FunOf E (pair X Z) := fun _ _ e => fE _ _ (Prod.mk.inj e).2
  have iV : Indep (ln E₁ E₂ s) V := iL.mono funOf_refl fun _ _ e => fV _ _ (Prod.mk.inj e).2
  have q := T.q_normalPoint j hj
  have G := T.GIsNormalPoint j hj.le
  have fy : Fix (pair X Z) (yo V) := (h.eqv.fix hV).mono fV
  have fd : Fix (pair X Z) (hiN η lam • T.G j E) := fix_smul ((G.eqv.fix hE).mono fE') _
  have flat := (T.G_flat j hj.le).smul (hiN η lam) E₂ E (unif_pair_iff.2 ⟨h₂, hE, i₂.mono funOf_refl fE'⟩)
  rw [box_rearrange iL i₂ (q.inN _ hL) (q.eqv.fix hL) ((G.inN _ h₂).smul _) (fix_smul (G.eqv.fix h₂) _) fy fd,
    g_box, g_box, g_box, fy g gZ, fd g gZ, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (dist_box _ _ _ _).trans ?_
  have shift := h.dn V hV _ hL iV
  have hL' : Unif fun ω => ln E₁ E₂ s ω + res p n (V ω) := (iV.shear hL fun c => Equiv.addRight (res p n c)).1
  have near := mod _ _ (hL.variableMap₃ g) hL' (le_of_eq_of_le (congrArg pr (funext fun ω => ?_)) wrap)
  · have tri := dist_box (T.q j (variableMap₂ g (ln E₁ E₂ s))) (yo V) (T.q j fun ω => ln E₁ E₂ s ω + res p n (V ω)) (yo V)
    rw [dist_self] at tri ⊢
    linarith [dist_triangle (T.q j (variableMap₂ g (ln E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => ln E₁ E₂ s ω + res p n (V ω)) ⊞₂ yo V) (T.q j (ln E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + res p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : variableMap₂ g (ln E₁ E₂ s) ω = ln E₁ E₂ s ω + (res p n (X ω) + s * E ω) := by
      simp only [ln, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem dn_project (hj : j < n) (h₁ : Unif E₁) (h₂ : Unif E₂) (i₁ : Indep E₁ (pair E₂ (pair X Z)))
    (i₂ : Indep E₂ (pair X Z)) {g : Ren} (g₁ : variableMap₂ g E₁ = fun ω => E₁ ω + res p n (X ω)) (gX : variableMap₂ g X = X)
    {u : W.M.F} (hu : Fix (pair X Z) u) :
    dist (T.q j (fun ω => E₁ ω + res p n (X ω)) ⊞₂ prZ X u) (T.q j E₁ ⊞₂ prZ X u) ≤
      dist (g • (Phi T j E₁ E₂ 0 ⊞₂ u)) (Phi T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.q_normalPoint j hj
  have G := T.GIsNormalPoint j hj.le
  have fG : Fix E₂ (hiN η lam • T.G j E₂) := fix_smul (G.eqv.fix h₂) _
  have zero : ln E₁ E₂ 0 = E₁ := funext fun ω => by simp [ln]
  have pairMove : variableMap₂ g (pair E₁ X) = pair (fun ω => E₁ ω + res p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun gX ω)
  have proj := dist_smul_proj_le (g := g) (Z := pair E₁ X) (pairMove ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (pairMove ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (Phi T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [Phi, zero, ← (N_cancel_var i₁ (q.inN _ h₁) (q.eqv.fix h₁) (fG.mono funOf_fst) (hu.mono funOf_snd)).2,
    proj_pair_box_box i₁ i₂ funOf_fst (q.inN _ h₁) (q.eqv.fix h₁) ((G.inN _ h₂).smul _) fG hu, g_box, q.eqv g _ h₁, g₁,
    fix_proj X u g gX]

theorem dn_step (hj : j < n) (h : Sh T j δ yo) (hX : Unif X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : Unif fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : CurveLat W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : Fix (pair X Z) u)
    (hs : Splits L ν ϑ R τ D (pair X Z) (fun i => yo (sh X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (hiN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, Unif (pair E₁ E₂) → dist (Phi T j E₁ E₂ s) ((Phi T j E₁ E₂ s).clip a) ≤ τ)
    (curve : ∀ E₁ E₂, Unif (pair E₁ E₂) → ∃ χ : Fil L.S, InRange χ R ∧ L.dgF χ ≠ ∞ ∧ ϑ * (L.dgF χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evF (s : AlgebraicClosure (ZMod p)) χ) (Phi T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, pr (fun ω => res p n (X ω) + c i * ε (Z ω) ≠ res p n (sh X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', Unif L → Unif L' → pr (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : NameSampleSpace → ZMod q) (hX' : Unif X') :
    LeShift (δ + κ + 4 * τ + D) (T.q j) X' (res p n) (readOn X (prZ X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := exists_indep (ZMod (p ^ n)) (hX.1.pair hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := exists_indep (ZMod (p ^ n)) (h₂.1.pair i₂.2.1)
  have h₁₂ : Unif (pair E₁ E₂) := unif_pair_iff.2 ⟨h₁, h₂, i₁.mono funOf_refl funOf_fst⟩
  have i₁₂ := (i₁.assoc i₂).1
  obtain ⟨g, gE, gZ⟩ := exists_shear h₁₂ i₁₂ fun z => Equiv.addRight (res p n z.1, ε z.2)
  have g₁ : variableMap₂ g E₁ = fun ω => E₁ ω + res p n (X ω) := congrArg (Prod.fst ∘ ·) gE
  have g₂ : variableMap₂ g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) gE
  obtain ⟨χ, range, fin, dg, near⟩ := curve E₁ E₂ h₁₂
  have moved := hs (pair E₁ E₂) (fun i => Phi T j E₁ E₂ (c i)) (fun i => (Phi T j E₁ E₂ (c i)).clip a)
    (Phi T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(phi_exact hj h₁₂ _).1, (phi_exact hj h₁₂ _).2,
      (inRange_clip_self a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (phi_exact hj h₁₂ 0).1
    (phi_exact hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ near (c i)) (by simpa using near 0) fun i => by
      set v := yo (sh X fun ω => f i (Z ω))
      have inner := dist_box v y v (hiN η lam • T.G j fun ω => ε (Z ω))
      have outer := dist_box ((Phi T j E₁ E₂ (c i)).clip a) (v ⊞₂ y) (Phi T j E₁ E₂ (c i))
        (v ⊞₂ hiN η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (Fil.clip _ _)] at outer
      linarith [dist_move_le g ((Phi T j E₁ E₂ (c i)).clip a ⊞₂ (v ⊞₂ y))
        (Phi T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ hiN η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        dn_label hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ gZ (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := readOn_eqv hX (fix_proj X u)
  refine leShift_all (T.q_normalPoint j hj).eqv eqv (E := E₁) (X := X) (unif_pair_iff.2 ⟨h₁, hX, i₁.mono funOf_refl
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (dn_project hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) gZ) hu).trans moved

end AbcFoundations.JetTheory.MinimizerSplitting
