import ZilberPink.Siegel.HeightBound.Endomorphisms.Orbits
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem act_mul (l2 : L2) (β α : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act (β * α).1 τ = act β.1 (act α.1 τ) := by
  obtain ⟨a1, a2, -, a4⟩ := l2 g
  rw [a1, a1, a1, Submonoid.coe_mul, toQ_mul]
  exact ((a4 _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem act_one (l2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  rw [(l2 g).1, show toQ (1 : Sp g).1 = 1 from symplecticCast_one (R := ℚ)]; exact ((l2 g).2.2.1 τ).1
theorem conjugateHom_apply {G : Type} [Group G] (α : Sp g) (ρ : G →* Sp g) (γ : G) : conjugateHom₂ α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem frac_mono {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    Frac K c q → Frac K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem small_mono {τ : Pt g} {Y Y' : ℝ} (h : Y ≤ Y') : Small τ Y → Small τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem two_exp {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem exists_eq_one_add_four_smul {x : MatrixTensorSquare₂ g ℤ} (h : DvdEntries 4 (x - 1)) : ∃ z : MatrixTensorSquare₂ g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem linearModFour_adjointTensor_mul {G : Type} [Group G] (σ σ' : G →* Sp g) (h : ∀ γ, Cong 4 (σ γ).1 1) (h' : ∀ γ, Cong 4 (σ' γ).1 1)
    (y : MatrixTensorSquare₂ g ℤ) : LinearModFour fun γ => AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := exists_eq_one_add_four_smul (dvdEntries_four_adjointTensor_sub_one _ (h γ))
  obtain ⟨q, hq⟩ := exists_eq_one_add_four_smul (dvdEntries_four_adjointTensor_sub_one _ (cong_inv _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, adjointTensor_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (spn : OrbitSpanShortBasis) (gp : GeneralPositionModPrime) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* Sp g) (A : Set G)
    (y : MatrixTensorSquare₂ g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, Cong 4 (σ γ).1 1) → (∀ γ, Cong 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → Bd (Real.exp Y ^ c₁) y → GeneratorsBounded σ A (Real.exp Y ^ c₁) → GeneratorsBounded σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ Nb → ∀ v v' : MatrixTensorSquare₂ g ℤ, ((∀ γ, DvdEntries l (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ * v - v' * (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹))) →
        l ∣ m) → Frac K c fun γ => DvdEntries l (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ * v - v' * (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹)) := by
  obtain ⟨c₃, spn⟩ := spn g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := exists_mul_pow_le_pow_of_two_le (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 m2 => ?_⟩
  obtain ⟨b, -⟩ := spn G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨Nb, n1, n2, n3⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (linearModFour_adjointTensor_mul σ σ' f f' y) (hB.trans (le_pow_succ_of_two_le hB _))
    fun k γ hw => bd_mono (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * Nb, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul m2 n2 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (n3 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (frac_mono (fun _ k => k) (by omega))

theorem sml (en : NormaliserIdealBound) (gn : AdmissibleAlgebraBound) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ),
    Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, Adm' 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → Small (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, gn⟩ := gn g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, 𝔥', N, h1, h2, h3, h4⟩ := gn G ρ 𝒯 A a τ₀ Y D hb
  refine small_mono ?_ (en G ρ 𝒯 𝔥 𝔥' N D.fam s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have h6 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem sizes (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := exists_mul_pow_le_pow_of_two_le C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem oneBranchSecondTypeOfParts_holds : OneBranchSecondTypeOfParts := fun l2 l11 eq1 _ spn t3 gp r2 en gn gmv g c₀ => by
  obtain ⟨C, hC, eq1⟩ := eq1 g
  obtain ⟨_, -, t3⟩ := t3 g
  obtain ⟨c₁, sz⟩ := sizes C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin spn gp g c₁ c₂
  obtain ⟨c₄, sml⟩ := sml en gn g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 t3' => ?_⟩
  have D' := (gmv g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (gmv g).2 α _ ha.1.1
  obtain ⟨𝔥', hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3 𝔥 _ N v ((l11 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α 𝔥' hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_exp D'.two
  obtain ⟨z1, -, z3, z4⟩ := sz _ hE
  have m0 := D.fam.mem _ D.base.2.2.2.1 false
  have m1 := (act_mem_siegel_and_complexStructure_act l2 α m0).1
  have hb' := bd_mono hb le
  have bd : ∀ γ : Sp g, Eqv (Real.exp (Y + 1)) (act α.1 (τ₀ false)) (act γ.1 (act α.1 (τ₀ false))) → _ := fun γ h =>
    (((eq1 _ m1).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : GeneratorsBounded (conjugateHom₂ α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨bd_mono (bd _ (D'.eq x hx false)).1 z3, bd_mono (bd _ (D'.eq x hx false)).2 z3⟩
  have e : ∀ γ, (conjugateHom₂ α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, symplectic_val_mul_inv]; rfl
  have bT : Bd (Real.exp (Y + 1) ^ c₁) (adT ((conjugateHom₂ α (ρ false) T).1 - 1)) := by
    refine bd_mono (entryBound_adTensor (bd_sub (bd _ ?_).1 bd_one)) z4
    have k := (((eq1 _ m0).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 _ m0).1).2 _ (by linarith [two_exp hY]) hT).2.1 _ le
    have := (((eq1 _ m0).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← act_mul l2 _ _ m0, conjugateHom_apply, inv_mul_cancel_right, act_mul l2 _ _ m0]
  refine (r2 G _ _ A _ T 𝔥' N _ D'.fam D.gen (hE.trans z1) sh bT (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((l11 g _).2.1 𝔥' ha'.1).1 hp' (hN.trans (le.trans z1))).imp
    (fun h => g1 _ (small_mono (up hY (by omega)) (sml G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ 𝔥' ha' h)))
    fun ⟨m, k1, k2, k3⟩ => ?_
  · simpa [conjugateHom_apply] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * symplectic_val_inv_mul α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : Sp g, spR ℤ γ = γ.1 := fun γ => by ext; simp [spR]
    have := isSymplecticLie_AdR α _ t3'
    rwa [AdR, z, z] at this
  · obtain ⟨Nb, n1, n2, n3⟩ := fin G _ _ A _ _ K m D.gen (D'.fam.four false) (D'.fam.four false) D'.two
      (hE.trans z1) bT sh sh k1 k2
    refine ⟨Nb, n1, n2.trans (Real.exp_le_exp.2 ?_), fun l hl hd => frac_mono (fun γ h => ?_) (by omega)
      (n3 l hl hd _ _ fun h => k3 l fun γ => by simpa only [conj_sub] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [conj_sub, e, ← adjointTensor_conj_adTensor]
      convert dvdEntries_mul_right (dvdEntries_mul_left (AdjointTensor α) h) (AdjointTensor α⁻¹) using 1
      generalize adT ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) AdjointTensor α * x * adjointTensor_inv_mul α * v * AdjointTensor α⁻¹ - AdjointTensor α * v * adjointTensor_inv_mul α * x * AdjointTensor α⁻¹

theorem oneBranchFirstTypeOfParts_holds : OneBranchFirstTypeOfParts := fun l2 l11 eq1 _ spn t3 gp fc r1 en gn gmv g c₀ => by
  obtain ⟨C, hC, eq1⟩ := eq1 g
  obtain ⟨_, -, t3⟩ := t3 g
  obtain ⟨c₁, sz⟩ := sizes C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin spn gp g c₁ c₂
  obtain ⟨c₄, sml⟩ := sml en gn g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN mb cl q0 q1 ne => ?_⟩
  let β : Bool → Sp g := fun j => cond j (α * κ⁻¹) α
  have D' := (gmv g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (gmv g).2 α _ ha.1.1
  obtain ⟨𝔥', hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3 𝔥 _ N v ((l11 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α 𝔥' hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_exp D'.two
  have hE' : 1 ≤ Real.exp Y := by linarith [two_exp hY]
  obtain ⟨z1, z2, z3, -⟩ := sz _ hE
  have m0 := D.fam.mem _ D.base.2.2.2.1
  have m1 := D'.fam.mem _ D'.base.2.2.2.1
  have mb' := (act_mem_siegel_and_complexStructure_act l2 α mb).1
  have mk := (act_mem_siegel_and_complexStructure_act l2 κ mb).1
  have eb : act (α * κ⁻¹).1 (act κ.1 b) = act α.1 b := by rw [← act_mul l2 _ _ mb, inv_mul_cancel_right]
  have hb' := bd_mono hb le
  have b1 := (((eq1 _ (m1 false)).2.2.2 _ mb').2 _ hE' ((((eq1 _ (m0 false)).2.2.2 _ mb).2 _ hE' q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have q2 := (((eq1 _ (m0 true)).2.2.2 _ mk).2 _ hE' q1).2.2.2.1 (α * κ⁻¹)
  rw [eb] at q2
  have b2 := bd_mono ((((eq1 _ mb').2.2.2 _ (m1 true)).2 _ hE'
    (((eq1 _ (m1 true)).2.2.2 _ mb').2 _ hE' q2).1).2.2.2.2.1 _ b1)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have bd : ∀ j, ∀ x ∈ A, ∀ B, Bd B (cx (mv β τ₀ j)) → _ := fun j x hx B h =>
    (((eq1 _ (m1 j)).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, GeneratorsBounded (conjugateHom₂ (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨bd_mono (bd false x hx _ hb').1 z3, bd_mono (bd false x hx _ hb').2 z3⟩
    · exact ⟨bd_mono (bd true x hx _ b2).1 z2, bd_mono (bd true x hx _ b2).2 z2⟩
  have cl' : (fun _ => act α.1 b) ∈ closure (mv β '' 𝒯) := by
    have co : ContinuousOn (mv β) {τ | ∀ j, τ j ∈ siegel g} := continuousOn_pi.2 fun j => by
      simp only [mv, (l2 g).1]
      exact ((l2 g).2.2.2 _ ((l2 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (act κ.1 b) b) (by rintro (_ | _); exacts [mb, mk])).mono
      D.fam.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact eb.symm
  have hs' : mv β s ∈ mv β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ 𝔥' N _ ((fc g).2 G _ _ D'.fam).1 D.gen (hE.trans z1) sh ⟨cl', fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.fam.mem _ hs'⟩ ((l11 g _).2.1 𝔥' ha'.1).1 hp' (hN.trans (le.trans z1)) fun h => ne ?_).imp
    (fun h => g1 _ (small_mono (up hY (by omega)) (sml G _ _ A _ _ _ D' hb' _ hs' 𝔥' ha' h)))
    fun ⟨m, k1, k2, k3⟩ => ?_
  · have : act (κ * α⁻¹).1 (act (α * κ⁻¹).1 (s true)) = act (κ * α⁻¹).1 (act α.1 (s false)) := congrArg _ h
    rwa [← act_mul l2 _ _ (D.fam.mem s hs _), ← act_mul l2 _ _ (D.fam.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, act_one l2] at this
  · obtain ⟨Nb, n1, n2, n3⟩ := fin G _ _ A 1 _ K m D.gen (D'.fam.four true) (D'.fam.four false) D'.two
      (hE.trans z1) (bd_mono bd_one (by linarith)) (sh true) (sh false) k1 k2
    refine ⟨Nb, n1, n2.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => frac_mono (fun γ h => ?_) (by omega)
      (n3 l hl hd _ (AdjointTensor (α * κ⁻¹) * v' * AdjointTensor (α * κ⁻¹)⁻¹) fun h => k3 l _ fun γ => by
        simpa only [mul_one, ← adjointTensor_mul] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : AdjointTensor (conjugateHom₂ (β true) (ρ true) γ) * 1 * AdjointTensor (conjugateHom₂ (β false) (ρ false) γ)⁻¹ =
          AdjointTensor (α * κ⁻¹) * AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹) * AdjointTensor α⁻¹ := by
        simp only [mul_one, ← adjointTensor_mul, conjugateHom_apply, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert dvdEntries_mul_right (dvdEntries_mul_left (AdjointTensor (α * κ⁻¹)) h) (AdjointTensor α⁻¹) using 1
      generalize AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) AdjointTensor δ * x * adjointTensor_inv_mul α * v * AdjointTensor α⁻¹ - AdjointTensor δ * v' * adjointTensor_inv_mul δ * x * AdjointTensor α⁻¹

end SiegelZilberPink.SiegelHeightBound.G
