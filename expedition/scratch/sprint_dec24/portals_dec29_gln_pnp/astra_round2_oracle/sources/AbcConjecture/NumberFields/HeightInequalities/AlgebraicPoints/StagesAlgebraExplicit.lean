import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.StagesAlgebra
import AbcConjecture.NumberFields.Vojta.RationalFunctions.WittTowerAlgebra

noncomputable section
namespace AbcNumberFields.Extra.AllPoints
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Master AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
  AbcNumberFields.V.Rational.StagesAlgebraBasic
open AbcNumberFields.V.Rational (Killable)

namespace StagesAlgebraExplicitOf

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_dLe_of_one {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (ht0 : 0 ≤ t) {Q : O K dep}
    (hQ : Q ∈ weightedDegreeLE p dep K 1 c) : Q ∈ weightedDegreeLE p dep K ω (t * c) := by
  rw [mem_dLe] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) ht0)
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hdv : 0 ≤ dv p v := by unfold dv; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) hdv
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem ev_bar (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (bar p (fun _ : ι => m + 1) K P) = eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (bar p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, bar_X_succ, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (ev_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_eval_pow (m : ℕ) {γ : Type} (z : γ → WittVector p K) (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (botPow K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← botPow_apply, h, eval₂_comp_left, eval_map]
  rfl

theorem eq_sum_coeff_smul_monomial {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ} (mon : μ → σ →₀ ℕ)
    (hmon : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmon h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem bar_extendedRel_mem (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    bar p (fun _ : Extended α β μ => m + 1) K (map (botPow K m) (extendedRel den num e E mon q)) ∈
      null₀ p K (m + 1) k (fun i => eval₂ (WittVector.map C) (uni p (fun _ : Extended α β μ => m + 1) K)
        (extendedRel den num e E mon i)) := by
  have h := bar_rel_mem_null₀ (p := p) (K := K) m k hk (extendedRel den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem map_pull_rel (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → Extended α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (uni p (fun _ : Extended α β μ => n) K) (extendedRel den num e E mon (.inl l)) := by
  simp only [rel, wittEval, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul, map_pull_eval₂,
    map_pull_uni, extendedRel, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end StagesAlgebraExplicitOf

open StagesAlgebraExplicitOf in
set_option maxHeartbeats 1000000 in
theorem stagesAlgebraExplicitOf : StagesAlgebraExplicitOf := by
  intro tools N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden hmon hsurj hτ0 hτt hsm
    hkill hγ0 hγ1 hγ2 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, hPF, -⟩ := tools p (JetTheory.Kb p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have hSS : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have hEN : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hGκ : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hkS : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have hnat : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have hk1 : 1 ≤ k' := by nlinarith
  have hkk : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have hc₀ak : a + k ≤ c₀ := by omega
  have hc₀EN : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have ht0 : 0 ≤ t := (hτ0 (.inl (.inl u))).trans (hτt (.inl u))
  have hk'R : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast hnat
  push_cast at hk'R
  have hakR : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have hkkR : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  have hc₀akR : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast hc₀ak
  have hc₀ENR : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast hc₀EN
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have ha'0 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold Killable at hkill
  obtain ⟨𝒳, h𝒳k, h𝒳τ, hloc, h, hh0, hhom, htop⟩ := hkill
  set r : Pt p (β ⊕ Unit ⊕ μ × μ) (O (JetTheory.Kb p) fun _ : Extended α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (uni p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p))
      (extendedRel den num e E mon i) with hr
  set U : ℕ → Unit → O (JetTheory.Kb p) (fun _ : Extended α β μ => m + 1) := fun j _ =>
    bar p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) (X (stagePlace (β := β) (μ := μ) u j)) ^
      stageExponent a G j with hU
  set Nr := null₀ p (JetTheory.Kb p) (m + 1) k' r with hNr
  set Z := fun j => null p (JetTheory.Kb p) (m + 1) k' r τ γ U j with hZ
  have hx' : ∀ Q ∈ Z 3, ev (JetTheory.Kb p) (fun _ : Extended α β μ => m + 1) x Q = 0 := hx
  set bX := fun l : Extended α β μ => bar p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) (X l) with hbX
  set Db := bar p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p)
    (rename (Sum.inl ∘ Sum.inl) (map (botPow (JetTheory.Kb p) m) den)) with hDb
  set Hb := bar p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : Extended α β μ)) h) with hHb
  set P := pull p (JetTheory.Kb p) (m + 1) (Sum.inl : α ⊕ β → Extended α β μ) with hP
  have hyp248 := hPF (Sum.inl : α ⊕ β → Extended α β μ) Sum.inl_injective
  have hR1 : bX (.inr (.inl 1)) - (1 + bX (.inr (.inl 0)) * Db ^ E) ∈ Nr := by
    have h1 := bar_extendedRel_mem den num e E mon m k' hk1 (.inr (.inl ()))
    simp only [extendedRel, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have hR3 : ∀ b j, bX (.inr (.inr (.inr (b, j, true)))) - (bX (.inr (.inr (.inl b))) *
      bar p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : Extended α β μ)) (monomial (mon j) (1 : JetTheory.Kb p))) +
      bX (.inr (.inl 2)) * bX (.inr (.inr (.inr (b, j, false))))) ∈ Nr := by
    intro b j
    have h1 := bar_extendedRel_mem den num e E mon m k' hk1 (.inr (.inr (b, j)))
    simp only [extendedRel, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have hPτ : ∀ (ω : Extended α β μ → ℝ) c A, A ∈ weightedDegreeLE p (fun _ : α ⊕ β => m + 1) (JetTheory.Kb p) (ω ∘ Sum.inl) c →
      P A ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) ω c := fun ω c A hA => hyp248.1 ω c A hA
  have hP1 : ∀ c A, A ∈ weightedDegreeLE p (fun _ : α ⊕ β => m + 1) (JetTheory.Kb p) 1 c →
      P A ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 c := fun c A hA => hyp248.1 1 c A hA
  have hPbar : ∀ f : MvPolynomial (α ⊕ β) (JetTheory.Kb p),
      P (bar p _ (JetTheory.Kb p) f) = bar p _ (JetTheory.Kb p) (rename Sum.inl f) := hyp248.2.2.2.1
  have hPnull : (null₀ p (JetTheory.Kb p) (m + 1) k (rel p (JetTheory.Kb p) (m + 1) den num)).map P.toLinearMap ≤ Nr :=
    (Submodule.map_mono (null₀_mono hkk _)).trans (hyp248.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [map_pull_rel den num e E mon (m + 1) l])
  have hPmem : ∀ (M : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * weightedDegreeLE p (fun _ : α ⊕ β => m + 1) (JetTheory.Kb p) 1 c →
        P A ∈ M.map P.toLinearMap * weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 c)).2 fun B hB => hP1 c B hB) h1
  have hPden : P (denBar p (JetTheory.Kb p) (m + 1) (β := β) den) = Db := by
    rw [denBar_eq_bar, hPbar, rename_rename]
  have hPu : P (xBar p (JetTheory.Kb p) (m + 1) (β := β) u) = bX (.inl (.inl u)) := by
    rw [xBar_eq_bar, hPbar, rename_X]
  have hPh : P (bar p _ (JetTheory.Kb p) (rename (fun s => Sum.inl (e s)) h)) = Hb := by
    rw [hPbar, rename_rename]
    rfl
  have hX1 : ∀ l, bX l ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 1 := fun l => by
    simpa using bar_X_mem_dLe (p := p) (K := JetTheory.Kb p) m (1 : Extended α β μ → ℝ) l (by norm_num)
  have hXτ : ∀ l, bX l ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) τ (τ l) :=
    fun l => bar_X_mem_dLe m τ l (hτ0 l)
  have hdegD : (rename (Sum.inl ∘ Sum.inl : α → Extended α β μ) (map (botPow (JetTheory.Kb p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((totalDegree_map_le _ den).trans hden)
  have hDb1 : Db ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 N := by
    refine dLe_mono_right ?_ (bar_mem_dLe_mul_totalDegree m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast hdegD
  have hDbτ : Db ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) τ (t * N) := by
    refine dLe_mono_right ?_ (bar_mem_dLe_mul_totalDegree m _ τ t ht0 fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdegD) ht0
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact hτt _
  have hHb1 : Hb ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 κ := by
    refine dLe_mono_right ?_ (bar_mem_dLe_mul_totalDegree m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have hxBar1 : xBar p (JetTheory.Kb p) (m + 1) (β := β) u ∈ weightedDegreeLE p (fun _ : α ⊕ β => m + 1) (JetTheory.Kb p) 1 1 := by
    rw [xBar_eq_bar]
    simpa using bar_X_mem_dLe (p := p) (K := JetTheory.Kb p) m (1 : α ⊕ β → ℝ) (.inl u) (by norm_num)
  have hU0 : ∀ f, U 0 f = bX (.inr (.inl 1)) := fun _ => pow_one _
  have hU1 : ∀ f, U 1 f = bX (.inl (.inl u)) ^ a := fun _ => rfl
  have hU2 : ∀ f, U 2 f = bX (.inr (.inl 2)) ^ G := fun _ => rfl
  have hstage : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, hBrel⟩ := hloc Q hQ
    have hY1 : Q - xBar p (JetTheory.Kb p) (m + 1) (β := β) u ^ a * B ∈
        weightedDegreeLE p (fun _ : α ⊕ β => m + 1) (JetTheory.Kb p) 1 (a + k) :=
      sub_mem (dLe_mono_right (by linarith) (h𝒳k hQ))
        (dLe_mono_right (le_of_eq (by ring)) (dLe_mul (dLe_pow hxBar1 a) hB))
    have hPY : P (Q - xBar p (JetTheory.Kb p) (m + 1) (β := β) u ^ a * B) = P Q - bX (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, hPu]
    have hgY : Db ^ E * P (Q - xBar p (JetTheory.Kb p) (m + 1) (β := β) u ^ a * B) ∈
        Nr * weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 k := by
      have h1 := hPmem _ k _ hBrel
      rw [map_mul, map_pow, hPden] at h1
      exact mul_le_mul' hPnull le_rfl h1
    have hYZ : P (Q - xBar p (JetTheory.Kb p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine mem_null_succ (j := 0) (dLe_mono_right (by linarith) (hP1 _ _ hY1)) ?_ fun f => ?_
      · have h1 := hPτ τ _ _ (mem_dLe_of_one (ω := τ ∘ Sum.inl) (fun l => hτt l) ht0 hY1)
        refine dLe_mono_right ?_ h1
        nlinarith
      · rw [hU0 f]
        exact mem_mul_of_le le_sup_left le_rfl (mem_span_sup_mul_of_mul_mem (N := Nr) le_rfl (k := 0)
          (mem_mul_dLe_of_mem le_rfl hR1) (hX1 _) (hP1 _ _ hY1) hgY (by linarith) (by linarith) (by linarith))
    refine mem_null_succ (j := 1) (dLe_mono_right hkkR (hP1 _ _ (h𝒳k hQ)))
      (dLe_mono_right hγ1 (hPτ τ _ _ (h𝒳τ hQ))) fun f => ?_
    rw [hU1 f, show P Q = bX (.inl (.inl u)) ^ a * P B + P (Q - xBar p (JetTheory.Kb p) (m + 1) (β := β) u ^ a * B)
      by rw [hPY]; ring]
    refine add_mem ?_ (mem_mul_dLe_of_mem (by linarith) (Submodule.mem_sup_right hYZ))
    exact mem_mul_of_le (le_sup_left.trans le_sup_left) (dLe_mono_right hkkR)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => hstage Q hQ
  have htop' : Db ^ E * Hb ^ a' ∈ (Z 2 ⊔ Nr) * weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 k := by
    have h1 := hPmem _ k _ htop
    rw [map_mul, map_pow, map_pow, hPden, hPh, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV hPnull) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have hHsum : Hb = ∑ j, α' j • bar p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : Extended α β μ)) (monomial (mon j) (1 : JetTheory.Kb p))) := by
    have h1 := congrArg (fun F => bar p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : Extended α β μ)) F)) (eq_sum_coeff_smul_monomial mon hmon hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have hsum1 : ∀ (b : μ) (flag : Bool), ∑ j, α' j • bX (.inr (.inr (.inr (b, j, flag)))) ∈
      weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have hκ2 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, Db ^ E * (∑ j, α' j • bX (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈ Z 3 := by
    intro b
    have hrel : ∑ j, α' j • bX (.inr (.inr (.inr (b, j, true)))) - (bX (.inr (.inr (.inl b))) * Hb +
        bX (.inr (.inl 2)) * ∑ j, α' j • bX (.inr (.inr (.inr (b, j, false))))) ∈ Nr := by
      rw [hHsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (hR3 b j)
    have hx2 : bX (.inr (.inr (.inl b))) * Hb ∈ weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 (κ + 2) :=
      dLe_mono_right (by linarith) (dLe_mul (hX1 _) hHb1)
    have hz2 : bX (.inr (.inl 2)) * ∑ j, α' j • bX (.inr (.inr (.inr (b, j, false)))) ∈
        weightedDegreeLE p (fun _ : Extended α β μ => m + 1) (JetTheory.Kb p) 1 (κ + 2) :=
      dLe_mono_right (by linarith) (dLe_mul (hX1 _) (hsum1 b false))
    have hdiff := pow_sub_pow_mem (M := Nr) (by linarith) (dLe_mono_right (by linarith) (hsum1 b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine mem_null_succ (j := 2) ?_ ?_ fun f => ?_
    · refine dLe_mono_right ?_ (dLe_mul (dLe_pow hDb1 E) (dLe_pow (hsum1 b true) (a' + G)))
      push_cast
      nlinarith
    · refine dLe_mono_right ?_ (dLe_mul (dLe_pow hDbτ E) (dLe_pow (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (dLe_mono_right (hsm b j) (hXτ _))) (a' + G)))
      push_cast
      nlinarith
    rw [hU2 f, show Db ^ E * (∑ j, α' j • bX (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • bX (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (bX (.inr (.inr (.inl b))) * Hb +
        bX (.inr (.inl 2)) * ∑ j, α' j • bX (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * Db ^ E +
      Db ^ E * (bX (.inr (.inr (.inl b))) * Hb +
        bX (.inr (.inl 2)) * ∑ j, α' j • bX (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (mem_mul_dLe_of_le (le_sup_right.trans le_sup_left) ?_ (mul_mem_mul_dLe hdiff (dLe_pow hDb1 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hin : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : O (JetTheory.Kb p) (fun _ : Extended α β μ => m + 1), Db ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : O (JetTheory.Kb p) (fun _ : Extended α β μ => m + 1))) =
        (a' + G).choose i • (Db ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : O (JetTheory.Kb p) (fun _ : Extended α β μ => m + 1), Db ^ E * ((y * Hb) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (Db ^ E * Hb ^ a') * (y ^ (a' + j) * Hb ^ j * z ^ (a' + G - (a' + j))) from fun y z => by ring]
      refine mem_mul_dLe_of_le (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mul_mem_mul_dLe htop' (dLe_mul (dLe_mul (dLe_pow (hX1 _) _) (dLe_pow hHb1 j)) (dLe_pow hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub hin]
        push_cast
        ring
      rw [hc]
      push_cast
      have hjG : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : O (JetTheory.Kb p) (fun _ : Extended α β μ => m + 1),
        Db ^ E * (y ^ i * (bX (.inr (.inl 2)) * z) ^ (G + q)) =
          bX (.inr (.inl 2)) ^ G * (Db ^ E * y ^ i * z ^ G * (bX (.inr (.inl 2)) * z) ^ q) from fun y z => by ring]
      refine mem_mul_of_le (le_sup_left.trans le_sup_left) (dLe_mono_right ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (dLe_mul (dLe_mul (dLe_mul (dLe_pow hDb1 E) (dLe_pow hx2 i)) (dLe_pow (hsum1 b false) G)) (dLe_pow hz2 q)))
      have hiq : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have hevX : ∀ l, ev (JetTheory.Kb p) (fun _ : Extended α β μ => m + 1) x (bX l) = (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [hbX, ev_bar, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have hden0 : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have hdet0 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have hdet : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [hdet]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply hh0
    rw [eq_sum_coeff_smul_monomial mon hmon hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have hrow : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdetq : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hall b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hfrob := RingHom.map_det (iterateFrobenius (JetTheory.Kb p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, hfrob]
      exact hdetq
    exact hdet0 ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := hrow
  have hev := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at hev
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) hev
  · rw [hDb, ev_bar, eval_rename]
    have h2 := pow_ne_zero (p ^ m) hden0
    rw [coeff_eval_pow] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, hevX]
    exact hb

end AbcNumberFields.Extra.AllPoints
