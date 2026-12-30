module
public import AbcConjecture.Foundations.WittJets.ExactJets.Cone
public import AbcConjecture.Foundations.Preliminaries.ConeSums.Regrouping

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W}
namespace Sys
variable (S : Sys D)

def line (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : UniformVariablePoint W n := fun E =>
  finsetBoxSum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : NameSampleSpace → ZMod (p ^ n)}

theorem line_zero (γ : ℝ → ℝ≥0) (E : NameSampleSpace → ZMod (p ^ n)) : S.line γ n 0 E = 0 :=
  finsetBoxSum_eq_zero fun _ _ => HCone.zero_smul _

theorem line_smul (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : NameSampleSpace → ZMod (p ^ n)) :
    S.line γ n (t • a) E = t • S.line γ n a E := by
  rw [line, line, smul_finsetBoxSum]
  exact finsetBoxSum_congr₃ fun j _ => mul_smul _ _ _

theorem G_mem (hγ : IsWindowProfile p γ) {j : ℕ} (hj : j ≤ n) (E : NameSampleSpace → ZMod (p ^ n)) : Cone (S.gens n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem term_mem (hγ : IsWindowProfile p γ) (t : ℝ≥0) (j : Fin n) (E : NameSampleSpace → ZMod (p ^ n)) :
    Cone (S.gens n E) (t • S.G γ n (j + 1) E) := .smul t (S.G_mem hγ j.2 E)

theorem top_mem (E : NameSampleSpace → ZMod (p ^ n)) : Cone (S.gens n E) (FZ W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem line_mem (hγ : IsWindowProfile p γ) (hE : Unif E) (a : Fin n → ℝ≥0) : Cone (S.gens n E) (S.line γ n a E) :=
  (S.flat_gens hE).1.finsetBoxSum_mem fun j _ => S.term_mem hγ (a j) j E

theorem line_add (hγ : IsWindowProfile p γ) (hE : Unif E) (a b : Fin n → ℝ≥0) :
    S.line γ n (a + b) E = S.line γ n a E ⊞₂ S.line γ n b E := by
  rw [line, line, line, ← (S.flat_gens hE).1.finsetBoxSum_box₂ (fun j _ => S.term_mem hγ (a j) j E)
    fun j _ => S.term_mem hγ (b j) j E]
  exact finsetBoxSum_congr₃ fun j _ => (smul_box_smul _ _ _).symm

theorem line_single (hγ : IsWindowProfile p γ) (hE : Unif E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.line γ n a E = a j • S.G γ n (j + 1) E :=
  (S.flat_gens hE).1.finsetBoxSum_single₂ (Finset.mem_univ j) (S.term_mem hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, HCone.zero_smul]

theorem inner_line_eq_sum_min_mul_pip (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (hE : Unif E) (a b : Fin n → ℝ≥0) :
    ip (S.line γ n a E) (S.line γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * profileInnerProduct p γ γ') * b j' := by
  rw [line, line, (S.flat_gens hE).1.inner_boxF_boxF_eq_sum (fun j _ => S.term_mem hγ (a j) j E)
    fun j _ => S.term_mem hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [coneInner_smul_left, coneInner_smul_right, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem mass_line (hγ : IsWindowProfile p γ) (hE : Unif E) (a : Fin n → ℝ≥0) :
    ip (S.line γ n a E) (FZ W E) = Heights.mass n (profileLogIntegral p γ) a := by
  rw [coneInner_comm, line, (S.flat_gens hE).1.inner_finsetBoxSum (S.top_mem E) fun j _ => S.term_mem hγ (a j) j E, Heights.mass]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coneInner_smul_right, S.G_mass hγ j.2 hE]
  push_cast
  ring

theorem isNormalPoint_line (hγ : IsWindowProfile p γ) (a : Fin n → ℝ≥0) : IsNormalPoint (S.line γ n a) where
  eqv g E hE := by
    rw [line, renaming_smul_finsetBoxSum]
    exact finsetBoxSum_congr₃ fun j _ => by rw [smul_comm, (S.isNormalPoint_exactJet hγ j.2).eqv g E hE]
  inN E hE := ((S.flat_gens hE).2 _ (S.line_mem hγ hE a)).1

theorem line_unit (hγ : IsWindowProfile p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : Unif E) :
    S.line γ n a (fun ω => β * E ω) = S.line γ n a E :=
  finsetBoxSum_congr₃ fun j _ => by rw [S.G_unit hγ j.2 β hE]

private theorem box_box {E E' : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.gens n E) x) (hx' : Cone (S.gens n E) x') (hy : Cone (S.gens n E') y)
    (hy' : Cone (S.gens n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 hE
  have sub := (S.flat_gens h₁).2
  have sub' := (S.flat_gens h₂).2
  exact (N_prod_var ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem sh_add (hγ : IsWindowProfile p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : WindowJets.Sh χ (S.line γ n a) (S.line γ n b)) (s' : WindowJets.Sh χ (S.line γ n a') (S.line γ n b')) :
    WindowJets.Sh χ (S.line γ n (a + a')) (S.line γ n (b + b')) := fun E E' hE => by
  have hE' := WindowJets.unif_shear_one hE χ
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 hE
  have h₃ := (unif_pair_iff.1 hE').1
  have m := fun {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) => S.line_mem hγ hE
  rw [S.line_add hγ h₃, S.line_add hγ h₁, S.line_add hγ h₂, S.box_box hE' (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.box_box hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem sh_line (hγ : IsWindowProfile p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, Heights.lev a m ≤ Heights.lev b m) :
    WindowJets.Sh χ (S.line γ n a) (S.line γ n b) := by
  have single : ∀ (j : Fin n) t E, Unif E →
      S.line γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.line_single hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine WindowJets.pairs_induction (ι := Unit) 0
    (P := fun A B => WindowJets.Sh χ (S.line γ n fun k => A ((), k)) (S.line γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.sh_add hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.line_zero γ _).trans (S.line_zero γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem line_le_F (hγ : IsWindowProfile p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    ShiftLe (S.line γ n a) fun E => (lam * ∑ j, a j) • FZ W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [line]
  | succ m =>
    have top : WindowJets.Sh 1 (S.line γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.sh_line hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.line_single hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have isNormalPoint₂ := S.isNormalPoint_exactJet hγ (le_refl (m + 1))
    have mid : IsNormalPoint fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, isNormalPoint₂.eqv g E hE], fun E hE => (isNormalPoint₂.inN E hE).smul _⟩
    have last := (S.G_le_F hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (WindowJets.sh_one.1 top).trans (S.isNormalPoint_line hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, equivariant_varFiltration g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem isBoundedBorelProfile_low (hγ : IsWindowProfile p γ) (j i : ℕ) : IsBoundedBorelProfile p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, WindowJets.isBoundedBorelProfile_zero]

include S in
private theorem inner_digitSum_low_eq_min (hγ : IsWindowProfile p γ) (hE : Unif E) {j j' : ℕ} (hj : j ≤ n) :
    ip (digitSum D n (low γ j) E) (digitSum D n (low γ j') E) = (min j j' : ℕ) * profileInnerProduct p γ γ := by
  rw [(digitSum_add (isBoundedBorelProfile_low hγ j) (isBoundedBorelProfile_low hγ j') 1 hE).2.2, D.m_log (le_trans (by norm_num) S.p7),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => profileInnerProduct p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', profileInnerProduct]]
  simp

theorem near_line (hγ : IsWindowProfile p γ) (hE : Unif E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedBorelProfile p (δ i)) ∧ Near (ResidueFiltrationSum W n E) (S.line γ n a E) (digitSum D n δ E) := by
  obtain ⟨E', -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  obtain ⟨opp, -, -, keeps, -⟩ := xi_opp (D := D) hE hB
  have G : Gens (ResidueFiltrationSum W n E) (XiOpp W n B E) (WindowJets.digitCone D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = digitSum D n (low γ j) E := by
    refine ⟨opp, WindowJets.flat_digitCone hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact keeps δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, isBoundedBorelProfile_low hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.G_near hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.inner_digitSum_low_eq_min hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.line γ n a E) _ :=
    Span.finsetBoxSum₃ fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = digitSum D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.span_mem span
  exact ⟨δ, hδ, e ▸ G.span_near span⟩

end Sys
end AbcFoundations.WittJets
