module

public import AbcConjecture.Foundations.JetTheory.SubspacePoints.AdaptedFrames
public import AbcConjecture.Foundations.JetTheory.SubspacePoints.FiniteSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

namespace SubspacePoints
def pt (G : UniformVariablePoint W j) (c : Prop) [Decidable c] : UniformVariablePoint W (j + 1) := fun L => if c then fOf G L else G.up (j + 1) L
theorem zFr_eq (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) (s : Finset ℕ) (d : ℕ) :
    zFr G g s d = finsetBoxSum (Finset.range d) fun l => pt G (l ∈ s) (fE (fr g l)) := rfl
theorem pt_pos (G : UniformVariablePoint W j) {c : Prop} [Decidable c] (hc : c) : pt G c = fOf G := funext fun _ => ite_eq_left hc
theorem pt_neg (G : UniformVariablePoint W j) {c : Prop} [Decidable c] (hc : ¬c) : pt G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem unif_frameVector (g : FinitaryGLZModPow p j) (l : ℕ) : Unif (fE (fr g l)) := uniform_of_reduceVecModP_ne_zero (reduceVecModP_fr_ne g l)
theorem indep_fr (g : FinitaryGLZModPow p j) (s : Finset ℕ) : IndepF fun i : s => fE (fr g i) :=
  (unif_pi_iff.1 (unif_fr g (Function.Embedding.subtype (· ∈ s)))).2
theorem indep_univ {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → NameSampleSpace → Γ}
    (hE : Unif fun ω α => E α ω) : IndepF fun i : (Finset.univ : Finset σ) => E i :=
  (unif_pi_iff.1 (hE.comp (balanced_equiv (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem unif_two {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → NameSampleSpace → Γ}
    (hE : Unif fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : Unif (pair (E a) (E b)) :=
  hE.comp (balanced_hom ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem unif_update {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → NameSampleSpace → Γ}
    (hE : Unif fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    Unif fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (balanced_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem form_sum {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    form q ι (∑ β, c β • a β) = lin c fun β => form q ι (a β) := by
  classical
  funext ω
  rw [lin]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [form]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, form_add, form_smul, ← ih]
theorem lin_updateRow {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → NameSampleSpace → R)
    (a : σ) (r : σ → R) :
    (fun α => lin (M.updateRow a r α) E) = Function.update (fun α => lin (M α) E) a (lin r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : NameSampleSpace → ZMod (p ^ (j + 1))}
include h hG
theorem isNormalPoint_pt : IsNormalPoint (pt G c) := by
  by_cases hc : c
  exacts [pt_pos G hc ▸ hG.f_normalPoint h, pt_neg G hc ▸ (hG.read_up h j.le_succ).1]
theorem pt_unit (β : (ZMod (p ^ (j + 1)))ˣ) (hL : Unif L) : pt G c (fun ω => β * L ω) = pt G c L := by
  by_cases hc : c
  exacts [pt_pos G hc ▸ hG.f_unit h β hL, pt_neg G hc ▸ (hG.read_up h j.le_succ).2.2.2.1 β L hL]
theorem pt_le (hc : c → c') : ShiftLe (pt G c) (pt G c') := by
  by_cases h₁ : c
  · rw [pt_pos G h₁, pt_pos G (hc h₁)]
    exact hG.f_flat h
  by_cases h₂ : c'
  · rw [pt_neg G h₁, pt_pos G h₂]
    exact hG.le_f
  · rw [pt_neg G h₁, pt_neg G h₂]
    exact (hG.read_up h j.le_succ).2.1
theorem pt_le_F : ShiftLe (pt G c) (FZ W) := by
  by_cases hc : c
  exacts [pt_pos G hc ▸ hG.f_le_F h, pt_neg G hc ▸ (hG.read_up h j.le_succ).2.2.1]
theorem pt_shift (hL : Unif (pair L L')) :
    pt G c (fun ω => L ω + p * L' ω) ⊞₂ pt G c' L' = pt G c L ⊞₂ pt G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (pt_le h hG hc).nsmul (isNormalPoint_pt h hG).eqv (isNormalPoint_pt h hG).eqv p hL
  · rw [pt_pos G (Classical.not_imp.1 hc).1, pt_neg G (Classical.not_imp.1 hc).2]
    exact hG.f_shift h hL
theorem pt_mem (hL : Unif L) : InInvariantPolarCone (pt G c L) ∧ Fix L (pt G c L) := ⟨(isNormalPoint_pt h hG).inN L hL, (isNormalPoint_pt h hG).eqv.fix hL⟩

theorem finsetBoxSum_shear {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → NameSampleSpace → ZMod (p ^ (j + 1))}
    (hE : Unif fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : pt G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ pt G (b ∈ s) (E b) = pt G (a ∈ s) (E a) ⊞₂ pt G (b ∈ s) (E b))
    {E' : σ → NameSampleSpace → ZMod (p ^ (j + 1))} (hE' : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    Unif (fun ω α => E' α ω) ∧
      finsetBoxSum Finset.univ (fun α => pt G (α ∈ s) (E' α)) = finsetBoxSum Finset.univ fun α => pt G (α ∈ s) (E α) := by
  have u : Unif fun ω α => E' α ω :=
    hE' ▸ unif_update hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → NameSampleSpace → ZMod (p ^ (j + 1))}, Unif (fun ω α => E α ω) →
      FlatOn Finset.univ fun α => pt G (α ∈ s) (E α) := fun hE =>
    flatOn_of_indep (indep_univ hE) fun α _ => pt_mem h hG ((unif_pi_iff.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).erase₂ (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).erase₂ (Finset.mem_univ a) (Finset.mem_univ b) hab, hE', Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (finsetBoxSum_congr₂ fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem finsetBoxSum_matrix {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → NameSampleSpace → ZMod (p ^ (j + 1))}
    (hE : Unif fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, dig p 0 (M a b) = 0) :
    finsetBoxSum Finset.univ (fun α => pt G (α ∈ s) (lin (M α) E)) = finsetBoxSum Finset.univ fun α => pt G (α ∈ s) (E α) := by
  refine (stab_induction s (fun M => Unif (fun ω α => lin (M α) E ω) ∧
    finsetBoxSum Finset.univ (fun α => pt G (α ∈ s) (lin (M α) E)) = finsetBoxSum Finset.univ fun α => pt G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, lin ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [lin, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : lin ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * lin (M a) E ω := by
      funext ω
      simp [lin, Finset.mul_sum, mul_assoc]
    have upd := lin_updateRow M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at upd
    refine ⟨?_, Eq.trans (finsetBoxSum_congr₂ fun α _ => ?_) e⟩
    · simpa only [← upd] using unif_update u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun upd α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, pt_unit h hG β ((unif_pi_iff.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := finsetBoxSum_shear h hG s u hab 1 (by simpa only [one_mul] using pt_le h hG (by tauto) _ _ (unif_two u hab))
      ((lin_updateRow M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [lin, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := finsetBoxSum_shear h hG s u hab p (pt_shift h hG (unif_two u hab))
      ((lin_updateRow M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [lin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem flatOn_pt (g : FinitaryGLZModPow p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    FlatOn s fun l => pt G (c l) (fE (fr g l)) :=
  flatOn_of_indep (Z := fun l => fE (fr g l)) (indep_fr g s) fun l _ => pt_mem h hG (unif_frameVector g l)

theorem zFr_fin (g : FinitaryGLZModPow p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    zFr G g s d = finsetBoxSum Finset.univ fun α : Fin d => pt G ((π α : ℕ) ∈ s) (fE (fr g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [zFr_eq, ← e]
  exact FlatOn.map _ (flatOn_pt h hG g _ _)

theorem zFr_congr {g g' : FinitaryGLZModPow p j} {s s' : Finset ℕ} {d : ℕ} {Bs : Submodule (ZMod p) (Vec p)}
    (ha : Adapted g s d Bs) (ha' : Adapted g' s' d Bs) : zFr G g' s' d = zFr G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := exists_matrix ha ha'
  have := finsetBoxSum_matrix h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (unif_fr g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [zFr_fin h hG g' s' π, zFr_fin h hG g s 1]
  refine (finsetBoxSum_congr₂ fun α _ => ?_).trans (this.trans (finsetBoxSum_congr₂ fun α _ => ?_))
  · simp only [pt, hπ, row, fE, form_sum, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end SubspacePoints
open SubspacePoints

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
  {Bs Bs' : Submodule (ZMod p) (Vec p)} {d : ℕ}
include h hG
theorem subspacePoint_eq_of_adapted {g : FinitaryGLZModPow p j} {s} (ha : Adapted g s d Bs) : zB G Bs d = zFr G g s d := by
  have ex : ∃ gs : FinitaryGLZModPow p j × Finset ℕ, Adapted gs.1 gs.2 d Bs := ⟨(g, s), ha⟩
  rw [zB, dite_eq_left ex]
  exact zFr_congr h hG ha ex.choose_spec

end AbcFoundations.JetTheory
