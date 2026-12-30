module

public import AbcConjecture.Foundations.Tiling.PencilLaws.StageLaws

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TilePencil

variable {P : Type} [Fintype P]

def Basis (a : WeightedPlacedTensor) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, chi (x = n p) * c p

theorem Basis.img {a b : WeightedPlacedTensor} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : Basis a n c)
    (hb : Basis b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.tot (n p) ≤ b.tot (n' p)) : a.Img b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (WeightedPlacedTensor.step_of_ker (indicator_mem_localKernelSubmonoid a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).img
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (chi (∀ v, R v x _)), sum_chi_mul, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := chi_ne_zero.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (chi_ne_zero.1 hK)
    exact hw p

theorem Basis.basis_addLabelLegs {a : WeightedPlacedTensor} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : Basis a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → E2) :
    Basis (a.addLabelLegs v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (ite_eq_chi_mul _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((chi_and _ _).symm.trans (congrArg chi (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem blk_T_det {a : ι → End A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = chi (x = ψ i ω))
    (α : ι × A) (z) : (End.blk a).T α z = chi (z = End.emb a α.1 (ψ α.1 α.2)) := by
  simp only [End.blk_T, h, mul_comm (chi (z = _)), sum_chi_mul]

theorem basis_pencil (s : ℝ) {b : κ → End A} {a : ι → End A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = chi (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = chi (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    Basis (pencil s b a m)
      (fun p : κ × ι × A => Sum.rec (End.emb b p.1 (φ p.1 p.2.2)) (End.emb a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : chi (z = Sum.rec (End.emb b k (φ k ω)) (End.emb a i (ψ i ω))) =
      (End.blk b).T (k, ω) (fun l => z (.inl l)) * (End.blk a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((chi_and _ _).trans (congrArg₂ (· * ·) (blk_T_det hb _ _) (blk_T_det ha _ _)).symm)
    refine congrArg chi (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [pencil, WeightedPlacedTensor.up, link, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end AbcFoundations.Tiling.TilePencil
