module

public import AbcConjecture.Foundations.JetTheory.Bands.Adjoin

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.BandSaturation
open HCone Hadamard Member

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
theorem isSum_carries {d : EDegen a b} {X Y Z : Member a} {X' Y' Z' : Member b} (h : IsSum X Y Z)
    (hX : d.Carries X X') (hY : d.Carries Y Y') (hZ : d.Carries Z Z') : IsSum X' Y' Z' := by
  have hc := (hX.compat hY h.1).1
  have hb := hX.sum hY h (isSum_box hc)
  exact ⟨hc, hZ.1.trans hb.1.symm, hZ.2.trans hb.2.symm⟩
theorem keeps_of_inner_eq_neg_norm_sq (d : EDegen a b) (X : Member a) (h : ip (d.fil (X.f 0)) (d.fil (X.h 0)) = -nrm (X.f 0) ^ 2) :
    d.Keeps X := by
  refine box_eq_zero_of_ip_le ?_ ?_
  · rw [EDegen.fil, EDegen.fil, degen_nrm, degen_nrm, (opp_nrm X.opp).1]
  · rw [h, EDegen.fil, degen_nrm]
end Images

inductive Task : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty Task := ⟨.adj 0⟩
theorem exists_seq_frequently_eq : ∃ τ : ℕ → Task, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat Task
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure CommutingMemberStage (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : Obj K (FinitaryGL p)
  G : ℕ → Member O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, Compat (G i) (G j)
section Snoc
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {G : ℕ → Member a} {n : ℕ} {W : Member a}
def snoc (G : ℕ → Member a) (n : ℕ) (W : Member a) (i : ℕ) : Member a := if i ≤ n then G i else W
theorem snoc_le {i : ℕ} (h : i ≤ n) : snoc G n W i = G i := ite_eq_left h
theorem snoc_last : snoc G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem snoc_compatible (h : ∀ i ≤ n, ∀ j ≤ n, Compat (G i) (G j)) (hW : ∀ i ≤ n, Compat (G i) W) (i j : ℕ) :
    Compat (snoc G n W i) (snoc G n W j) := by
  unfold snoc
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.compatible_self]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def Done {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} (G : ℕ → Member a) (n : ℕ) : Task → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsSum ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → IsUnstablePart (G i) (G (n + 1))
private theorem step_refl {n : ℕ} (S : CommutingMemberStage K p n) (W : Member S.O.a) (hW : ∀ i ≤ n, Compat (S.G i) W) (t : Task)
    (h : Done (snoc S.G n W) n t) :
    ∃ (T : CommutingMemberStage K p (n + 1)) (d : EDegen S.O.a T.O.a), (∀ i ≤ n, d.Carries (S.G i) (T.G i)) ∧ Done T.G n t :=
  ⟨⟨S.O, snoc S.G n W, fun i _ j _ => snoc_compatible S.compat hW i j⟩, (EquivariantHom.refl _).degen,
    fun i hi => by simp only [snoc_le hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem CommutingMemberStage.step {n : ℕ} (S : CommutingMemberStage K p n) (t : Task) :
    ∃ (T : CommutingMemberStage K p (n + 1)) (d : EDegen S.O.a T.O.a), (∀ i ≤ n, d.Carries (S.G i) (T.G i)) ∧ Done T.G n t := by
  have idle : ∀ i ≤ n, Compat (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := isSum_box ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, Compat (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [Member.one_smul] using (S.compat k hk l hl).smul c 1
      refine step_refl S _ (fun k hk => (hs.compat (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [snoc_le hi, snoc_le hj, snoc_last]
    · exact step_refl S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, car, hP, isP⟩ := adjoin S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → Member O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at car hP isP
      have hc : ∀ k ≤ n, ∀ l ≤ n, Compat (G k) (G l) := fun k hk l hl =>
        ((car ⟨k, hk⟩).compat (car ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', snoc G n P, fun k _ l _ => snoc_compatible hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [snoc_le hk]
        exact car ⟨k, hk⟩
      · change IsUnstablePart (snoc G n P i) (snoc G n P (n + 1))
        rwa [snoc_le h, snoc_last]
    · exact step_refl S _ idle _ fun hi => absurd hi h

end AbcFoundations.JetTheory.BandSaturation
