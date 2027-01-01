import Erdos1183.WorldSeal

/-! The local lemma may pick a different conditional sign law for
each past. Only the image of requested sites in its table is billed. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
variable {r s : Record} {q : Ray} {c : Cut} {z : P.Signs S i → Bool}
variable [Fintype α] {μ ν : Law α} {w : ℝ} {K : α → Law (P.Signs S i → Bool)}

def signFee (i : ℕ) : ℝ := 1/2^stretch i

theorem signFee_pos : 0 < signFee i := by unfold signFee; positivity

structure Draw (P : World) (S : Finset ℕ) (i : ℕ) (R : α → Record)
    (μ : Law α) (K : α → Law (P.Signs S i → Bool)) : Prop where
  rate : ∀ a, 0 < μ.mass a → Priced (K a) (fair _).law (signFee i)
  win : ∀ a, 0 < (μ.step K).mass a → ∀ q : Ray, q.i = i → q.Fits P S →
    q.Deficient P → (P.put S i R a).Seal P q

theorem obtain_draw (hi : P.B < i) (ht : border i ≤ P.top)
    (h : ∀ a, 0 < μ.mass a → (R a).Legal P S) :
    ∃ K, P.Draw S i R μ K := by
  have hh : ∀ a, ∃ π : Law (P.Signs S i → Bool), 0 < μ.mass a →
      (∀ z, 0 < π.mass z → P.protects S i ((R a).pre P i) z) ∧
      Priced π (fair _).law (signFee i) := by
    intro a
    by_cases ha : 0 < μ.mass a
    · obtain ⟨π,hπ⟩ := sign_draw ((h _ ha).pre hi) hi ht
      exact ⟨π,fun _ => hπ⟩
    exact ⟨(fair _).law,fun e => False.elim (ha e)⟩
  choose K hk using hh
  refine ⟨K,fun a ha => (hk a ha).2,?_⟩
  rintro ⟨a,z⟩ ha q rfl hq hd
  obtain ⟨h₁,h₂⟩ := step_support ha
  exact seal_sign ((hk a h₁).1 z h₂) hq hd

omit [Fintype α] in
theorem put_read {a a' : α} {z z' : P.Signs S i → Bool}
    (ha : P.peek S A B T (R a) = P.peek S A B T (R a'))
    (hz : ∀ v ∈ T.image (entry S (P.refined i)), z v = z' v)
    (hi : A ≤ i) :
    P.peek S A B T (P.put S i R (a,z)) = P.peek S A B T (P.put S i R (a',z')) := by
  refine Prod.ext (Record.view_iff.mpr ?_) ?_
  · intro x hx
    have he := Record.view_iff.mp (congrArg Prod.fst ha) x hx
    refine Prod.ext (Record.Same.base he) (Prod.ext (funext ?_) (Prod.ext
      (funext (Record.Same.cover he)) (funext fun t => funext (Record.Same.trial he t))))
    intro j
    change (P.addSign S i (R a) z).signBit j x = (P.addSign S i (R a') z').signBit j x
    by_cases hj : j = i
    · subst j
      rw [addSign_new,addSign_new,hz _ (mem_image_of_mem _ hx)]
    rw [addSign_old hj,addSign_old hj,Record.Same.sign he]
  simpa only [peek,put,addSign_before hi] using congrArg Prod.snd ha

theorem Draw.evolves (h : P.Draw S i R μ K) (hi : A ≤ i)
    (ha : P.Against S A B R μ ν w) :
    P.Against S A B (P.put S i R) (μ.step K) (ν.step (fun _ => (fair _).law))
      (w + signFee i) := by
  intro T ht f hf hn
  rw [cut_univ,E_step,E_step,add_mul,Real.exp_add,mul_comm (Real.exp (w*_)),mul_assoc]
  let g := fun a => (fair (P.Signs S i)).law.E (fun z => f (a,z))
  have hg : Sees (fun a => P.peek S A B T (R a)) g := by
    intro a b he
    exact E_congr _ fun z => hf _ _ (put_read he (fun _ _ => rfl) hi)
  have hu := ha T ht g hg (fun a => E_nn _ (fun z => hn (a,z)))
  rw [cut_univ] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
  rw [← E_mul]
  apply E_mono_support
  intro a ha
  let q := T.image (entry S (P.refined i))
  refine (h.rate a ha q _ (fun _ _ he => hf _ _ (put_read rfl he hi))
    (fun z => hn (a,z))).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) signFee_pos.le))
    (E_nn _ fun z => hn (a,z))

end World
end
end Erdos1183
