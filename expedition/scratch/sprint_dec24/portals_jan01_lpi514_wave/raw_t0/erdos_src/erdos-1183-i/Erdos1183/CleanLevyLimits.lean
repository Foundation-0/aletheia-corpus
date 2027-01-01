import Erdos1183.CleanPlot
import Erdos1183.CleanLevySlack
import Erdos1183.GrowthBook

/-!
Concrete finite cost bounds on all retained assignment slabs. The
same moment order and pruning fee work at every active prefix.
-/
namespace Erdos1183.Near.Schedule.Levy
open Finset Filter Erdos1183.Growth Erdos1183.Growth.Time
open scoped Classical
noncomputable section

variable {p : Phase} {S : Finset ℕ} {t l b H : ℕ}
  {α τ : Type*} {r : Round α τ (p.Alphabet S)}

structure Good (t : ℕ) : Prop where
  size : ∀ l ≤ group t, ∀ b ≤ slab t,
    (channels l).period ≤ 2^(2^t) ∧ 2^b+1+2^t+depth t ≤ moment t
  bound : ∀ n ≤ 2*t, charge t * (4*2^n) ≤ 1/2
  fees : Funding (moment t) (net t) (seed t + Round.Atlas.overhead t (moment t))
    (charge t/4) (prune t)

theorem good : ∀ᶠ t in atTop, Good t := by
  filter_upwards [sizes,small,present] with t hs hb hf
  exact ⟨hs,hb,hf⟩

theorem Good.tiny (h : Good t) : charge t ≤ 1/2 := by
  have he := h.bound 0 (Nat.zero_le _)
  rw [pow_zero] at he
  linarith only [he]

theorem Good.total (h : Good t) (v : Growth.Design.Kit H) (hb : p.book = v.book)
    (hr : p.Region S b) (hp : 0 < b) (hd : b ≤ slab t)
    (he : p.exacted t ≤ b) (hl : l ≤ group t) :
    (∑ _ : p.Alphabet S t l, prune t) ≤ charge t := by
  obtain ⟨hf,hs⟩ := h.size l hl b hd
  have hu := hr.alphabet he l
  have hw : p.book.D b ≤ 2^(2^b+1) := by rw [hb]; exact (v.place hp).2.le
  have hh := hu.trans (Nat.mul_le_mul hw hf)
  rw [← pow_add] at hh
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact le_trans (mul_le_mul_of_nonneg_right
    (show (Fintype.card (p.Alphabet S t l):ℝ) ≤ 2^(2^b+1+2^t) by exact_mod_cast hh)
    (Real.exp_pos _).le) (balance hs)

structure Applied (r : Round α τ (p.Alphabet S)) : Prop where
  short : r.start+r.count ≤ 2*r.start
  ready : ∀ t, r.start ≤ t → t < r.start+r.count → Good t
  cost : ∀ g, r.cost g = charge g.1
  fee : ∀ g k, r.fee g k = prune g.1

variable (a : Applied r)
include a

theorem Applied.light : Round.Atlas.light r := by
  intro g hg
  obtain ⟨hl,hu,_⟩ := mem_program.mp hg
  rw [a.cost]
  exact ((a.ready _ hl hu).bound _ (a.short.trans (Nat.mul_le_mul_left _ hl))).trans
    (by norm_num)

theorem Applied.limits (v : Growth.Design.Kit H) (hb : p.book = v.book)
    (hr : p.Region S b) (hp : 0 < b) (hd : b ≤ slab r.start)
    (he : ∀ t, r.start ≤ t → t < r.start+r.count → p.exacted t ≤ b)
    (hf : r.fit) : r.limits := by
  intro g hg
  obtain ⟨hl,hu,hs⟩ := mem_program.mp hg
  have h := a.ready _ hl hu
  simp only [a.cost,a.fee]
  refine ⟨Real.exp_pos _,h.tiny,?_,(h.total v hb hr hp (hd.trans (slab_mono hl))
    (he _ hl hu) hs).trans h.tiny⟩
  intro j
  exact (mul_le_mul_of_nonneg_left (hf j).scale.length_hi (Real.exp_pos _).le).trans
    (h.bound _ ((hf j).reaches.le.trans (a.short.trans (Nat.mul_le_mul_left _ hl))))

end
end Erdos1183.Near.Schedule.Levy
