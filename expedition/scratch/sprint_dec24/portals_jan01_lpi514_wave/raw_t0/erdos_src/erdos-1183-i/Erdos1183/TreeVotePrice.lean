import Erdos1183.TreeVotes

/-! Terminal votes pay only for the history. Each full sparse
vote is covered by the residual exponential reserve. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} {B H L N C i j m n τ : ℕ} {r u : Address} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {v : Kit H} {x : Test} {t : Name}

def rate (F : Profile B) := 4*F.c+20

def price (F : Profile B) : Name → ℝ
  | .inl (r,_) => 1/(2:ℝ)^(2*arity F r.n)
  | .inr (d,_) => 1/(d.n:ℝ)^(rate F)

theorem price_nn (F : Profile B) (y : Name) : 0 ≤ price F y := by
  rcases y with ⟨_,_⟩ | ⟨_,_⟩ <;> simp only [price] <;> positivity

def cheap (F : Profile B) (L : ℕ) (r : Address) : Finset Name :=
  if L ≤ r.n then
    (range r.n ×ˢ sizes F r ×ˢ types r.n).image fun x =>
      Sum.inr (History.mk (r.x+x.1) x.2.1 r.shifts,x.2.2)
  else ∅

def sparse (r : Address) : Finset Name :=
  univ.image fun b => Sum.inl (r,b)

def fast (r : Address) : Finset Name :=
  (types r.n).image fun t => Sum.inr (r.history,t)

theorem listed (h : x ∈ tests F P C N L u) :
    name x ∈ sparse u ∪ fast u := by
  obtain ⟨rfl,ht,_⟩ := mem_tests.mp h
  unfold name
  split
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  exact mem_union_right _ (mem_image_of_mem _ ht)

theorem available (hn : L ≤ u.n) (hu : u ∈ children F r) : fast u ⊆ cheap F L r := by
  have h₀ := smaller hu
  rw [cheap,ite_eq_left (hn.trans h₀.le)]
  obtain ⟨_,m,hm,hm'⟩ := mem_children.mp hu
  obtain ⟨⟨x,T⟩,hx,rfl⟩ := mem_image.mp hm'
  intro y hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨(x,m,t),mem_product.mpr ⟨(mem_product.mp hx).1,
    mem_product.mpr ⟨hm,types_mono h₀.le ht⟩⟩,rfl⟩

theorem Scale.eight (h : Scale v τ F.R n) : 8 ≤ n := by
  have hh := h.large
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < lg n) (Nat.log_le_self 2 _)
  exact (show 8 ≤ 2^lg n from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh).trans (lg_lo hn)

theorem quick_card (h : Scale v τ F.R r.n) : (cheap F L r).card ≤ r.n^3 := by
  unfold cheap
  split
  · refine card_image_le.trans ?_
    rw [card_product,card_range,card_product]
    have hh : (sizes F r).card ≤ r.n := (card_filter_le ..).trans (card_range _).le
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hh h.types_le)).trans_eq (by ring)
  simp

theorem quick_one (h : t ∈ cheap F L r) (he : 0 < r.n) :
    price F t ≤ 1/(r.n:ℝ)^4 := by
  unfold cheap at h
  split at h
  · obtain ⟨⟨x,m,z⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨_,hm,hu⟩ := mem_sizes.mp (mem_product.mp (mem_product.mp hh).2).1
    have hp : r.n^4 ≤ m^rate F := by
      refine (Nat.pow_le_pow_left hu 4).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hm (by unfold rate;omega)
    exact one_div_le_one_div_of_le (by positivity) (by
      change (r.n:ℝ)^4 ≤ (m:ℝ)^(rate F)
      exact_mod_cast hp)
  contradiction


theorem short_bill (h : ∀ n ≥ L, Scale v τ F.R n) (r : Address) :
    ∑ t ∈ cheap F L r, price F t ≤ 1/8 := by
  by_cases hh : L ≤ r.n
  · have hd := h _ hh
    have hn := hd.eight
    have hz : 0 < r.n := by omega
    have hu : 8 ≤ (r.n:ℝ) := by exact_mod_cast hn
    have hc : ((cheap F L r).card:ℝ) ≤ (r.n:ℝ)^3 := by exact_mod_cast quick_card (L := L) hd
    have hh := sum_le_sum (s := cheap F L r) (f := price F)
      (g := fun _ => 1/(r.n:ℝ)^4) (fun _ h => quick_one h hz)
    rw [sum_const,nsmul_eq_mul] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,pow_succ]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  simp [cheap,hh]

theorem full (h : F.Large r.n) :
    ∑ t ∈ sparse r, price F t ≤ reserve F r/2 := by
  have hb : 2 ≤ arity F r.n := by
    have hh : 2 ≤ F.c := by have := F.chain;omega
    exact (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans (root_price h hh)
  have hc : ∀ t ∈ sparse r, price F t = 1/(2:ℝ)^(2*arity F r.n) := by
    intro t ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp ht
    rfl
  have ht : (sparse r).card ≤ 2 := card_image_le.trans (by simp)
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,Address.reserve,ite_eq_left h,
    ← mul_div_assoc,mul_one,← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (2:ℝ)^(arity F r.n+2) ≤ 2^(2*arity F r.n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at he
  have hf : ((sparse r).card:ℝ) ≤ 2 := by exact_mod_cast ht
  linarith only [he,mul_le_mul_of_nonneg_right hf (pow_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (arity F r.n))]


end
end Erdos1183.Tree.Compare.Clock.Labels


