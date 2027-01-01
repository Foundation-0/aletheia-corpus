import Erdos1183.Chart

/-! Carries on a progression with arbitrary signed times. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι : Type*} {M : ℕ}

variable {t : ι → ℤ} {D : ℤ} {X Y : α → ℤ}


def carryArg (D : ℤ) (t : ι → ℤ) (X Y : α → ℤ) (x : α) (i : ι) :=
  (X x % D)+t i*(Y x % D)

def carry (D : ℤ) (t : ι → ℤ) (X Y : α → ℤ) (x : α) (i : ι) :=
  carryArg D t X Y x i / D

theorem floor_split (hD : 0 < D) (t : ι → ℤ) (X Y : α → ℤ) (x : α) (i : ι) :
    (X x + t i * Y x)/D = X x/D + t i * (Y x/D) + carry D t X Y x i := by
  have he : X x + t i * Y x = carryArg D t X Y x i + D*(X x/D + t i*(Y x/D)) := by
    unfold carryArg
    linarith only [Int.emod_add_mul_ediv (X x) D,
      congrArg (fun v => t i*v) (Int.emod_add_mul_ediv (Y x) D)]
  rw [he,Int.add_mul_ediv_left _ _ hD.ne',add_comm]
  rfl

theorem carry_le (hD : 0 < D) (ht : ∀ i, |t i| ≤ M) (X Y : α → ℤ) (x : α) (i : ι) :
    |carry D t X Y x i| ≤ (M:ℤ) := by
  have hx := Int.emod_nonneg (X x) hD.ne'
  have hx' := Int.emod_lt_of_pos (X x) hD
  have hy := Int.emod_nonneg (Y x) hD.ne'
  have hy' := Int.emod_lt_of_pos (Y x) hD
  have hh : |t i * (Y x % D)| ≤ (M:ℤ)*D := by
    rw [abs_mul,abs_of_nonneg hy]
    exact mul_le_mul (ht i) hy'.le hy (by positivity)
  have hh' := abs_le.mp hh
  have h := Int.emod_add_mul_ediv (carryArg D t X Y x i) D
  have hz := Int.emod_nonneg (carryArg D t X Y x i) hD.ne'
  have hz' := Int.emod_lt_of_pos (carryArg D t X Y x i) hD
  unfold carry carryArg at *
  rw [abs_le]
  constructor
  · by_contra! he
    have he' := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt he) hD.le
    linarith only [he',hh'.1,hx,h,hz']
  · by_contra! he
    have he' := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt he) hD.le
    linarith only [he',hh'.2,hx',h,hz]

def carryCost (n M : ℕ) := momentCost n M (2*M) 2

theorem few_carry [Fintype ι] (hD : 0 < D) (hm : 0 < M) (ht : ∀ i, |t i| ≤ M)
    (X Y : α → ℤ) : Few s (carry D t X Y) (carryCost (Fintype.card ι) M) := by
  let r : Chart ι M := ⟨t,fun _ => 0,ht,fun _ => by simp,hm⟩
  have hv : Varies s r.matrixLin (carryArg D t X Y) := by
    intro x _ y _
    refine ⟨![(X x%D)-(X y%D),(Y x%D)-(Y y%D)],fun i => ?_⟩
    simp [Fin.sum_univ_two,Chart.matrixLin,r,carryArg]
    ring
  have hf : ∀ x ∈ s, ∀ y ∈ s, ∀ i, carry D t X Y x i-carry D t X Y y i ≤ (↑(2*M:ℕ):ℤ) := by
    intro x _ y _ i
    have h1 := (abs_le.mp (carry_le hD ht X Y x i)).2
    have h2 := (abs_le.mp (carry_le hD ht X Y y i)).1
    omega
  unfold carryCost carry
  simpa only [Fintype.card_fin] using hv.rounded (χ := fun _ z => z/D)
    (fun _ _ _ h => Int.ediv_le_ediv hD h) r.matrixLin_le (d := 2*M) hf

def observed (F : ℤ → β) (D : ℤ) (t : ι → ℤ) (X Y : α → ℤ) (x : α) (i : ι) :=
  F ((X x + t i * Y x)/D)

theorem few_by_chart [Fintype ι] (hD : 0 < D) (hm : 0 < M) (ht : ∀ i, |t i| ≤ M)
    (F : ℤ → β)
    (h : ∀ z ⊆ s, ∀ r : Chart ι M, r.t = t →
      (∀ x ∈ z, ∀ i, (X x+t i*Y x)/D = r.atSite (fun y => X y/D) (fun y => Y y/D) x i) →
      Few z (fun x i => F (r.atSite (fun y => X y/D) (fun y => Y y/D) x i)) k) :
    Few s (observed F D t X Y) (carryCost (Fintype.card ι) M*k) := by
  refine (few_carry hD hm ht X Y).after ?_
  intro z hz hfix
  rcases z.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · exact ⟨∅,by simp,by simp [e]⟩
  let r : Chart ι M := ⟨t,carry D t X Y x,ht,carry_le hD ht X Y x,hm⟩
  have hr : ∀ y ∈ z, ∀ i, (X y + t i*Y y)/D =
      r.atSite (fun a => X a/D) (fun a => Y a/D) y i := by
    intro y hy i
    rw [floor_split hD t X Y y i,hfix y hy x hx]
    rfl
  refine (h z hz r rfl hr).of_fibers ?_
  intro y hy w hw he
  funext i
  unfold observed
  rw [hr y hy,hr w hw]
  exact congrFun he i

end
end Erdos1183.Row
