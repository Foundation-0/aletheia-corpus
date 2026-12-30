module

public import AbcConjecture.Foundations.Places.Degree

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

def mg (m : ℕ) : ℝ := m * Real.log (2 * m)
def matrixDenom {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def matrixNumer {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((matrixDenom t : ℚ) * t k i).num
def NormLe {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def Mesh {L : Type} [RkLat L] (y : Fil L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def qq (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace Arith
variable (A : Arith)
def col (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.bar ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.bar ℓ (y.step a ⊓ z.step (c - a)))).toReal
def bAt (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.bSub (A.bar ℓ S) n.pt.1
def tauTwAt (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.tauAt ℓ t S - A.bAt ℓ S n + A.bAt ℓ (ker t S) n + A.bAt ℓ (img t S) n
structure Twist (A : Arith) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  vol : ∀ ℓ, (A.pl ℓ).vol (n ℓ) = 0
def gainAt (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z))
def gain (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.gainAt ℓ u y z
structure IntegerNodeData (A : Arith) (k : ℕ) extends HarderNarasimhan.Data A.M k where
  gz : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = intCastMatrix₂ ℚ (gz v)
  one : ∀ v, (gz v).det = 1
  fin : ∀ v, A.Fin' (z v)
  H : ℕ
  bound : ∀ v, supNorm (gz v) ≤ H
variable {A}
def IntegerNodeData.u {k} (E : IntegerNodeData A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.gz v 0 0 * p.1 + E.gz v 0 1 * p.2
def IntegerNodeData.IsRed {k} (E : IntegerNodeData A k) (P : Nat.Primes) (E' : HarderNarasimhan.Data (A.res P).M k) : Prop :=
  (∀ v, E'.g v = intCastMatrix₂ _ (E.gz v)) ∧ (∀ v, E'.z v = A.reduceFiltration P (E.z v)) ∧ E'.R = E.R
def Twist.triv (A : Arith) : Twist A := ⟨∅, fun ℓ => (A.pl ℓ).nu 0, fun ℓ => ((A.pl ℓ).nu_ray_laws 0 0).2.1⟩
end Arith

namespace Degree
open Arith
variable {A : Arith} (d : Degree A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def vol (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (ker t S) - d.deg (Arith.img t S) + A.tau t S
def ratVolume (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.vol S (matrixNumer t) - FiniteLengthSystem.lg (M := A.M) (S.map t) * Real.log (matrixDenom t)
def bFin (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.ratVolume (S₀ ⊓ S.comap t) t
def _root_.AbcFoundations.Arith.towerSub (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  HarderNarasimhan.directSumSub fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.AbcFoundations.towerRow (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def bInf (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.bFin (towerSub z R) (towerRow x R) (y.step i) -
    FiniteLengthSystem.lg (y.step i) * (z.mean * Real.log |(x : ℝ)|))
def degTw (ν : Twist A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.bAt ℓ S (ν.n ℓ)
def Dnu (ν : Twist A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def colInf (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.col ℓ y z

variable (C : ℝ)

def PartyHeightBound : Prop := ∀ (x : LeveledPartitionParty Name) δ θ (h : 0 < δ) (a : ℝ≥0), x.Plus →
  A.Fin' (((A.F x).round δ θ h).clip a) ∧ d.D (((A.F x).round δ θ h).clip a) ≤ C * (nrm (A.F x) + δ)

def BoxLaw : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.Fin' y → A.Fin' z → Mesh y δ R → Mesh z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.colInf y z

def TwistGainLaw : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset Name) (g : GG Name) (ν : Twist A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ stab (fine (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) Chain.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.Fin' y → HarderNarasimhan.IsIntegerLabel y R → -d.Dnu ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * nrm y.ctr + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def FiberHeightLaw : Prop := ∀ {k} (E : IntegerNodeData A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.Off (qq p) →
  d.D (E.fib (qq p)) ≤ ∑ v, d.D (E.z v) + E.RR ^ 2 * ht p + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR)

def _root_.AbcFoundations.twistedFiberError (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def TwistedFiberLaw : Prop :=
  ∀ {k} (E : IntegerNodeData A k) (R : ℕ) (p : ℤ × ℤ) (ν : Twist A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.Off (qq p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * nrm (E.fib (qq p)).ctr ^ 2 - ∑ v, d.Dnu ν (E.z v) - twistedFiberError C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.gain (E.u v p) (E.fib (qq p)) (E.z v) - d.Dnu ν (E.fib (qq p))) ∧
    (∀ v, A.gain (E.u v p) (E.fib (qq p)) (E.z v) ≤
      ht p * nrm (E.z v).ctr * nrm (E.fib (qq p)).ctr + twistedFiberError C k R E.H) ∧
    ∀ v₀, E.gz v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * nrm (E.fib (qq p)).ctr ^ 2 - ∑ v, d.Dnu ν (E.z v) - twistedFiberError C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.gain (E.u v p) (E.fib (qq p)) (E.z v) +
        d.bInf (E.fib (qq p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.Dnu ν (E.fib (qq p))

def GoodReductionLaw : Prop := ∀ {k} (E : IntegerNodeData A k), ∃ exc : Nat.Primes → ℝ, (∀ P, 0 ≤ exc P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, exc P * Real.log P ≤
    2 * E.RR * (∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR))) ∧
  ∀ P (E' : HarderNarasimhan.Data (A.res P).M k), E.IsRed P E' →
    (∀ (p : ℚ × ℚ) (p' : Kbar P × Kbar P), p ≠ 0 → p' ≠ 0 →
      nrm ((E'.h (A.res P).mass).fib p') ^ 2 = nrm ((E.h A.mass).fib p) ^ 2 + 2 * exc P) ∧
    ∀ p : ℤ × ℤ, E'.Off (p.1, p.2) →
      dist (A.reduceFiltration P (E.fib (qq p))) (E'.fib (p.1, p.2)) ^ 2 ≤ 4 * E.RR * exc P

def nodeBound {k} (E : IntegerNodeData A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.RR + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.RR + 1) ^ 2 * (Real.log (2 * E.H * (E.RR + 1)) + ht p))

def NodeLaw : Prop := ∀ {k} (E : IntegerNodeData A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.Fin' ((E.h A.mass).fib (qq p)) ∧ d.D ((E.h A.mass).fib (qq p)) ≤ d.nodeBound C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeBound C E p) ∧
    ∀ P (E' : HarderNarasimhan.Data (A.res P).M k), E.IsRed P E' →
      dist (A.reduceFiltration P ((E.h A.mass).fib (qq p))) ((E'.h (A.res P).mass).fib (p.1, p.2)) ^ 2 ≤ 4 * E.RR * err P

def ContactLaw : Prop := ∀ {k} (E : IntegerNodeData A k), E.Off (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.Off (u, 1) → A.Fin' z' → HarderNarasimhan.IsIntegerLabel z' R' →
    padicValInt ℓ u * ((E.h A.mass).conInt 1 z' R' - z'.mean * ∑ v, (E.z v).mean) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.fib (u, 1)) ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z'))

def AbcPointLaw : Prop :=
  ∀ (a b c : ℕ) (E : HarderNarasimhan.Data A.M 4) (R₀ R₁ : ℕ) (ν : Twist A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.Fin' (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.Dnu ν (E.z 3) + A.gain a (E.z 3) (E.z 0) + A.gain b (E.z 3) (E.z 1) + A.gain c (E.z 3) (E.z 2) +
        d.bInf (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * nrm (E.z 3).ctr * nrm (E.fib (1, -1)).ctr + 9 * R₁ ^ 2 * Real.log c +
        (d.Dnu ν (E.z 0) + d.Dnu ν (E.z 1) + d.Dnu ν (E.z 2)) - d.Dnu ν (E.fib (1, -1)) +
        C * E.RR ^ 3 * Real.log (2 * E.RR)

structure HeightLaws : Prop where
  nonneg : 0 ≤ C
  partitionHeightBound : d.PartyHeightBound C
  box : d.BoxLaw C
  twistGain : d.TwistGainLaw C
  fiberHeight : d.FiberHeightLaw C
  twistedFiber : d.TwistedFiberLaw C
  goodReduction : d.GoodReductionLaw C
  node : d.NodeLaw C
  contact : d.ContactLaw C
  abcPoint : d.AbcPointLaw C

def _root_.AbcFoundations.Arith.IsNarrowFiltrationSeq (A : Arith) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.Fin' (y J) ∧ HarderNarasimhan.IsIntegerLabel (y J) (c * lam J)

structure RealPlace (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : RkLat 𝔏]
  v : Place 𝔏
  cls : (ℕ → A.M.F) → Fil 𝔏
  mv : (ℕ → GG Name) →* (v.T.toNormSys.X ≃ᵢ v.T.toNormSys.X)
  mv_mem : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  vol_mv : ∀ g n, v.vol (mv g n) = v.vol n
  mv_o : ∀ g, mv g Chain.o = Chain.o
  innerClass : ∀ c y z, A.IsNarrowFiltrationSeq lam c y → A.IsNarrowFiltrationSeq lam c z →
    Tendsto (fun J => ip (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (ip (cls y) (cls z)))
  mean_cls : ∀ c y, A.IsNarrowFiltrationSeq lam c y → Tendsto (fun J => (y J).mean / lam J) 𝒰 (𝓝 (cls y).mean)
  cls_box : ∀ c y z, A.IsNarrowFiltrationSeq lam c y → A.IsNarrowFiltrationSeq lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  dist_smul_cls : ∀ c y z (ξ : ℝ≥0), A.IsNarrowFiltrationSeq lam c y → A.IsNarrowFiltrationSeq lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  nu_mv : ∀ c y (g : ℕ → GG Name), A.IsNarrowFiltrationSeq lam c y →
    v.nu (cls fun J => A.toLeveledPartitionPartyModel.mv (g J) (y J)) = mv g (v.nu (cls y))
  b_mv : ∀ c y (g : ℕ → GG Name) n, A.IsNarrowFiltrationSeq lam c y →
    v.b (cls fun J => A.toLeveledPartitionPartyModel.mv (g J) (y J)) (mv g n) = v.b (cls y) n
  bInf_lim : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.Fin' (y J) ∧ A.Fin' (z J) ∧ HarderNarasimhan.IsIntegerLabel (y J) (R' J) ∧ HarderNarasimhan.IsIntegerLabel (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.bInf (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.nu (ξ • cls z))))
  col_lim : ∀ c y z (κ : ℝ), A.IsNarrowFiltrationSeq lam c y → A.IsNarrowFiltrationSeq lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.colInf (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.vol n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] RealPlace.rk

end Degree
end AbcFoundations
