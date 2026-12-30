import PCurvature.Frobenius.FramedSystems
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.NumberField.Basic

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial Matrix Filter
open scoped PowerSeries LaurentSeries
variable {F O k ι κ Γ : Type} [Field F] [NumberField F] [CommRing O] [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b : ℕ} (p : ℕ)

variable (O) in
structure Adic : Prop where
  prime : p.Prime
  [domain : IsDomain O]
  [dvr : IsDiscreteValuationRing O]
  [charZero : CharZero O]
  irreducible : Irreducible (p : O)

structure Matched (T T' : Framed O ι κ m b) : Prop where
  q : (p : O[X]) ∣ expand O p T'.q - T.q ^ p
  pt (a) : (p : O) ∣ T'.pt a - T.pt a ^ p

def Degree (q : O[X]) (j d : ℕ) (f : O⟦X⟧) : Prop :=
  ∃ (n : ℕ) (G : O[X]), n ≤ d ∧ G.natDegree ≤ d ∧ (p : O⟦X⟧) ^ j ∣ (q : O⟦X⟧) ^ n * f - G

def defect (T T' : Sys O ι) (g : Matrix ι ι O⟦X⟧) : Matrix ι ι O⟦X⟧ :=
  ((expand O p T'.q : O[X]) : O⟦X⟧) • ((T.q : O⟦X⟧) • g.map (PowerSeries.derivative (R := O)) - T.A.map (fun a : O[X] => (a : O⟦X⟧)) * g) +
    ((p : O⟦X⟧) * .X ^ (p - 1) * T.q) • (g * T'.A.map fun a => ((expand O p a : O[X]) : O⟦X⟧))

def Wide (T : Sys O ι) (E : ℕ) : Prop :=
  ∃ c, ∀ n i j, (n.factorial : O[X]) ∣ p ^ (c + n / (E * p)) * higher T.q (-T.Aᵀ) n i j

def Rough (T T' : Sys O ι) (D : ℕ) : Prop :=
  ∃ᶠ l in atTop, ∃ (P : O[X]) (G : Matrix ι ι O[X]), ¬(p : O[X]) ∣ P ∧ (∃ i j, ¬(p : O[X]) ∣ G i j) ∧
    P.natDegree ≤ D * p * l ∧ (∀ i j, (G i j).natDegree ≤ D * p * l) ∧
    ∀ i j, (p : O⟦X⟧) ^ l ∣ P * defect p T T' (G.map fun a : O[X] => (a : O⟦X⟧)) i j - (derivative P * T.q * expand O p T'.q * G i j : O[X])

def Approx (T T' : Sys O ι) (D : ℕ) : Prop :=
  ∃ᶠ l in atTop, ∃ g : Matrix ι ι O⟦X⟧, (∃ i j, ¬(p : O⟦X⟧) ∣ g i j) ∧
    ∀ i j, Degree p T.q l (D * p * l) (g i j) ∧ (p : O⟦X⟧) ^ l ∣ defect p T T' g i j

structure Cartier (T T' : Framed k ι κ m b) (G : Matrix ι ι k[X]) : Prop where
  pt (a) : T'.pt a = T.pt a ^ p
  ne_zero : G ≠ 0
  degree (i j) : (G i j).natDegree ≤ (b + 1) * (2 * b + 1) * p
  horizontal : T.q • G.map derivative = T.A * G
  ord (a i j) : Ord (-b - p * T'.e a j / m)
    ((loc (a.map T.pt) T.q)⁻¹ ^ ((2 * b + 1) * p) * (G.map (loc (a.map T.pt)) * (T'.H a).map (stretch p)) i j)

def Reduces (π : O →+* k) (T : Framed O ι κ m b) (g : Matrix ι ι O⟦X⟧) (G : Matrix ι ι k[X]) : Prop :=
  ∀ i j, ((T.q.map π : k[X]) : k⟦X⟧) ^ ((2 * b + 1) * p) * (g i j).map π = G i j

def Tower (π : O →+* k) (T T' : Framed O ι κ m b) : Prop :=
  ∃ C, ∀ l, ∃ g G, Cartier p (T.map π) (T'.map π) G ∧ Reduces p π T g G ∧
    ∀ i j, (p : O⟦X⟧) ^ l ∣ defect p T.toSys T'.toSys g i j ∧ ∀ l' ≤ l, Degree p T.q l' (C * l') (g i j)

def IrredBelow (T : Sys k ι) (D W : ℕ) : Prop :=
  ∀ (h : Matrix ι ι k[X]) (Y : Matrix ι ι k⟦X⟧), (∀ i j, (h i j).natDegree ≤ D) →
    (∀ i j, .X ^ W ∣ ((T.q : k⟦X⟧) • Y.map (PowerSeries.derivative (R := k)) - T.A.map (fun a : k[X] => (a : k⟦X⟧)) * Y) i j) →
    .X ^ W ∣ (h.map (fun a : k[X] => (a : k⟦X⟧)) * Y).trace → Y.map (fun y => C y.constantCoeff) * h = 0

variable (F) in
def away (M : ℕ) : Subring F where
  carrier := {x | ∃ n : ℕ, IsIntegral ℤ ((M : F) ^ n * x)}
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  mul_mem' := fun ⟨i, h⟩ ⟨j, k⟩ => ⟨i + j, by convert h.mul k using 1; ring⟩
  add_mem' := fun ⟨i, h⟩ ⟨j, k⟩ => ⟨i + j, by
    have c : IsIntegral ℤ (M : F) := by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := M)
    convert ((c.pow j).mul h).add ((c.pow i).mul k) using 1; ring⟩
  neg_mem' := fun ⟨i, h⟩ => ⟨i, by simpa using h.neg⟩

def conj {M : ℕ} (φ : F ≃ₐ[ℚ] F) : away F M →+* away F M :=
  (φ : F →+* F).restrict _ _ fun _ ⟨i, h⟩ => ⟨i, by simpa using h.map (φ : F →+* F).toIntAlgHom⟩

def IsFrob {M : ℕ} (f : away F M →+* O) (φ : F ≃ₐ[ℚ] F) : Prop := ∀ x, (p : O) ∣ f (conj φ x) - f x ^ p

structure Model (V : Γ → Sys F ι) where
  (M n m b : ℕ)
  M_pos : 0 < M
  T : Γ → Framed (away F M) ι (Fin n) m b
  map_T (σ) : (T σ).toSys.map (away F M).subtype = V σ
  pt_eq (σ τ) : (T σ).pt = (T τ).pt
  q_eq (σ τ) : (T σ).q = (T τ).q

end PCurvatureTheory.Frob
