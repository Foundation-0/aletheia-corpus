module
public import AbcConjecture.NumberFields.Vojta.Effective.Assembly
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Lang
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module

def LangWith (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : Charts.Cover P m 0 f),
    PairBounded g P T → CoverBounded g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.truncCount y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def LangSharpWith (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : Charts.Cover P m 0 f),
    PairBounded g P T → CoverBounded g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      Specialises P.x y → Exceptional (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.truncCount y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def RootHeight : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), BoundedPoly g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def HeightOfSections : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  PairBounded g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, QuotOfSize g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, Bounded (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def RootHeightOf : Prop := ∀ G G', Lift G G' → QuotHeight G → RootHeight G'
def HeightOfSectionsOf : Prop := ∀ G G', Lift G G' → Size.Laws G → Field.PointWith G → RootHeight G →
  HeightOfSections G'
def LangWithOf : Prop := ∀ G G', Lift G G' → HeightOfSections G → VojtaWith G (atSum G) → LangWith G' (atSum G')
def LangSharpWithOf : Prop := ∀ G G', Lift G G' → HeightOfSections G → EffSharp.VojtaSharpWith G G → LangSharpWith G' G'
def LangVojtaOfWith : Prop := ∀ e C, LangWith e C → LangVojta

theorem heightOfSections_of (size : SizePart) (height : QuotHeightOf) (point : Field.PointWithOf) (root : RootHeightOf)
    (sections : HeightOfSectionsOf) {G : ℕ → ℕ} (h : Good G) : From (jump (jump^[3] G)) HeightOfSections := by
  have la : From (jump^[3] G) Size.Laws := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.jumps 3
  generalize jump^[3] G = H at la h₃
  replace la : From H^[99 ^ 0] Size.Laws := la
  have he := h₃.from_lift 0 fun _ h' => height _ _ h'
  have po := h₃.from_lift 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have ro := h₃.from_lift 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.from_lift 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (po.at h₃ 2) (ro.at h₃ 2)).next h₃

end AbcNumberFields.V.EffectiveHeightInequalities.Lang
