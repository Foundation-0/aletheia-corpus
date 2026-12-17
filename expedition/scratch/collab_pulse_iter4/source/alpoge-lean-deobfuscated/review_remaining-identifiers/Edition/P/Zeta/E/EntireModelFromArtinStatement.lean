/- Reading edition
P.M20033 · How does artinMeromorphyStatement supply an entire Artin model for a representation?

In namespace ZetaTheory.ArtinHolomorphy3 (w920300.w842245, project-zeros),
exists_entireModel_of_statement (w512227, source lines 16–22) takes the global proposition
h : artinMeromorphyStatement (w165825, from P.M58662), number fields K, L : Type with
[Algebra K L] and [IsGalois K L] (lines 14, 16), a finite-dimensional complex space V : Type, and
ρ : Representation ℂ (L ≃ₐ[K] L) V. It produces an existential witness f : ℂ → ℂ satisfying
isEntireArtinModel (representationTrace ρ) (Module.finrank ℂ ρ.invariants) f (w064071, w682963).

1. Instantiate the statement (source line 19). Unpack h K L V ρ (which is hasEntireArtinNumerator ρ)
   into hex, asserting existence of an IsEulerFactor2 polynomial at each finite place v of K, and
   hPart (w264725), asserting that every valid family of local factors admits an entire f whose
   quotient by (s - 1) ^ Module.finrank ℂ ρ.invariants matches the inverse Euler product for
   1 < s.re.
2. Choose local factors (source line 20). Apply classical choice (choose P hP using hex) to form
   a single family P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ with ∀ v, IsEulerFactor2 ρ v (P v).
3. Convert to an entire model (source lines 21–22). Apply hPart P hP to obtain f,
   hfd : Differentiable ℂ f, and hfSpec (w728137), then conclude via
   entireModel_of_euler_product (w998290, from P.M53651).

Although the full artinMeromorphyStatement is passed in, the proof evaluates h only at the given
K, L, V, and ρ. The conclusion is a Prop existential; P.M94670 extracts a function via
Classical.choose and shows independence of the choice using entireModel_unique (P.M59052).

Small cases. For V = 0, finrank ρ.invariants = 0 and the model is f = 1. For K = L = ℚ and the
trivial 1-dimensional representation on ℂ, finrank ρ.invariants = 1 and the model extends
(s - 1) * ζ(s) from Re s > 1.

Imported directly only by P.M94670 (outside all 56 entry trees).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.E.EntireModelFromEulerProduct

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_entireModel_of_statement (h : artinMeromorphyStatement) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, isEntireArtinModel (representationTrace ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, hPart⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, hfSpec⟩ := hPart P hP
  exact ⟨f, entireModel_of_euler_product ρ P hP f hfd hfSpec⟩

end

end ZetaTheory.ArtinHolomorphy3
