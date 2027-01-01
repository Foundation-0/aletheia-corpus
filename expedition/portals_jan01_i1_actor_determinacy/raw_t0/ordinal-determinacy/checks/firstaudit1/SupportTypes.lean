import SupportBase.Comparison

open ZFSet UniversalDet Search.Code Search.Code.Small TA Boundary Integration
open VerificationMaster.Support UniversalDet.Foundations.Construct
variable {D W K I J U V X A : Z}

example (d : ModelsZF D) (dw : D ⊆ W) (o : ∀ a ∈ W, a.IsOrdinal → a ∈ D)
    (r : powers W omegaZ ⊆ D) (least : ∀ M, ModelsZF M ∧ M ⊆ W ∧
      (∀ a ∈ W, a.IsOrdinal → a ∈ M) ∧ powers W omegaZ ⊆ M → D ⊆ M) :
    D = sectionL D (powers D omegaZ) ∅ :=
  internal_section (W := W) ⟨⟨d,dw,o,r⟩,least⟩

example (l : IsLR W D) :
    ∀ X ∈ D, ∃ L ∈ D, L.IsOrdinal ∧ ∃ G ∈ D, ∀ y ∈ X,
      ∃ i ∈ L, ∃ x ∈ powers D omegaZ, ev (ev G i) x = y :=
  covers l

example (m : ModelsZF D) (a : A ∈ D) (h : D = sectionL D ∅ A) :
    ChoiceIn D := section_choice m a h

example (l : IsLR W D) (u : U ∈ D) :
    U ∈ D ∧ ∃ n : ℕ, ∃ p : Form (Option (Fin n)), ∃ v : Fin n → Z,
    (∀ i, v i ∈ D) ∧ (∀ i, (v i).IsOrdinal ∨ v i ∈ powers D omegaZ) ∧
      ∀ y ∈ D, p.sat D (fun _ => False) (bindVar y v) ↔ y = U :=
  real_parameters l u

example (l : IsLR W D) (ad : ∀ Y, IsPayoff D omegaZ Y → WinnerIn D omegaZ Y)
    (t : Theta D K) (i : I.IsOrdinal) (u : IsMeasure D I U) :
    ∃ b ∈ D, b ⊆ K ∧ U ∩ sectionL D ∅ b ∈ sectionL D ∅ b :=
  VerificationMaster.Support.trace l ad t i u

example (l : IsLR W D) (ad : ∀ Y, IsPayoff D omegaZ Y → WinnerIn D omegaZ Y)
    (i : I.IsOrdinal) (u : IsMeasure D I U) :
    ∃ A ∈ U, ∃ g ∈ D, IsFunc (powers D omegaZ) A g ∧
      ∀ y ∈ A, ∃ x ∈ powers D omegaZ, ev g x = y :=
  VerificationMaster.Support.small l ad i u

example (l : IsLR W D) (ad : Boundary.AD D) (t : Theta D K)
    (i : I.IsOrdinal) (u : IsMeasure D I U) :
    ∃ b ∈ K, ∃ A ∈ U, A ⊆ I ∧ ∃ f ∈ D, (∀ x ∈ A, ev f x ∈ b) ∧
      ∀ x ∈ A, ∀ y ∈ A, ev f x = ev f y → x = y :=
  support l ad t i u

example (l : IsLR W D) (ad : Boundary.AD D) (t : Theta D K)
    (ua : ∀ b ∈ K, TA.Square.UAAt D b) (i : I.IsOrdinal) (j : J.IsOrdinal)
    (u : IsMeasure D I U) (v : IsMeasure D J V) :
    ProductTest D I J U V := pair_below l ad t ua i j u v

open Literature.Propagation in
example (m : ModelsZFC W) (l : IsLR W D) (ad : Boundary.AD D) (t : Theta D K)
    (x : X ∈ K) (k : omegaZ ∈ X ∧ ∀ b ∈ X, ¬ Emb D X b) (base : TA.Square.UAAt D X)
    (p : ∀ L ∈ K, X ∈ L → Initial D L → ∀ U V, IsMeasure D L U → IsMeasure D L V →
      ∃ N, IsMeasure D X N ∧ ∀ J B, OrdinalPower D X N J B →
        L ∈ J ∧ Includes D X L N B ∧ Literature.Propagation.Internal D X N B U ∧ Literature.Propagation.Internal D X N B V) :
    (∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  two_inputs m l ad t x k base p
