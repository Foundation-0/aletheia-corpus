import GoldIntegration.Paper

/-! The printed corollary with its hypotheses spelled out. These examples are
validation code only. No production declaration imports this module. -/
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation VerificationMaster
variable {H M I J U V K : Z}

example (m : ModelsZF H) (d : AD H) :
    ∃ K, OmegaOne H K ∧
      let X := K ∪ degrees H
      let U := Boundary.push H X (clubFilter H K) id
      let V := Boundary.push H X (Boundary.martin H) id
      X ∈ H ∧ ImageOf H (Cantor H) X ∧ IsMeasure H X U ∧ IsMeasure H X V ∧
        ¬ ProductTest H X X U V ∧ ¬ Square H X X U V ∧
        ¬ (∃ (s : Step H X U) (t : Step H X V), Nonempty (Over s t)) :=
  GoldIntegration.negative m d

example (m : ModelsZF H) (d : AD H) (k : OmegaOne H K) :
    let X := K ∪ degrees H
    let U := Boundary.push H X (clubFilter H K) id
    let V := Boundary.push H X (Boundary.martin H) id
    X ∈ H ∧ (∃ f ∈ H, IsFunc (Cantor H) X f ∧ ∀ y ∈ X, ∃ x ∈ Cantor H, ev f x = y) ∧
      IsMeasure H X U ∧ IsMeasure H X V ∧
      ¬ ProductTest H X X U V ∧ ¬ Square H X X U V ∧ ¬ Boundary.Internal H X X U V :=
  Goldberg.single_image m d k

example (m : ModelsZFC M)
    (l : (ModelsZF H ∧ H ⊆ M ∧ (∀ i ∈ M, i.IsOrdinal → i ∈ H) ∧ Cantor M ⊆ H) ∧
      ∀ E : Z, (ModelsZF E ∧ E ⊆ M ∧ (∀ i ∈ M, i.IsOrdinal → i ∈ E) ∧ Cantor M ⊆ E) → H ⊆ E)
    (d : AD H) :
    ∀ I ∈ H, I.IsOrdinal → ∀ U V, IsMeasure H I U → IsMeasure H I V → Square H I I U V :=
  Goldberg.ordinal_ua m l d

example :
    ∀ M H : Z, ModelsZFC M → IsLR M H → AD H →
      ∀ I ∈ H, I.IsOrdinal → ∀ U V, IsMeasure H I U → IsMeasure H I V →
        ProductTest H I I U V :=
  Goldberg.goldberg420

example (m : ModelsZFC M) (l : IsLR M H) (d : AD H)
    (i : I.IsOrdinal) (j : J.IsOrdinal) (u : IsMeasure H I U) (v : IsMeasure H J V) :
    ProductTest H I J U V ∧ Square H I J U V ∧
      ∃ (s : Step H I U) (t : Step H J V), Nonempty (Over s t) :=
  Goldberg.ordinal_pair m l d i j u v

example (m : ModelsZFC M) (l : IsLR M H) (d : AD H)
    (i : I.IsOrdinal) (j : J.IsOrdinal) (u : IsMeasure H I U) (v : IsMeasure H J V) :
    (∃ A B, Family H I J A ∧ Family H J I B ∧
      ∀ E ∈ powers H (ZFSet.prod I J), Law U A V B (fun x y => pair x y ∈ E)) ∧
      Boundary.Square H I J U V ∧ Boundary.Internal H I J U V := by
  obtain ⟨⟨a,r,b,s,f,g,q⟩,x,y⟩ := GoldIntegration.mixed m l d i j u v
  exact ⟨⟨a,b,⟨r,f⟩,⟨s,g⟩,q⟩,x,y⟩

example (m : ModelsZFC M) (l : IsLR M H) (d : AD H) :
    (∀ X ∈ H, X.IsOrdinal → TA.Square.UAAt H X) ∧
    (∀ X ∈ H, X.IsOrdinal → ∀ U V, IsMeasure H X U → IsMeasure H X V →
       Boundary.Square H X X U V) ∧
    (∀ I J U V, I.IsOrdinal → J.IsOrdinal → IsMeasure H I U → IsMeasure H J V →
      ProductTest H I J U V ∧ Square H I J U V ∧ Boundary.Internal H I J U V) ∧
    ¬ RealUA H ∧ ¬ ArbitraryUA H ∧ MartinPart H ∧ ClubPart H ∧
    ∃ K, OmegaOne H K ∧ Boundary.push H K (Boundary.martin H) (ck H K) = clubFilter H K ∧
      Obstruction H K (clubFilter H K) ∧
      let X := K ∪ degrees H
      let U := Boundary.push H X (clubFilter H K) id
      let V := Boundary.push H X (Boundary.martin H) id
      X ∈ H ∧ ImageOf H (Cantor H) X ∧ IsMeasure H X U ∧ IsMeasure H X V ∧
        ¬ ProductTest H X X U V ∧ ¬ Square H X X U V ∧ ¬ Boundary.Internal H X X U V :=
  Goldberg.commonreal m l d

example (m : ModelsZFC M) (l : IsLR M H) (d : AD H) (t : Theta H K) :
    RealTest.Approximates H (Goldberg.firstSup H K)
      (Sample.tuples H K) (Sample.tests H) Sample.test left :=
  Goldberg.first_fits m l d t

example (m : ModelsZFC M) (l : IsLR M H) (d : AD H) :
    ∀ X ∈ H, X.IsOrdinal → TA.Square.UAAt H X := by
  obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := GoldIntegration.intervals m l d
  exact all

example (m : ModelsZFC M) (l : IsLR M H) (d : AD H) :
    ∃ X ∈ H, (∃ f ∈ H, IsFunc (Cantor H) X f ∧ ∀ y ∈ X, ∃ x ∈ Cantor H, ev f x = y) ∧
      ∃ U V, IsMeasure H X U ∧ IsMeasure H X V ∧ ¬ Boundary.Internal H X X U V := by
  obtain ⟨_,_,_,_,K,_,_,_,x,p,u,v,_,_,n⟩ := GoldIntegration.corollary.2 M H m l d
  exact ⟨K ∪ degrees H,x,p,_,_,u,v,n⟩
