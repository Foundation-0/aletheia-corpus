module

public import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.Defs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem zequiv_trans (h : ZEquiv S T) (h' : ZEquiv T U) : ZEquiv S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def IsCat (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : Cat V, ZEquiv w.unitTensorProduct T

namespace IsCat

theorem isCatalyst_unitTensorProduct (z : Cat V) : IsCat z.unitTensorProduct := ⟨z, IsIntegerRestriction.refl _, IsIntegerRestriction.refl _⟩

theorem congr (h : IsCat S) (e : ZEquiv S T) : IsCat T := let ⟨w, hw⟩ := h; ⟨w, zequiv_trans hw e⟩

theorem ne_zero (h : IsCat T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.res.ne_zero w.unitTensorProduct_ne_zero

theorem integral (h : IsCat T) : Integral T := let ⟨w, hw⟩ := h; hw.2.integral w.integral

private theorem units {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    IsCat (tensorProdFamily (X := fun i _ => Fin (n i + 1)) fun i => unitOn (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    ZEquiv.of_equiv (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [tensorProdFamily, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem isCatalyst_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, IsCat (T i)) : IsCat (tensorProdFamily T) := by
  choose z hz using h
  refine IsCat.congr ?_ ⟨IsIntegerRestriction.intRestriction_kroneckerPi fun i => (hz i).1, IsIntegerRestriction.intRestriction_kroneckerPi fun i => (hz i).2⟩
  refine (units (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (ZEquiv.of_equiv (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [tensorProdFamily, Fintype.prod_sigma]
  rfl

protected theorem pw (h : IsCat T) (n : ℕ) : IsCat (pw n T) := IsCat.isCatalyst_kroneckerPi (X := fun _ : Fin n => Y) fun _ => h

protected theorem kr (hS : IsCat S) (hT : IsCat T) : IsCat (kr S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine IsCat.congr ?_ ⟨hz.1.kr hw.1, hz.2.kr hw.2⟩
  exact (IsCat.isCatalyst_kroneckerPi fun b : Bool => isCatalyst_unitTensorProduct (cond b z w)).congr
    ⟨IsIntegerRestriction.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      IsIntegerRestriction.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [AbcFoundations.tensorProdFamily, Fintype.prod_bool]
        rfl⟩

protected theorem unitOn {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    IsCat (unitOn (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine IsCat.congr (S := unitOn (A := Fin (n + 1)) S) ?_
    ⟨unitOn_mono S (by simp [hn]), unitOn_mono S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, tensorPow_one _⟩

end IsCat
end AbcFoundations.Tiling
