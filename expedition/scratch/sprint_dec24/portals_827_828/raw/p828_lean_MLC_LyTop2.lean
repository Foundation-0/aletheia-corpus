module

public import MLC.BdG
public import MLC.BdH
public import MLC.LgD
public import MLC.LtC
public import MLC.LyC3
public import MLC.TrH
public import MLC.YzCp

public section

/-! # The top theorem from rigidity

`mlc_of_rigid`: `M` is locally connected if every parameter whose renormalizations are all of satellite type, with relative periods `≤ b`, is the only parameter in its small copies (`Wr.DLFib b`). This is the form in which "bounded widths ⇒ one point" (`notes-review/PartB-widths.md`) gives the result; `Wr.DLSat`, the hypothesis of `mlc₈₁`, speaks of local connectivity at such parameters. -/

namespace MLC

/-- there is one number `b` such that `DLSat b`, or `DLFib b`, is enough -/
theorem mlc_one_bound : ∃ b, (Wr.DLSat b → LocallyConnectedSpace M) ∧ (Wr.DLFib b → LocallyConnectedSpace M) := by
  have hG := Lg.graphs Ly.mating Ly.uniqLine
  have O := Bd.out₁_of Tn.dht (Ly.lyu417B_graphs hG) fun F => Ly.transverseB hG F.renorm F.fin F.period
  obtain ⟨b, _, h1, h2⟩ := Bd.reduction₀ (Tn.sys Tn.dht) Tn.dht O (Bd.yoc_countable O.ren Yoc.core (Tr.ren Tn.dht O))
  exact ⟨b, h1, h2⟩

/-- **MLC, conditional on rigidity of satellite nests of bounded type.** OPEN TARGET: `Wr.DLFib b`. -/
theorem mlc_of_rigid (h : ∀ b, Wr.DLFib b) : LocallyConnectedSpace M :=
  let ⟨b, _, h2⟩ := mlc_one_bound
  h2 (h b)

end MLC
