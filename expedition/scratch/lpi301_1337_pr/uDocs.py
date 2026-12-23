from pathlib import Path
def edit(name,old,new):
 p=Path(name)
 s=p.read_text()
 if s.count(old)!=1: raise ValueError(old)
 p.write_text(s.replace(old,new))
def line(file,key,new):
 old,=[l for l in Path(file).read_text().splitlines() if key in l]
 edit(file,old,new)
edit('README.md','(results/erdos-361/) | 🟡','(results/erdos-361/) | ✅')
edit('CONTENTS.md','Other ranges of Erdős 361 are outside the claim. | Partial |','Lean covers Conjecture 9.4. The uniform extension is a written proof. | Complete |')
line('docs/lean-status.md','| Matijasevick’s odd-target conjecture |',r"""| Matijasevick’s odd-target conjecture | Complete | `Erdos361OddTarget.matijasevick_conjecture_9_4` proves [Conjecture 9.4](../results/erdos-361/README.md) without an extra hypothesis. For fixed $`0\lt c\lt 1`$ and all large odd $`t`$, only the evens up to $`\lfloor ct\rfloor`$ attain the maximum. The uniform extension remains outside the [Lean proof](../results/erdos-361/FORMALIZATION.md). |""")
edit('docs/verification.md','proves Conjecture 9.4 from the sparse case of Freiman’s lemma, an explicit hypothesis, and is part of the `scripts/verify_lean.sh` package gate.', 'proves Conjecture 9.4 using [the proof of the sparse Freiman lemma](../lean/Conjectures/FreimanSparse.lean). The package check includes both modules.')
edit('docs/formalization.md','## Ruzsa’s question on progressions in uniform sets',"""## Matijasevick’s odd-target conjecture

[The Lean proof](../results/erdos-361/FORMALIZATION.md) now uses Kneser’s theorem to prove the sparse sumset bound. This completes Conjecture 9.4. The uniform theorem for other least nondivisors remains a written result.

## Ruzsa’s question on progressions in uniform sets""")
edit('HISTORY.md','# History\n',"""# History

## 22 December 2026 · Matijasevick’s odd-target conjecture

The [Lean proof of Conjecture 9.4](results/erdos-361/FORMALIZATION.md) now proves the sparse case of Freiman’s lemma from the existing proof of Kneser’s theorem. This removes the last extra hypothesis.
""")
line('results/erdos-361/README.md','**Lean status:',"""**Lean status.** [Lean proves Conjecture 9.4](../../lean/Conjectures/Erdos361OddTarget.lean) and the size formula. The [sparse case of Freiman’s lemma](../../lean/Conjectures/FreimanSparse.lean) follows from Kneser’s theorem. The uniform extension above remains outside the [formalization](FORMALIZATION.md).""")
p=Path('results/erdos-361/FORMALIZATION.md')
line(p,'**Lean status:',"""**Lean status.** Lean proves Corollary 2 without an extra hypothesis. [FreimanSparse.lean](../../lean/Conjectures/FreimanSparse.lean) proves `freimanSparseLemma_holds` from [Kneser's theorem](../../lean/Conjectures/PlagneExactOrder.lean), `PlagneExactOrder.kneserHypothesis_holds`.""")
line(p,'**Review status.',"""**Review status.** The [written proof](README.md) has no independent review. An earlier check tested the sparse lemma on all 7,409 qualifying sets with $l\\le14$. The Lean proof now covers every qualifying set.""")
line(p,'- Freiman\'s lemma in the sparse case is assumed,', '')
s=p.read_text().replace('_of_freimanSparse','').replace(' (hF : FreimanSparseLemma)','').replace("In words, assume Freiman's lemma and fix","Fix").replace(' (same hypothesis)','')
s=s.replace(' under the hypothesis, which its proof uses only when $c<1$','').replace('uses `FreimanSparseLemma` once','applies `freimanSparseLemma_holds`').replace(" The formalization uses Freiman's lemma instead, as a hypothesis.",'')
s=s.replace('## What is not covered\n\n\n',"""### Sparse case of Freiman's lemma

Reduce the set modulo its largest element. Only the two endpoints coincide. Kneser's theorem bounds the number of residue classes in the sumset. The original set and its translate by the maximum supply two representatives for each original class.

If the sumset fills the group, this count suffices. Otherwise, choose a coset of the stabilizer that meets the sumset but misses the original classes. The stabilizer consists of shifts preserving the sumset. Adding the two parts of the original set that contribute to this coset gives the extra integer sums needed for the bound.

## What is not covered

""")
p.write_text(s)
