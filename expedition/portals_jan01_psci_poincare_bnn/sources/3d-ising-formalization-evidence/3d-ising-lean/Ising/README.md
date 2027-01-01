# Proof library

[Repository overview](../README.md) · [Theorem index](../THEOREMS.md) · [Draft filename map](MODULES.md)

Use `import Ising` for both papers. To follow a particular result, start at its [proof link](../THEOREMS.md) and use the imports at the top of that file to follow its prerequisites.

| Guide | Lean import | What is included |
| --- | --- | --- |
| [Paper I](PaperI/README.md) | [`Ising.PaperI`](PaperI.lean) | Differential transcendence, partition functions and arithmetic growth. |
| [Paper II](PaperII/README.md) | [`Ising.PaperII`](PaperII.lean) | The arithmetic construction, pressure in a magnetic field and critical phenomena. |
| [Common results](Shared/README.md) | Import the module you need | The shared lattice, analytic, combinatorial and arithmetic arguments. |

## How to read the tree

The folder of a supporting file records **which paper entries import it**, including indirect imports. A theorem of Paper I can live in `Shared/` when Paper II also needs it. The proof guides point to such results directly.

| Part of the tree | Files |
| --- | ---: |
| [Shared by both papers](Shared/) | 1,097 |
| [Used only by Paper I](PaperI/) | 190 |
| [Used only by Paper II](PaperII/) | 735 |
| [Library entry](../Ising.lean) and two paper entries | 3 |
| **Total** | **2,025** |

[Paper I](PaperI.lean#L32) also proves two statements on non-holonomicity. The other folders follow mathematical topics. `Definitions.lean` and `Main.lean`, where present, introduce the objects and collect results for the surrounding topic.

For example, to use the result about the first transverse pole, import its module directly.

```lean
import Ising.PaperI.Anisotropic.Functions.CyclotomicPole

#check Ising3D.first_cyclotomic_pole
```

Some file comments refer to earlier draft numbering, filenames or scripts used during development. Consult the [module map](MODULES.md) for current file locations and the [theorem index](../THEOREMS.md) for the selected statements. The independent [comparator inputs](../Verification/README.md) sit outside this proof tree.
