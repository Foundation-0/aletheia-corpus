# Phase-1 Repo Survey — Four non-PC repos linked from rel-int.ai
Survey date: 2025-01-01. All cloned shallow (--depth 1) into /tmp/m3_pc_research/repos_sweep.
All four default branch = `main`.

## SHAs & file counts
| Repo | Dir | HEAD SHA | Tracked files |
|------|-----|----------|---------------|
| discopy/discopy | discopy_discopy | 849eafbc1fc34dbf4e595ea41efabfe670580a9b | 377 |
| rel-int/discopy-next | rel-int_discopy-next | 831a51df9ed0893607b2c436019f4564ed9c45ca | 2413 |
| Quantinuum/lambeq | Quantinuum_lambeq | 868048e10ee61f313cc8642f1595037e995aa7b1 | 163 |
| quantinuum-dev/optyx | quantinuum-dev_optyx | b7c92dce34ff4f34dfdebad03b315930f4d5f5af | 149 |

## Purposes
- discopy/discopy: Python toolkit for computing with string diagrams (monoidal/categories). Applied category theory + categorical quantum mechanics + formal grammars (QNLP). Stable/release line.
- rel-int/discopy-next: Development/next-gen DisCoPy. Much larger. Adds neural (discopy.neural), photonic (discopy.photonic), lambek, peirce, egraph, csp, kleisli, monad, linear, traced/*, feedback/*, semicompact, discolean (Lean formalization), property-testing (discopy.testable). This is the rel-int.org active development fork.
- Quantinuum/lambeq: QNLP toolkit (quantum NLP). Bobcat parser, text2diagram, ansatz, training (pytorch/pennylane/tket), backends (tensor/quantum), experimental discocirc, oncilla parser. Depends on discopy.*
- quantinuum-dev/optyx: ZX/ZW-based library for networked hybrid qubit-photon architectures. Built on DisCoPy. Depends on discopy>=1.2.0, perceval-quandela, graphix, pytket-pyzx, pyzx, quimb/cotengra. core/ + compiler/ module layout is nearly identical to discopy-next's discopy/photonic/{core,compiler} (same filenames: channel, control, diagram, path, zw, zx, mbqc, path_cover, patterns, semm, semm_decompiler) => optyx is essentially the standalone extraction of discopy-next's photonic module.

## Key external repo links
- discopy: CQCL/lambeq, CQCL/tket, Quantomatic/pyzx, google/jax, google/TensorNetwork, bgavran/Category_Theory_Machine_Learning
- discopy-next: CQCL/lambeq, CQCL/tket, CQCL/guppylang, Quantomatic/pyzx, zxcalc/pyzx, jcmgray/quimb, jcmgray/cotengra, masashi-y/depccg, Quandela/Perceval, TeamGraphix/graphix, leanprover-community/mathlib4, google/jax, bgavran/Category_Theory_Machine_Learning, khalil-research/1D-ARC, toumix/desire, TauCetiProject/TauCeti; rel-int.org siblings: rel-int/lambek, rel-int/optyx, rel-int/TRMP, rel-int/Recursive_GNNs, rel-int/wiki
- lambeq: quantinuum/lambeq-docs, explosion/spacy-experimental, sapienzanlp/maverick-coref, masashi-y/depccg (DepCCG), huggingface/transformers
- optyx: discopy/discopy (builds on), CQCL/optyx, CQCL/guppylang, jcmgray/quimb, jcmgray/cotengra, Quandela/Perceval, TeamGraphix/graphix, zxcalc/pyzx

## Key paper links (arXiv/DOI)
- discopy: EPTCS.333.13 (DisCoPy paper), arXiv 2205.05190 (quantum CS), 0908.3347 (Selinger survey), 2212.14494 (monoidal streams), + ~20 more category-theory arXiv refs
- discopy-next: same core + many more (0810.0084, 1603.08788, 2109.10044 bobcat, 2110.10641, 2401.07055, 2402.15332, 2405.10801, 2406.15882, 2503.15611, etc.), DOI 10.1038/s41586-024-08404-x (Nature), 10.1038/430849a
- lambeq: arXiv 2110.04236 (lambeq paper), 2109.10044 (Bobcat), 1904.03478, 1905.10876, 1804.00633, 2408.06061, 2409.08777
- optyx: arXiv 1603.08788, DOI 10.1038/430849a, 10.1038/s41586-024-08404-x

## PC / ScalingPCtoLLMs relevance
NONE. Case-insensitive git grep across ALL tracked files in all four repos for: predictive.?coding, scalingpc, free.?energy principle, friston, ragazzoni, active inference => zero hits. These are string-diagram/category-theory/QNLP/quantum-photonic tools with no predictive-coding or ScalingPCtoLLMs content. Any PC connection is only indirect/organizational (rel-int.org hosts both these and possibly PC work), not technical.

## CI workflows
- discopy: build, benchmark, benchmark-comment, proptest, no-todo-on-main
- discopy-next: build, benchmark, benchmark-comment, changelog, doctests, gottfried-review, lean, main-red, no-todo-on-main, proptest, readthedocs, secret-scan
- lambeq: build_test
- optyx: main

Full per-repo URL dumps saved at /tmp/m3_pc_research/repos_sweep/<dir>_urls.txt
