# The Galois Theory of Deconstructed Fields

*A Lean Repository Digestion*  
Martin H. Weissman  
Prepared with OpenAI Astra 6.3

[Read the manuscript (PDF)](deconstructed-fields.pdf)

The [preface](preface.tex) describes how Martin H. Weissman and OpenAI Astra 6.3 are preparing the book from the anonymously released Lean sources. The red line in the PDF marks the end of the mathematical text the author has thoroughly reviewed.

## Chapter 1. Subgroup systems

1. A category of finite sets
2. Sums and tensor products
3. Subgroup systems over M
4. Operations on allowed subgroups
5. Fiber products and tensor products

## Chapter 2. Rank and metric

1. Rank
2. The rank metric
3. Continuity

## Chapter 3. Morphisms of subgroup systems

1. Morphisms
2. Preservation of operations
3. Subsystems
4. Embeddings
5. Specializations

## Chapter 4. Fields and subspaces

1. The subgroup system of a field
2. Allowed endomorphisms
3. Recovery of the field
4. Recovery of field homomorphisms
5. Classical Galois theory
6. Hamilton’s quaternions

## Chapter 5. Smooth G-sets

1. The infinite symmetric group
2. Smooth G-sets
3. The topos of smooth G-sets
4. Atoms and frames
5. Independence and the independent product
6. Metric spaces and completion, including the measure algebra of a product
7. Smooth actions on ranked subgroup systems
8. Functions of binary variables

## Chapter 6. Deconstructed fields

1. The definition
2. The field of scalars
3. Global sections

## Roadmap

The roadmap after Chapter 6 states the definitions and results planned for the next chapters. It covers embeddings, generated subfields, the hypothesis of richness, the Galois correspondence, largest Galois extensions, lifting translations, and the realization of compact groups.

## Sources

The references at the foot of the chapter pages link to related definitions and arguments in a [fixed revision of constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations).

The examples of doubling and reduction modulo a prime in Chapter 3 illustrate the definitions in the linked sources. The classical proofs in Chapter 4 specialize the graph and coordinate arguments to ordinary vector spaces. The classification of subsystems and the full faithfulness statement are formulated here in the language of the book. Section 4.6 applies the graph argument to Hamilton’s quaternions. The calculation with rotations and the counterexample to the Galois correspondence are elementary additions to the exposition. 

Chapter 5 expresses the permutation action in terms of smooth G-sets. Sections 5.1–5.3 construct the functor on countable subsets and injections and extend it by direct limits. Section 5.4 verifies the axioms of the atomic topology and proves the equivalence with sheaves on the category of atoms. The probability example in Section 5.6 uses Fremlin’s treatment of infinite products. The categorical characterization of the independent product is deduced in the text from the results on frames and equivariant maps. Section 5.7 compares the Galois and quaternionic actions of Chapter 4. Section 5.8 describes functions on the power set of Ω by their restrictions to finite sets of variables. The group M remains external. Chapter 6 uses “deconstructed field” for the Lean class `Tensor` and states completeness separately. Its identification of the subsystem of global sections uses the argument of `mem_of_numbers` in coordinates.

## Building the book

With a full TeX Live or MacTeX installation, run the following command from the repository root.

```sh
latexmk -pdf -halt-on-error deconstructed-fields.tex
```

This updates the PDF, the table of contents and the cross-references. The build uses pdfLaTeX, the New PX fonts, mathrsfs and tikz-cd. All mathematical text is in LaTeX. The Lean repository is only needed to follow the source links.

## Editing

- [deconstructed-fields.tex](deconstructed-fields.tex) sets the title and the order of the chapters.
- [preface.tex](preface.tex) contains the preface and the statement of review.
- [preamble.tex](preamble.tex) defines the typography, notation, statement numbering and Lean links.
- [chapters/01-subgroup-systems.tex](chapters/01-subgroup-systems.tex) contains Chapter 1.
- [chapters/02-rank-and-metric.tex](chapters/02-rank-and-metric.tex) contains Chapter 2.
- [chapters/03-morphisms.tex](chapters/03-morphisms.tex) contains Chapter 3.
- [chapters/04-fields-and-subspaces.tex](chapters/04-fields-and-subspaces.tex) contains Chapter 4.
- [chapters/05-smooth-sets.tex](chapters/05-smooth-sets.tex) contains Chapter 5.
- [chapters/06-deconstructed-fields.tex](chapters/06-deconstructed-fields.tex) contains the opening sections of Chapter 6.
- [roadmap.tex](roadmap.tex) outlines the material to follow.
- [bibliography.tex](bibliography.tex) contains the bibliography.

To update the review boundary, move the single command `\ReviewLine{last-reviewed-label}{first-unreviewed-label}` immediately before the first unreviewed section. Update `\ReviewDate` in the preamble and revise the preface to reflect the author's review of the current text. Rebuild to refresh the section numbers and the link from the preface.

For a new chapter, create a file in `chapters/` beginning with `\chapter{...}`. Add its `\input{chapters/...}` before `\backmatter` in the main file. Use `\section{...}` for numbered sections. Definitions, propositions and corollaries share a counter within each section.

The PDF is tracked so it can be read on GitHub. Rebuild it after editing the source. Use `latexmk -c deconstructed-fields.tex` to remove auxiliary files while keeping the PDF.
