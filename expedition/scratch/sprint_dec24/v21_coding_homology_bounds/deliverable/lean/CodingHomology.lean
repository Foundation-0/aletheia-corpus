import CodingHomology.Named
import CodingHomology.Reader
import CodingHomology.CertificateSuite
/-
Binary codes, chain complexes over finite fields, hypergraph products, bit flipping and matroid representability.
Core library only.

* `Field`, `Sum`, `Matrix`, `Linear`, `Dimension`: finite fields and linear algebra
* `Code`, `Cube`, `Bounds`, `MacWilliams`, `Mds`: linear codes, their weights and the classical bounds
* `Chain`, `Product`, `Toric`: homology of complexes with three terms, and products of check matrices
* `Tanner`: short cycles and bit flipping
* `Matroid`, `Uniform`, `Fano`, `Regular`, `Unimodular`: which fields represent a matroid
* `Bits`, `Walk`, `Pascal`: decision procedures on numbers
* `Checker`, `Reader`, `CertificateSuite`: certificates, their format and the stored examples
* `Named`: codes and complexes with their parameters
-/
