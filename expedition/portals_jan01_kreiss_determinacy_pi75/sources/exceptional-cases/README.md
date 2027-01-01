# Exceptional Cases in Geometry and Representation Theory

Type E₇ appears here in two very different existence problems. Serre’s Conjecture II asks for a rational point on a torsor. The Kapovich–Millson conjecture asks for an invariant tensor at the original scale. The ten papers collected here range from these questions about exceptional groups to the classification of symplectic quotients and the geometry of all 100 fake projective planes.

[All ten PDFs](papers/) · [Computations and reference data](computations/README.md) · [Run the short checks](computations/README.md#first-run)

## AI disclosure

OpenAI’s GPT-6.3 contributed substantially to the mathematical reasoning and the development of proofs across these ten papers. We also used it extensively to write and test the code for the computations and to draft and revise the manuscripts.

## Reflection groups and singularities

### 01 · [The Gordon–Martino, Bellamy–Thiel and Bonnafé Conjectures on Calogero–Moser Spaces](papers/01-Calogero-Moser.pdf)

Two constructions partition the irreducible characters of a Coxeter group, one through symplectic geometry and the other through Hecke algebras. The partitions and their [cuspidal families](https://arxiv.org/abs/1505.00486) agree for every finite Coxeter group at real parameters. Martino’s refinement holds for all finite complex reflection groups. The predicted closure order on symplectic leaves fails even for the dihedral group of order twelve. The paper gives the corrected order and proves Bonnafé’s normalization conjecture for the identity and for parameter-preserving diagram automorphisms. [Computations](computations/01/README.md)

### 02 · [Classification of Finite Linear Quotients Admitting Projective Symplectic Resolutions](papers/02-Symplectic-Resolutions.pdf)

After the [reductions of Bellamy, Schmitt and Thiel](https://arxiv.org/abs/2010.00880) and a correction to Cohen’s classification, 42 groups in dimension four remained. Ruling out all 42 leaves just the symmetric products of Kleinian surfaces and two exceptional four-dimensional quotients, up to products and smooth factors. [Arithmetic checks](computations/02/README.md)

## Representations and saturation

### 03 · [Uniqueness of Cuspidal Pairs in the Modular Generalized Springer Correspondence](papers/03-Modular-Springer.pdf)

[Achar, Henderson, Juteau and Riche](https://arxiv.org/abs/1507.00401) conjectured in 2015 that the nilpotent orbit and central character determine a cuspidal pair. The paper proves uniqueness over sufficiently large coefficient fields of positive characteristic and classifies the pairs at every bad prime for simply connected simple exceptional groups. [Character calculations](computations/03/README.md)

### 04 · [Demazure Weight Saturation in All Finite Types](papers/04-Demazure-Saturation.pdf)

The lattice points in a Demazure polytope that lie in the correct root-lattice coset are exactly the weights of the module. The proof settles E₇ and E₈, the last two cases of the [Besson–Jeralds–Kiers conjecture](https://arxiv.org/abs/2202.05405), by comparing pairs of facets independently of the highest weight. [Computations](computations/04/README.md)

### 05 · [The Kapovich–Millson Saturation Conjecture in Types E₆ and E₇](papers/05-Kapovich-Millson.pdf)

Knutson and Tao proved saturation in type A. [Kapovich and Millson’s 2005 conjecture](https://www.math.ucdavis.edu/~kapovich/EPR/cone4.pdf) extends it to simply laced groups. In E₆ and E₇, if three dominant weights sum to a root-lattice element and their tensor product acquires an invariant after dilation, it already has one at scale one. In E₈ the result covers the regular facets at nodes 2 through 8. [Computations and certificates](computations/05/README.md)

## Derived categories

### 06 · [The Kuznetsov–Smirnov Conjecture for Coadjoint Varieties of Exceptional Type](papers/06-Coadjoint-Varieties.pdf)

[Kuznetsov and Smirnov](https://arxiv.org/abs/2001.04148) predicted that the category left after removing a rectangular collection of bundles would recover a Dynkin diagram. Identifying the residual categories in type E completes the Dynkin classification. The full exceptional collections have lengths 126 on E₇/P₁ and 240 on E₈/P₈. [Computations](computations/06/README.md)

### 07 · [Exceptional Collections on All Fake Projective Planes](papers/07-Fake-Projective-Planes.pdf)

Mumford constructed the first fake projective plane in 1979. The classification gives exactly 100, in 50 conjugate pairs. All admit exceptional collections of three line bundles, even the four pairs where the canonical bundle has no cubic root. The orthogonal complement is a nonzero category with zero Hochschild homology, the phenomenon studied in [*Minifolds and Phantoms*](https://arxiv.org/abs/1305.4549). [Finite checks](computations/07/README.md)

## Algebraic groups, Langlands parameters and quantum dimensions

### 08 · [Serre’s Conjecture II in Type E₇](papers/08-Serre-II.pdf)

In his 1962 Brussels lecture, Serre asked whether every torsor under a semisimple simply connected group over a field of cohomological dimension at most two has a rational point. The proof for E₇ resolves the case left by [Gille’s work](https://indico.math.cnrs.fr/event/2919/attachments/2177/2581/Gille_slides.pdf), where the Tits algebra has index eight. [Root calculations](computations/08/README.md)

### 09 · [Global Langlands Parameters and the Exceptional Deligne–Simpson Problem](papers/09-Global-Langlands-Parameters.pdf)

Vincent Lafforgue’s global Langlands parametrization and Yun’s automorphic data give rigid ℓ-adic local systems for all 18 affirmative cases in [Kamgarpour and Whitbread’s table](https://arxiv.org/pdf/2603.20499#page=12) over suitable finite fields of sufficiently large characteristic. The local data force full geometric monodromy in all 14 cases of type E. The Hecke isomorphism concerns equivariant modifications along an entire fiber of the cover. [Root and orbit calculations](computations/09/README.md)

### 10 · [The Kuniba–Nakanishi–Suzuki Conjecture in Type E](papers/10-Restricted-Q-Systems.pdf)

At each positive integral level, the quantum dimensions of Kirillov–Reshetikhin modules give the unique positive solution of the restricted Q-system in E₇ and E₈. Together with the classical cases and [Gleitz’s E₆ theorem](https://arxiv.org/abs/1307.2738), this completes the simply laced cases of the 2011 quantum dimension conjecture. [Interval and polynomial calculations](computations/10/README.md)

---

The [computation guide](computations/README.md) separates the short checks from the full calculations. For paper 05 the repository includes the E₇ certificate generator, the manifest for all 256 frames and the complete frame containing the exceptional triple. The [regeneration instructions](computations/05/README.md#regenerating-the-full-certificates) cover the full set of 33,832,326 records.
