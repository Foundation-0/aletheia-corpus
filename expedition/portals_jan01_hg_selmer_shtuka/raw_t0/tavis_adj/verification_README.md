# Checking the examples at five and seven

For Proposition `prop:seven`, the supplied points give seven instances
of the line and transfer equations. The check starts with the curves
and coordinates, so verification requires no enumeration of slope
vectors, division search or numerical rank calculation.

## Replay

From the paper directory run

```sh
bash verification/verify.sh
```

The script checks SHA256SUMS, runs PARI/GP 2.17.3 and compares the
complete deterministic output with results.json. It uses a 512 MB GP
stack, one thread and no random inputs. Supply Bash, Coreutils and
GP on PATH. If GP is absent the script uses
`nix shell nixpkgs#pari -c bash verify.sh`.
On a system with a different version of GP, run that Nix command
directly with a package set providing 2.17.3. The ordering of the
three degree-seven factors in the transfer fixes an embedding.

The first computation ends with `Checked all seven curves.`
To see the full computed array, from this directory run

```sh
printf 'read("check.gp");print(verify())\n' | gp -fq -s 512M
```

## Certificate

The pinned inputs and outputs use 59,089 bytes for witnesses.json,
6,973 for check.gp, 494 for verify.sh and 735 for results.json.

The input witnesses.json is one JSON array of integers and arrays.
The first entry is schema version 1. The next six entries specify

1. the monic degree-24 polynomial for F,
2. a period generating F,
3. the image of the field generator under σ,
4. the element r selecting a prime over seven,
5. the monic degree-21 polynomial for M, and
6. the monic degree-14 polynomial for J.

Defining polynomials use descending powers. Each field element is
a pair consisting of a positive denominator and the numerator
coefficients in the power basis of the field generator. The period
uses descending powers. Every other field element uses ascending
powers, beginning with the constant term.

The last entry contains seven records in the order 9, 10, 13, 14,
15, 17, 18. These integers identify the records. Each record gives
the label, rational short coefficients (a,b) as pairs of denominator
and numerator, the slope and intercept in J, the two coordinates of
Q in M and the two coordinates of R in F. Every curve uses the
equation y² = x³ + ax + b. The assertions quantify over these seven
inputs. The certificate makes no completeness claim about other
solutions of the chord equations.

In results.json the schema number precedes the base curve's pair of
Frobenius invariants and the seven output records. Each record gives
the label, Frobenius pair, poles, eigenvalue-four digits and
eigenvalue-two digits. A pole entry is a prime, the positive pole
order of j and the split sign (+1 split, −1 nonsplit).

## Exact checks

**Fields and character.** For y² + xy + y = x³ + x², let a, b, c
temporarily denote the abscissas of P, 2P and 4P on a nonzero
seven-torsion orbit. Put z₀ = ζ + ζ⁻¹ for a primitive seventh root,
and zᵢ₊₁ = zᵢ² − 2. The checked period is a z₀ + b z₂ + c z₁.
The resultant over the division polynomial and three cyclotomic
choices has the degree-24 minimal polynomial cubed, after removing
the leading factor of seven. The checker orients σ by sending the
period to a z₂ + b z₁ + c z₀. This fixes the torsion vector in the
chosen description and acts on ζ by exponent four. Thus the square
of the line-to-quotient character takes value four on σ.

The checker verifies irreducibility, signatures and the orbit degrees
for the embeddings into the projective field. An octic factor over M
has a coefficient generating M. A cubic factor over J has a
coefficient generating J, and J contains √−7. The split reduction at
4733 exhibits fourteen distinct triples on 21 edges, each edge in
two triples. Distinct reductions imply distinct characteristic-zero
triples.

**Lines and transfer.** In the cubic algebra over J the verifier
checks y = cx + d. The characteristic polynomial of the abscissa
is exactly X³ + aX + b − (cX + d)² by a resultant. This verifies
the entire intersection, including multiplicities. Conjugation gives
all fourteen instances. The abscissa has degree 21.

Over F the polynomial of M has three septic factors. In the first
factor the verifier interpolates y = h(x) in the basis of powers of
the abscissa and computes its monic polynomial f. Replacing f by
the monic associate of (X³ + aX + b − h²)/f and h by −h modulo
the new polynomial preserves the sum of points by the divisor of
y − h(x). The code checks each exact division and degree drop.
The last linear factor gives the transfer P. Direct elliptic
addition checks the relative trace of R is zero and both identities

    (2 − σ²)R = P,      [7]R = (2 − σ)P.

**Local digits.** At seven, r singles out the unique prime where it
has valuation one. Its ramification index is eight and the residue
field is 𝔽₇. Set u = r⁸/7 with residue 2. The element 2r/u agrees
through degree seven with the unique uniformizer π satisfying
π⁸ = 14 and π/r ≡ 1 modulo the maximal ideal. Indeed the error
in the eighth power after division by 14 has valuation at least
seven, and eight is a unit. The checker works by successive residue
extraction using 2r/u.

On [8]R and [8]σR it takes z = −x/y and reads the coefficients of
z + (2a/5)z⁵ in powers π through π⁶. These represent the formal
logarithm to this precision by the supersingular estimate in the
proof. If the two vectors are d and f, the output gives
(f − 2d)/2 and (4d − f)/2 modulo seven. The first vector has nonzero
first entry. The second vanishes in positions 1, 2, 6 and has a
nonzero entry among 3, 4, 5. Thus the reductions are independent.
The proof passes from these local tests to global saturation.

**Reduction and separation.** At 7, 17 and 41 the checker counts
fibres after completing the square and compares with the elliptic
trace routine. It verifies that all models have good reduction at
these primes and trace zero at seven. Each recorded pair consists
of a_q²/q modulo seven at q = 17, 41. The eight pairs are distinct.
For each pole it compares the denominator of j with the minimal
discriminant and multiplicative Kodaira symbol. It checks the split
sign by the tangent criterion. At two the minimal model has a₁ odd
and the translated quadratic coefficient is a₂ + a₃ modulo two.
Each auxiliary curve has a simple pole at a prime larger than seven
away from the bad primes of the base curve. Row 9 also has a
split pole of order seven at two. The lower toric fixed-line check
uses the sign at the poles with q²ᵏ = 1 modulo seven for k = 1, 2.

## Arithmetic assumptions

This is an exact certificate replay using PARI's number fields,
polynomial factorization, ideals, linear algebra, resultants and
elliptic arithmetic. The verifier compares two ways of counting the
Frobenius traces. The chord resultants check all roots at once and
the group identities cross-check the transfer. The claims use the
mathematical interpretation in the proposition, including the
formal logarithm comparison. The local digits and group identities
do not compute a Selmer upper bound or an exact global rank.

## Conductor 162 at five

The directory five contains the inputs for Theorem 9.1. From this
directory run bash five/verify.sh for this example alone. It requires
PARI/GP 2.17.3. Each input in points.gp lists the denominator and
then the coefficients on the six powers of w starting at one,
followed by those powers multiplied by the square root of five.
Each consecutive pair of inputs gives X and Y/e.

The output of digits.gp is ordered by point, forward then inverse,
then prime, with six logarithm digits in each row. The parameter
is −X/Y on the short model. The script works on the quadratic
twist over the degree-twelve field, with coordinates βX and βeY.
For a parameter Z/e the logarithm is (Z+162Z⁵/β²)/e through
degree six by the formal differential. To normalize, take a=4/Δ,
π=a(a⁶/5)^(−1/6) using the principal unit root, and divide the
logarithm by b/e for b²=2β. The two binomial series need only
relative precision six. The first digit and the independence
test are checked separately by cross.gp using the actual group
law in degree twenty-four. Its arrays list the depths for the
five differences in the proof, ordered by character then place.

In rank.gp the quintic roots are adjoined by successive monic
division. The class group of the ordered-pair field is certified
unconditionally. The degree-24 unit computation only produces
candidates. The script checks each unit and its conjugate, then
computes the rank twice, by residue logarithms and by applying
the truncated logarithm to eighth powers modulo three. In this
ring a principal increment z satisfies z³=0, so this logarithm
is z+z². The file rank.json gives the smaller class number,
the top signature, local indices and degrees at two and three,
and the rank of the unit image. The printed claims need no
hypothesis on the degree-24 class number.

On the even degree-24 model the sign change of the generator
is the unique involution. Indeed the automorphism group is the
normalizer of a five-cycle group modulo that group, cyclic of
order four. The fixed field therefore agrees with L.

## Two finite Selmer groups

The additional check finite.gp is for Corollary 9.2. These are
two further degree-24 fields. The code eliminates the abscissa
for the completed ordinate and uses the duplication formula
for the two ordinates in the cubic resolvent. Rows in finite.json
give the symmetric degree, field degree, signature, discriminant,
norm cutoff, number of prime ideals checked, principal power,
ramification index at five and two unit ranks. The ideal checks
use explicit equality in Hermite normal form. The unit tests use
logarithmic derivatives in the uniformizer basis through degree
19 and a separate computation in the unit group modulo five.
The generation bound uses the Dedekind zeta input specified in
the corollary. The printed calculation does not test that input.

The final line of the combined replay is
`Verified the points, relative rank and two unit tests at five`.
