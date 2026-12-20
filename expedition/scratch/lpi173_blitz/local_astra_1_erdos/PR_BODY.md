## Powerful triples with unequal gaps

There is an absolute exponent $c>0$ such that $b>n^c$ for every triple
of powerful integers $n<n+a<n+b$. This proves the
[spacing conjecture in Erdős 364](https://www.erdosproblems.com/364)
for every index, including the initial one. It suffices in fact that
$n(n+a)(n+b)$ be powerful.

The main step is to make the radical estimate uniform in both shifts.
Normalise by $a$ and put $x=n/a$, $y=b/a$. The three logarithmic
minors give the projective point with coordinates $1/x$, $1/(x+1)$
and $1/(x+y)$. A quotient of two linear forms recovers $x^2$.
After accounting for polynomial relations between $x$ and $y$ this gives
$$\tfrac{15}{8}\log n\le\log\operatorname{rad}(n(n+a)(n+b))+K\log b.$$
The radical squared divides the product, which gives the spacing bound.

The [earlier spacing argument](https://hexagonmath.org/pdf/2612.02694v1)
is conditional. Here the logarithmic Jacobian estimate is a proved
theorem in the imported library. The existing study of consecutive
triples establishes conditional finiteness. The present result still
leaves open within this study whether any three consecutive positive
integers can all be powerful.

## Two thresholds for [Erdős 885](https://www.erdosproblems.com/885)

Three distinct positive integers have a uniformly bounded number of
common factor differences. Dually, only a uniformly bounded number of
positive integers can realise four prescribed distinct differences.
Both thresholds are sharp. One construction gives two integers in the
fixed ratio $25:81$ with arbitrarily many common differences, and
arbitrarily many squares with three common differences.

[Max Guillabert](https://github.com/max-otc/crx-erdos-885/tree/ca54c7ea50fbadb27f6ada2d808367d736ee0b03)
already disproved the universal statement. The contribution here is
the pair of thresholds and a proof through squarefree sextics. The
uniform bound does not decide order five.

## Verification

The three files in `studies/erdos-open-solves-wave3/` use Lean 4.36.0
with warnings treated as errors. The [study notes](studies/erdos-open-solves-wave3/README.md)
give the dependency revision and replay instructions. The reported
axioms are limited to propositional extensionality, classical choice
and quotient soundness. An independent exact arithmetic check covers
the initial powerful numbers, the rational identities, divisor sets
and the construction at six successive scales.
