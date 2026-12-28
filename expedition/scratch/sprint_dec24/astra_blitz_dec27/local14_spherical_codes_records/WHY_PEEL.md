# Why the separation, covering and energy comparisons agree

## What fails when a quantizer keeps 64 of the 120 directions?

Pick a discarded vertex of a regular 600-cell. Its best possible dot product with a retained vertex is at most $\varphi/2$. This one input bounds the covering performance of every choice of retained vertices, even if the choice was optimized. The statement concerns the finite parent. Directions can move once the parent constraint is removed.

## Why can a 64-point orbit fill those holes?

There are four ways to choose one large coordinate and sixteen ways to assign signs. The resulting orbit has the right size without discarding any vertices. The group is the signed permutation group on four coordinates. This family has a long history in [permutation modulation](https://sites.math.unt.edu/~ashepler/papers/KimNationSheplerCoding.pdf). The comparison uses a particular rational seed.

For positive $a>b$, squared radius $c^2=a^2+3b^2$ and a unit input $v$, the largest cosine in that orbit equals

$$
\frac{b\|v\|_1+(a-b)\|v\|_\infty}{c}.
$$

First align every sign. Then the gain from moving the large magnitude to coordinate $j$ is $(a-b)|v_j|$. This leaves one maximum over four entries. For the chosen seed the gain coefficient is 64, so integer scores need only a shift and an addition after scaling the sum of magnitudes by 45.

## Why this seed?

Flipping a small sign costs $2b^2$ in dot product. Swapping the large entry with a small one costs $(a-b)^2$. At the crossover the ratio is $1+\sqrt2$. The integer search minimizes the larger competing cosine subject to $c\le150$ and returns $a=109,b=45,c=134$. The crossover explains the search strategy. No global optimality claim depends on that cutoff.

Squaring the support and subtracting $11858\|v\|^2$ leaves a sum of nonnegative terms, given in the report. Equality forces two tied maxima and two zeros for any nonzero input. The guaranteed cosine exceeds $\varphi/2$. At the same time, every distinct pair of codewords has cosine strictly below $\varphi/2$.

## Why does an upper bound on pair cosines need a different proof?

A missing vertex controls the largest hole. It says nothing about how often retained points come close to each other. Each possible inner product in the parent determines one of nine classes. Five matrices evaluated on those classes have explicit integer Gram factors. Their sums over every selected square submatrix are nonnegative, since each sum is a weighted sum of squares.

A linear combination of these matrices charges at most one unit for a nearest pair and at most zero for any other distinct pair. Its constant term grows with the square of the selection size. Removing the diagonal costs only a linear term. At 64 vertices at least 146 unordered nearest pairs remain. Replacing the charges by rounded-down Riesz potentials gives the energy bounds.

The integer map $a+b\varphi\mapsto500a+809b$ need not preserve products. It acts on two columns of the polynomial table only. Exact Gram identities prove positivity after the change. Applying the map to a distance before raising it to a power would invalidate the argument.

## Where does the lattice baseline enter?

Apply the orthogonal map $(u,v)\mapsto(u+v,u-v)/\sqrt2$ in each of two coordinate planes to the unit roots of $D_4$. A root supported in one plane becomes an axis. A root supported across both planes becomes a vector whose four entries have magnitude $1/2$. These are precisely the first 24 signed vertices in the certificate when grouped by antipodal pairs.

## Why do the smaller codes behave differently?

Four quaternion frames give 32 points after including opposites. Each frame supplies an identity matrix in the second moment, and inversion cancels odd moments. Selecting a clique controls the largest cross-frame dot product without disturbing either condition. The 16-point search gives up central symmetry to reach the smaller angular threshold, and its nonzero first moment rules out strength one.

## How does this transfer to SphereMap?

For each nonzero four-component block, use bits 0 through 3 for negative signs and bits 4 and 5 for the first index of greatest magnitude. Decode that coordinate to magnitude $109/134$ and the others to $45/134$. A zero component gets a positive sign. A zero block has no direction and needs a separate scale or application convention.

The spherical error applies directly to unit inputs. With exact block norm $r$ stored separately, the squared error bound is $r^2(2-154\sqrt2/134)$. Quantizing the scale would require its own analysis. The bit rule needs no table lookup. Independent blocks in higher dimensions keep this bound with their own scales. They do not give the same six-bit covering theorem on a higher-dimensional sphere.

`SphereMapCheck.cpp` checks the bit rule against the stored 64 rows. All labels round-trip. On the 83,520 nonzero integer vectors in $[-8,8]^4$ it agrees with an exhaustive maximum, including 33,344 ties and 192 inputs attaining the worst case. The proof of the global bound comes from the polynomial identity.

## How does this transfer to packed balls?

For centers at radius $L$ and maximum pair cosine $t$, the squared minimum distance is $2L^2(1-t)$. Equal balls centered at those points can have squared radius $L^2(1-t)/2$ before their interiors meet. For the 64-point code the ratio of squared ball radius to $L^2$ is $2025/17956$. A nearest pair of the 600-cell would force at most $(2-\varphi)/4$.

These are points in four-dimensional Euclidean space on a three-sphere. They model an angular packing constraint. They give no direct three-dimensional mechanical bearing design or improvement to the equal-radius kissing number.
