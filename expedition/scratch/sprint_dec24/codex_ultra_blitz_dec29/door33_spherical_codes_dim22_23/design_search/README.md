# Lifting the Witt and Higman–Sims configurations

The twelve files named `rows_D-N.json` and the additional `hierarchical_100.json` contain integer directions before the final exact stereographic conversion in [build_codes.py](../build_codes.py). Their entries and the independent all-pairs check on the converted codes determine the bounds. The optimizer is optional and uses floating point only to suggest directions.

## Starting coordinates

Let $g$ be the binary polynomial with exponents $11,9,7,6,5,1,0$. In increasing order of 12-bit multipliers, keep the binary products with $g$ of weight seven containing the bit at position 22, counting from zero. Removing that bit gives the 77 hexads of the Witt design. Put $x_B=(11\chi_B-3\mathbf1)/\sqrt{528}$. These vectors sum to zero in each coordinate over the design and each vector lies in the zero-sum hyperplane. Their pair products are $1/12$ and $-3/8$.

Let $p=\mathbf1/\sqrt{22}$. To get the 100-point configuration, use these rows in order

$$
p,\quad v_i=-4p/11-\sqrt{10/11}(e_i-\mathbf1/22),\quad
y_B=p/11+\sqrt{120} x_B/11.
$$

The pair products are $1/11$ and $-4/11$. The negative products define the edges in each graph. In dimension 22 the extra lifting axis is $p$, and in dimension 23 it is $e_{23}$.

## Matched pairs and two tilted poles

The public [22,78](https://spherical-codes.org/code/22/78) and [23,95](https://spherical-codes.org/code/23/95) configurations suggested examining heights on widely separated scales. The present search starts from the incidence vectors above. It does not read the public coordinates.

Choose two adjacent roots. In the two lists of their neighbors, exclude both roots, then match across the lists using graph edges. The roots are indices 0 and the first negative neighbor of 0 in the Witt ordering, and 0 and 1 in the Higman–Sims ordering. Two points of a matched pair begin with the same signed height. Their negative pair product leaves room to lift them together. The next pair receives the opposite sign. Every four points the scale drops by a factor near 0.13. On the remaining points the height begins at zero. The scale is a further fraction of the last assigned scale. [seeds.json](seeds.json) gives the successful orderings, omitted indices, and parameters. Indexing starts at zero.

Write $Y_i$ for a retained unit vector, $s_i$ for the scale, $h_i=s_i a_i$, and $R_i=s_i^2 (I-Y_iY_i^T)u_i$. The new directions are $Y_i+R_i+h_i e$ for the lifting axis $e$. The tangent corrections enter at the same order as the quadratic changes in inner products from the heights. Put $C_i=\sqrt{1+\|R_i\|^2+h_i^2}$ and $b_i=(\|R_i\|^2+h_i^2)/(1+C_i)$. For an original contact of cosine $t_0$ and trial target $t=t_0-\epsilon$, the excess over $tC_iC_j$ is

$$
\epsilon+R_i\cdot Y_j+R_j\cdot Y_i+R_i\cdot R_j+h_ih_j-t(b_i+b_j+b_ib_j).
$$

The search minimizes squared positive parts of these excesses, divided first by $\max(s_i^2,s_j^2)$, with a further penalty on normalized heights beyond the initial scale. It uses L-BFGS-B. This expression avoids subtracting nearly equal full inner products during the search. For each sign $\sigma$ it then minimizes the largest value of $(Y_i+R_i)\cdot z+\sigma h_i$ in the box $[-1,1]^{22}$ by linear programming. The two new directions are $z+\sigma e$, projecting $z$ to the zero-sum hyperplane in dimension 22. The output uses coordinate rounding after multiplication by $10^{16}$. All pairs, including the original negative products and the new poles, require independent certification.

The 100-point tilted result extends the 99-point ordering by restoring vertex 13 and changing the scales. The hierarchical 100-point code below is a separate control.

## Hierarchical polar construction

For $N=100,101,102$ retain $p$, the two poles $\pm e_{23}$ and every $y_B-\delta p$. Add $N-80$ directions

$$
(1-b_i)v_i+b_i p+h_i e_{23},\quad
h_i=\frac{(-1)^i}{12\cdot6^{\lfloor i/2\rfloor}},\quad
b_i=\frac{99}{100}\frac{11}{30}h_i^2,\quad
\delta=h_{N-81}^2/10000
$$

for $0\le i<N-80$. The two opposite signs allow two vertices per scale. A small component toward $p$ reduces the contacts between distinct $v_i$. The small shift away from $p$ reduces contacts among the hexad vectors. [shells.py](shells.py) truncates $1/\sqrt{22}$, $\sqrt{10/11}$ and $\sqrt{120/(121\cdot528)}$ downward at 44 decimal places by integer square roots. It then rounds each component after multiplication by $10^{33}$ using exact fractions. These three codes strictly improve the exact $1/11$ reference while retaining its displayed ceiling. The published code at 102 is explicitly marked suboptimal.

## Optional replay

From this directory run `python -B shells.py` with the standard library and `python -B search_design.py` with NumPy and SciPy. Both compare the reconstructed directions to the JSON inputs without overwriting them. The numerical replay matched all ten arrays here with CPython 3.14.8, NumPy 2.6.0 and SciPy 1.18.1, using one BLAS thread and CPU only. Solver or BLAS changes can alter this search. The exact verification in the parent directory needs neither package.
