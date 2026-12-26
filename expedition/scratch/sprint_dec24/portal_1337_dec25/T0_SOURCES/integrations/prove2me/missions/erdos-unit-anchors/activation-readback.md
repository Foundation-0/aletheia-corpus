Set

$`A=\frac{n(n-1)}{M(n)},\quad m=\lfloor n^{1/3}\rfloor,\quad L=\max(1,M(m)/m),\quad H(u)=1+\log\log(3+u),`$

$`D=\max\bigl(\{1\}\cup\{M(j)/j:1\le j\le n,\ M(j)\le A\}\bigr).`$

Here $`M(n)`$ is the maximum contact count. An earlier neighbor $`j`$ of $`i`$ satisfies $`r(j)\lt r(i)`$ in a permutation of ranks and $`q_{ij}=1`$, with $`q_{ij}`$ the squared distance. `three` requires three distinct earlier neighbors. `two` requires two earlier neighbors whose displacement vectors from $`i`$ have nonzero determinant.

`OrderedRank x good b` asserts existence of a rank permutation $`r`$ and an exceptional set $`S`$ with $`|S|\le b`$, every $`i\notin S`$ satisfying `good` in this order, and $`\mathop{\mathrm{rank}}_{\mathbb R}J(x)\ge2(n-|S|)`$. The $`n^2\times2n`$ matrix has row $`2(x_i-x_j)`$ in block $`i`$, its negative in block $`j`$, and zeros elsewhere for $`(i,j)\in E(x)`$. All noncontact rows vanish. There is no requirement that $`S`$ come first or that earlier neighbors lie outside $`S`$.

`Approximation x b` asserts that for every real $`\varepsilon>0`$ there exist an injective $`y`$ and one intermediate field $`\mathbb Q\subseteq K\subseteq\mathbb R`$ of finite degree $`[K:\mathbb Q]\le e^b`$, with all coordinates of $`y`$ in $`K`$, $`E(y)=E(x)`$ exactly, and $`\|x_i-y_i\|_2\lt \varepsilon`$ for every $`i`$. Both $`y`$ and $`K`$ may depend on $`\varepsilon`$.

`ErrorBound n b` means there exists a real full exponent $`g`$ with $`3/2\le n+g-M(n)\le b`$.
