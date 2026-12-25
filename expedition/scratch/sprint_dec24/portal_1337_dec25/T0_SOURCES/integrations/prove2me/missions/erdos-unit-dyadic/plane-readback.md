For $`n\in\mathbb N`$, a configuration is a labelled list of $`n`$ points of $`\mathbb R^2`$. Write $`d_{ij}^2=\sum_{k=0}^1(x_{ik}-x_{jk})^2`$. The optimum $`u_n`$ is the natural-number supremum over injective configurations of the number of $`i\lt j`$ with $`d_{ij}^2=1`$. For real $`t,r`$, $`K_t(0)=0`$ and $`K_t(r)=e^{-1/r}/(t+(r-1)^2)`$ for $`r\ne0`$. The integral

$`G_n(t)=\int_{(\mathbb R^2)^n}\prod_i\frac{e^{-\|x_i\|^2/2}}{2\pi}\prod_{i\lt j}K_t(d_{ij}^2)\,dx`$

ranges over all configurations. `HasExponent n g` means $`\log G_n(t)/\log(1/t)\to g`$ as $`t\to0^+`$. The dyadic value $`D_n`$ is the real limsup of $`\log G_n(2^{-j})/(j\log2)`$ as $`j\in\mathbb N`$ tends to infinity.
