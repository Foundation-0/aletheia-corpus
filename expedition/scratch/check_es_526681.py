import math

def factorize(n: int):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def divisors_from_factors(fac):
    divs = [1]
    for p, e in fac.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return divs

def has_es_solution_for_x_exact(n: int, x: int):
    # 1/y + 1/z = num/den <=> (num*y - den)*(num*z - den) = den^2
    # with u = num*y - den dividing den^2, 1 <= u <= den, (den + u) % num == 0
    num = 4 * x - n
    if num <= 0:
        return None
    den = n * x
    fn = factorize(n)
    fx = factorize(x)
    fden2 = {}
    for k, v in fn.items():
        fden2[k] = fden2.get(k, 0) + 2 * v
    for k, v in fx.items():
        fden2[k] = fden2.get(k, 0) + 2 * v
    for u in divisors_from_factors(fden2):
        if u <= den and (den + u) % num == 0:
            y = (den + u) // num
            v = (den * den) // u
            if (den + v) % num == 0:
                z = (den + v) // num
                return (x, y, z)
    return None

p = 526681
assert all(p % d != 0 for d in range(2, math.isqrt(p) + 1))
x0 = p // 4 + 1
found = None
for x in range(x0, x0 + 30):
    sol = has_es_solution_for_x_exact(p, x)
    if sol is not None:
        found = sol
        break
print("p =", p, "x0 =", x0, "smallest sol =", found, "4x-p =", 4*found[0] - p if found else None)
x, y, z = found
print("Exact check 4xyz == p(yz+xz+xy):", 4*x*y*z == p*(y*z + x*z + x*y))
