def f(n):
    return 2 * n * n + 29


def isp(x):
    if x < 2:
        return False
    d = 2
    while d * d <= x:
        if x % d == 0:
            return False
        d += 1
    return True


def factor(x):
    d = 2
    while d * d <= x:
        if x % d == 0:
            return [d, x // d]
        d += 1
    return None


first = None
for n in range(0, 60):
    v = f(n)
    print(n, v, isp(v), factor(v))
    if first is None and not isp(v):
        first = n

print("FIRST COMPOSITE n =", first, "value =", f(first), "factors =", factor(f(first)))

# largest B such that f(n) prime for all 0<=n<=B
B = first - 1
print("repaired_prime_bound =", B)

# find smallest M>=2 such that f(n) composite for every positive multiple n of M
# verify over many k
for M in range(2, 101):
    ok = True
    for k in range(1, 200):
        if isp(f(M * k)):
            ok = False
            break
    if ok:
        print("SMALLEST M =", M)
        break

# show the structural reason for M=29
print("29 check:", [(k, f(29 * k), f(29 * k) // 29, isp(f(29 * k))) for k in range(1, 6)])
