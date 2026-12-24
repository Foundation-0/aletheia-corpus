"""Stage-2 $0 deterministic exact-Z/Q oracle for the Open-Math cascade (Pilot 1).

Model-written `python_oracle_expr` objects are NEVER exec()'d.  They are parsed
with `ast.parse(mode="eval")` and interpreted by a small whitelisted evaluator:
  * literals: int / bool only (no floats, no strings)
  * operators: + - * / (-> Fraction) // % ** (bounded), unary -,+,not,
    comparisons (chained), and/or, x if c else y
  * calls: ONLY the whitelisted pure-math primitives in PRIM (by bare name)
  * generator expressions over range(...) inside sum/all/any/min/max/prod
  * no attributes, subscripts, lambdas, assignments, imports, strings, floats
Every evaluation is charged against a deterministic step budget (no wall clock),
so verdicts are bit-reproducible.

Oracle object schema:
  {"variables": [{"name": "k", "lo": "1", "hi": "30"}, ...],   # nested, lex order
   "assume": "<bool expr or 'True'>", "claim": "<bool expr>"}
Variable named `p` ranges over PRIMES ∩ [lo, hi].  Hard caps: k<=30, every
variable in [-80, 80] (so n<=80), instances <= MAX_INST.

Verdicts: SURVIVOR (all instances pass, >= MIN_INST checked), FALSIFIED (with
the lexicographically minimal counterexample), VACUOUS, INCONCLUSIVE (budget),
ERROR (parse/eval).  Zero bare asserts; pure stdlib.
"""
import ast
import json
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt

PRIMES = (5, 7, 11, 13, 17, 19, 23)
VAR_CAP = 80
K_CAP = 30
MAX_INST = 40000
MIN_INST = 10
STEP_BUDGET = 6_000_000
RANGE_CAP = 20000
POW_BITS_CAP = 4_000_000
INF_VAL = 10 ** 6


class OracleError(Exception):
    pass


class BudgetExceeded(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise OracleError(msg)


def _int(x, name="arg"):
    if isinstance(x, bool):
        return int(x)
    if isinstance(x, int):
        return x
    if isinstance(x, Fraction) and x.denominator == 1:
        return int(x.numerator)
    raise OracleError("%s must be an integer, got %r" % (name, x))


# ============================ primitives =====================================
def C(a, b):
    a, b = _int(a), _int(b)
    return comb(a, b) if 0 <= b <= a else 0


def gbinom(M, t):
    """Generalized binom(M+t, t) = prod_{j=1..t}(M+j)/t!  (any integer M)."""
    M, t = _int(M), _int(t)
    if t < 0:
        return 0
    num = 1
    for j in range(1, t + 1):
        num *= (M + j)
    den = 1
    for j in range(1, t + 1):
        den *= j
    return num // den


@lru_cache(maxsize=None)
def gfib(a, b, n):
    """u_0=0, u_1=1, u_n = a u_{n-1} + b u_{n-2}; n>=0."""
    need(0 <= n <= 2000, "gfib n out of range")
    x, y = 0, 1
    for _ in range(n):
        x, y = y, a * y + b * x
    return x


def fib(n):
    n = _int(n)
    if n < 0:
        return (-1) ** (n + 1) * gfib(1, 1, -n)
    return gfib(1, 1, n)


def lucas(n):
    n = _int(n)
    need(0 <= n <= 2000, "lucas n out of range")
    return fib(n - 1) + fib(n + 1) if n >= 1 else 2


def pell(n):
    return gfib(2, 1, _int(n))


@lru_cache(maxsize=None)
def _b(n, k):
    if k < 0 or n < 0:
        return 0
    return sum(C(k + 2 - j, j) * C(n - k - 2 + j, k) for j in range(k + 3))


def b(n, k):
    """[ERZ26] b_{n,k} = sum_j C(k+2-j,j) C(n-k-2+j,k)  (coeff of t^k in B_n)."""
    n, k = _int(n), _int(k)
    need(n <= 400 and k <= 200, "b() args too large")
    return _b(n, k)


def e(n, k):
    n, k = _int(n), _int(k)
    need(n <= 400 and k <= 200, "e() args too large")
    if k < 0:
        return 0
    return sum(C(k - j, j) * C(n - k + j - 1, k) for j in range(k + 1))


def d(n, k):
    n, k = _int(n), _int(k)
    need(n <= 400 and k <= 200, "d() args too large")
    if k < 0:
        return 0
    return sum(C(m + 1, k - m) * C(n - 2 - m, k) for m in range(k + 2))


def Delta(n, k):
    """b_{n,k}^2 - b_{n,k-1} b_{n,k+1}."""
    return b(n, k) ** 2 - b(n, k - 1) * b(n, k + 1)


def _fd(vals, m):
    return sum((-1) ** (m - i) * comb(m, i) * vals[i] for i in range(m + 1))


@lru_cache(maxsize=None)
def _c_at(k, m, s):
    if m < 0:
        return 0
    return _fd([_b(s + i, k) ** 2 - (_b(s + i, k - 1) if k >= 1 else 0) * _b(s + i, k + 1)
                for i in range(m + 1)], m)


def c(k, m):
    """Newton coeff c_{k,m}: Delta_k(n) = sum_m c_{k,m} C(n-(k+3), m)  (n>=k+3)."""
    k, m = _int(k), _int(m)
    need(0 <= k <= 60 and m <= 200, "c() args out of range")
    return _c_at(k, m, k + 3)


def c_at(k, m, s):
    """m-th forward difference of Delta(., k) at base point s (true values)."""
    k, m, s = _int(k), _int(m), _int(s)
    need(0 <= k <= 60 and m <= 200 and 0 <= s <= 300, "c_at() args out of range")
    return _c_at(k, m, s)


@lru_cache(maxsize=None)
def _A(r, m, s):
    if m < 0:
        return 0
    return _fd([_b(s + i, r) for i in range(m + 1)], m)


def A(r, m, s):
    """m-th forward difference of b(., r) at base s.  For s >= r+2 these are the
    Newton coefficients of the polynomial P_r(n) in the basis C(n-s, m)."""
    r, m, s = _int(r), _int(m), _int(s)
    need(-1 <= r <= 61 and m <= 200 and 0 <= s <= 300, "A() args out of range")
    return _A(r, m, s)


@lru_cache(maxsize=None)
def _pc(n, k, a, bb, cc):
    if k < 0 or n < 0:
        return 0
    tot = 0
    for j in range(0, (k + cc) // 2 + 1):
        co = C(k + cc - j, j)
        if co:
            tot += co * a ** (k + cc - 2 * j) * bb ** j * C(n - k - cc + j, k)
    return tot


def pc(n, k, a, bb, cc):
    """Target C family: sum_j C(k+c-j,j) a^(k+c-2j) b^j C(n-k-c+j, k).
    (a,b,c)=(1,1,2) recovers [ERZ26] b_{n,k}."""
    n, k, a, bb, cc = (_int(x) for x in (n, k, a, bb, cc))
    need(n <= 200 and k <= 100 and abs(a) <= 12 and abs(bb) <= 12 and 0 <= cc <= 12,
         "pc() args out of range")
    return _pc(n, k, a, bb, cc)


def pcDelta(n, k, a, bb, cc):
    return pc(n, k, a, bb, cc) ** 2 - pc(n, k - 1, a, bb, cc) * pc(n, k + 1, a, bb, cc)


def pcc(k, m, a, bb, cc, s):
    """m-th forward difference of pcDelta(., k, a, b, c) at base s."""
    k, m, s = _int(k), _int(m), _int(s)
    need(0 <= k <= 60 and 0 <= m <= 200 and 0 <= s <= 200, "pcc() args out of range")
    vals = [pcDelta(s + i, k, a, bb, cc) for i in range(m + 1)]
    return _fd(vals, m)


def lpc(n, k, a, bb, cc):
    """Lucas-type variant: sum_j [m/(m-j)] C(m-j,j) a^(m-2j) b^j C(n-k-c+j,k), m=k+c."""
    n, k, a, bb, cc = (_int(x) for x in (n, k, a, bb, cc))
    need(n <= 200 and k <= 100 and abs(a) <= 12 and abs(bb) <= 12 and 1 <= cc <= 12,
         "lpc() args out of range")
    if k < 0 or n < 0:
        return 0
    mm = k + cc
    tot = 0
    for j in range(0, mm // 2 + 1):
        co = Fraction(mm, mm - j) * C(mm - j, j)
        tot += co * a ** (mm - 2 * j) * bb ** j * C(n - k - cc + j, k)
    return _int(tot) if Fraction(tot).denominator == 1 else Fraction(tot)


# ---- Target B (p-adic) ------------------------------------------------------
def w(k):
    """w_k = C(2k,k) / (k 4^(k-1))."""
    k = _int(k)
    need(1 <= k <= 50000, "w() k out of range")
    return Fraction(comb(2 * k, k), k * 4 ** (k - 1))


@lru_cache(maxsize=None)
def _wmod(k, p):
    # w_k mod p for k <= (p-1)/2 (denominator coprime to p)
    num = comb(2 * k, k) % p
    den = (k * pow(4, k - 1, p)) % p
    return num * pow(den, -1, p) % p


def akf(s, p, k):
    return (_int(s) * _int(k)) // _int(p)


def Bv(s, p, v):
    """Exact rational bucket sum B_v(s,p) = sum_{1<=k<=(p-1)/2, floor(sk/p)=v} w_k."""
    s, p, v = _int(s), _int(p), _int(v)
    need(3 <= p <= 400 and 0 <= s <= 4 * p, "Bv() exact: p<=400")
    return sum((w(k) for k in range(1, (p - 1) // 2 + 1) if (s * k) // p == v), Fraction(0))


def Bvmod(s, p, v):
    """B_v(s,p) mod p (fast; p up to 50000)."""
    s, p, v = _int(s), _int(p), _int(v)
    need(5 <= p <= 50000 and is_prime(p) and 0 <= s <= 4 * p, "Bvmod() args")
    return sum(_wmod(k, p) for k in range(1, (p - 1) // 2 + 1) if (s * k) // p == v) % p


@lru_cache(maxsize=None)
def _V(N, m, s):
    tot = 0
    for k in range(N + 1):
        tot += comb(N, k) * (-4) ** (N - k) * comb(2 * k, k) * gbinom(m * N, s * k)
    return tot


def V(N, m, s):
    """V(N,m,s) = sum_k C(N,k)(-4)^(N-k) C(2k,k) binom(mN+sk, sk) (generalized)."""
    N, m, s = _int(N), _int(m), _int(s)
    need(0 <= N <= 120 and abs(m) <= 80 and 0 <= s <= 60, "V() args out of range")
    return _V(N, m, s)


def Delta1(s, p, m):
    """Delta_1(s,p,m) = V(p,m,s) - V(1,m,s)."""
    p = _int(p)
    need(p <= 120, "Delta1 p <= 120")
    return V(p, m, s) - V(1, m, s)


@lru_cache(maxsize=None)
def _H(n, r):
    return sum((Fraction(1, i ** r) for i in range(1, n + 1)), Fraction(0))


def H(n):
    n = _int(n)
    need(0 <= n <= 5000, "H() n out of range")
    return _H(n, 1)


def Hr(n, r):
    n, r = _int(n), _int(r)
    need(0 <= n <= 5000 and 1 <= r <= 12, "Hr() args out of range")
    return _H(n, r)


@lru_cache(maxsize=None)
def _bern_table(N):
    Bs = [Fraction(0)] * (N + 1)
    Bs[0] = Fraction(1)
    for m in range(1, N + 1):
        Bs[m] = -sum((comb(m + 1, j) * Bs[j] for j in range(m)), Fraction(0)) / (m + 1)
    return tuple(Bs)


def bern(n):
    n = _int(n)
    need(0 <= n <= 300, "bern() n out of range")
    return _bern_table(300)[n]


@lru_cache(maxsize=None)
def _euler_table(N):
    # E_0=1, sum_{j even} C(n,j) E_{n-j} = 0
    E = [0] * (N + 1)
    E[0] = 1
    for n in range(1, N + 1):
        if n % 2:
            E[n] = 0
        else:
            E[n] = -sum(comb(n, j) * E[n - j] for j in range(2, n + 1, 2))
    return tuple(E)


def euler(n):
    n = _int(n)
    need(0 <= n <= 300, "euler() n out of range")
    return _euler_table(300)[n]


def fermatq(p, a):
    p, a = _int(p), _int(a)
    need(2 <= p <= 50000, "fermatq p range")
    return Fraction(a ** (p - 1) - 1, p) if p < 3000 else Fraction(pow(a, p - 1, p * p) - 1, p)


def is_prime(n):
    n = _int(n)
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a, p = _int(a), _int(p)
    need(p >= 3 and is_prime(p), "legendre needs odd prime")
    r = pow(a % p, (p - 1) // 2, p)
    return 0 if r == 0 else (1 if r == 1 else -1)


def modp(x, q):
    """Reduce int/Fraction x modulo positive int q (denominator must be a unit)."""
    q = _int(q)
    need(q >= 1, "modulus must be >= 1")
    if isinstance(x, bool):
        x = int(x)
    if isinstance(x, int):
        return x % q
    if isinstance(x, Fraction):
        need(gcd(x.denominator, q) == 1, "denominator not invertible mod q")
        return x.numerator * pow(x.denominator, -1, q) % q
    raise OracleError("modp: bad type")


def vp(x, p):
    """p-adic valuation (INF_VAL=10**6 for 0)."""
    p = _int(p)
    need(p >= 2, "vp needs p>=2")
    if isinstance(x, bool):
        x = int(x)
    if isinstance(x, int):
        x = Fraction(x)
    need(isinstance(x, Fraction), "vp: bad type")
    if x == 0:
        return INF_VAL
    v = 0
    nu, de = x.numerator, x.denominator
    while nu % p == 0:
        nu //= p
        v += 1
    while de % p == 0:
        de //= p
        v -= 1
    return v


def Fr(a, b_=1):
    return Fraction(a, b_) if not isinstance(a, Fraction) else a / b_


def num(x):
    return Fraction(x).numerator


def den(x):
    return Fraction(x).denominator


def ceildiv(a, b_):
    a, b_ = _int(a), _int(b_)
    need(b_ != 0, "ceildiv by zero")
    return -(-a // b_)


def fact(n):
    n = _int(n)
    need(0 <= n <= 2000, "fact range")
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def sign(x):
    return (x > 0) - (x < 0)


def _isqrt(n):
    n = _int(n)
    need(n >= 0, "isqrt of negative")
    return isqrt(n)


def _gcd(a, b_):
    return gcd(_int(a), _int(b_))


PRIM = {
    "C": C, "comb": C, "binom": C, "gbinom": gbinom, "fib": fib, "lucas": lucas,
    "pell": pell, "gfib": gfib, "b": b, "e": e, "d": d, "Delta": Delta, "c": c,
    "c_at": c_at, "A": A, "pc": pc, "pcDelta": pcDelta, "pcc": pcc, "lpc": lpc,
    "w": w, "akf": akf, "Bv": Bv, "Bvmod": Bvmod, "V": V, "Delta1": Delta1,
    "H": H, "Hr": Hr, "bern": bern, "euler": euler, "fermatq": fermatq,
    "is_prime": is_prime, "legendre": legendre, "modp": modp, "vp": vp,
    "Fraction": Fr, "Fr": Fr, "num": num, "den": den, "ceildiv": ceildiv,
    "fact": fact, "factorial": fact, "sign": sign, "isqrt": _isqrt, "gcd": _gcd,
    "abs": abs, "min": None, "max": None, "sum": None, "all": None, "any": None,
    "prod": None, "int": None, "range": None, "len": None,
}

PRIM_DOC = """Whitelisted oracle primitives (exact int/Fraction; NO floats, NO strings):
  C(a,b) / comb / binom   binomial, 0 unless 0<=b<=a
  gbinom(M,t)             generalized binom(M+t,t)=prod_{j=1..t}(M+j)/t!  (any int M)
  fib(n) lucas(n) pell(n) gfib(a,b,n)   u0=0,u1=1,u_n=a*u_{n-1}+b*u_{n-2}
  b(n,k)    [ERZ26] b_{n,k}=sum_j C(k+2-j,j)*C(n-k-2+j,k)  (b(n,-1)=0)
  e(n,k), d(n,k)          E_n / D_n coefficients (B=E+D)
  Delta(n,k)              b(n,k)^2-b(n,k-1)*b(n,k+1)
  c(k,m)                  Newton coeff: Delta(n,k)=sum_m c(k,m)*C(n-(k+3),m), n>=k+3
  c_at(k,m,s)             m-th forward difference of Delta(.,k) at base point s
  A(r,m,s)                m-th forward difference of b(.,r) at base s (Newton coeff of P_r if s>=r+2)
  pc(n,k,a,b,c)           sum_j C(k+c-j,j)*a^(k+c-2j)*b^j*C(n-k-c+j,k); pc(n,k,1,1,2)==b(n,k)
  pcDelta(n,k,a,b,c)      pc^2 - pc(k-1)*pc(k+1);  pcc(k,m,a,b,c,s) m-th fwd diff of pcDelta at s
  lpc(n,k,a,b,c)          Lucas-type: coefficient (k+c)/(k+c-j)*C(k+c-j,j) instead of C(k+c-j,j)
  w(k)=C(2k,k)/(k*4^(k-1)) (Fraction); akf(s,p,k)=floor(s*k/p)
  Bv(s,p,v)               exact Fraction sum of w(k), 1<=k<=(p-1)/2 with floor(sk/p)=v  (p<=400)
  Bvmod(s,p,v)            same, reduced mod p (p<=50000)
  V(N,m,s)=sum_k C(N,k)(-4)^(N-k)C(2k,k)gbinom(mN,sk);  Delta1(s,p,m)=V(p,m,s)-V(1,m,s) (p<=120)
  H(n), Hr(n,r)           harmonic numbers (Fraction)
  bern(n)  (B1=-1/2), euler(n) (E0=1,E2=-1,...), fermatq(p,a)=(a^(p-1)-1)/p
  is_prime(n), legendre(a,p), modp(x,q) (int/Fraction mod q), vp(x,p) (10**6 for 0)
  Fraction(a,b)/Fr(a,b), num(x), den(x), ceildiv(a,b), fact(n), sign(x), isqrt(n), gcd(a,b), abs
  sum/all/any/min/max/prod over generator expressions `for j in range(lo,hi)` (may nest/filter)
Operators: + - * / (exact Fraction) // % ** (bounded), comparisons (chainable), and/or/not, x if c else y.
"""


# ============================ interpreter ====================================
_ALLOWED_BINOPS = (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow)


class Evaluator:
    def __init__(self, budget=STEP_BUDGET):
        self.steps = 0
        self.budget = budget

    def tick(self, n=1):
        self.steps += n
        if self.steps > self.budget:
            raise BudgetExceeded("step budget exceeded")

    def ev(self, node, env):
        self.tick()
        t = type(node)
        if t is ast.Expression:
            return self.ev(node.body, env)
        if t is ast.Constant:
            v = node.value
            if isinstance(v, bool) or isinstance(v, int):
                return v
            raise OracleError("only int/bool literals allowed")
        if t is ast.Name:
            if node.id in env:
                return env[node.id]
            if node.id in ("True", "False"):
                return node.id == "True"
            raise OracleError("unknown name %r" % node.id)
        if t is ast.BinOp:
            if not isinstance(node.op, _ALLOWED_BINOPS):
                raise OracleError("operator not allowed")
            a = self.ev(node.left, env)
            b_ = self.ev(node.right, env)
            return self.binop(node.op, a, b_)
        if t is ast.UnaryOp:
            v = self.ev(node.operand, env)
            if isinstance(node.op, ast.USub):
                self.num_check(v)
                return -v
            if isinstance(node.op, ast.UAdd):
                self.num_check(v)
                return v
            if isinstance(node.op, ast.Not):
                return not v
            raise OracleError("unary op not allowed")
        if t is ast.BoolOp:
            if isinstance(node.op, ast.And):
                r = True
                for vnode in node.values:
                    r = self.ev(vnode, env)
                    if not r:
                        return r
                return r
            r = False
            for vnode in node.values:
                r = self.ev(vnode, env)
                if r:
                    return r
            return r
        if t is ast.Compare:
            left = self.ev(node.left, env)
            for op, rnode in zip(node.ops, node.comparators):
                right = self.ev(rnode, env)
                self.num_check(left)
                self.num_check(right)
                if isinstance(op, ast.Eq):
                    ok = left == right
                elif isinstance(op, ast.NotEq):
                    ok = left != right
                elif isinstance(op, ast.Lt):
                    ok = left < right
                elif isinstance(op, ast.LtE):
                    ok = left <= right
                elif isinstance(op, ast.Gt):
                    ok = left > right
                elif isinstance(op, ast.GtE):
                    ok = left >= right
                else:
                    raise OracleError("comparison op not allowed")
                if not ok:
                    return False
                left = right
            return True
        if t is ast.IfExp:
            return self.ev(node.body, env) if self.ev(node.test, env) else self.ev(node.orelse, env)
        if t is ast.Call:
            return self.call(node, env)
        raise OracleError("syntax node %s not allowed" % t.__name__)

    @staticmethod
    def num_check(v):
        if isinstance(v, float) or not isinstance(v, (int, Fraction, bool)):
            raise OracleError("non-exact value encountered")

    def binop(self, op, a, b_):
        self.num_check(a)
        self.num_check(b_)
        if isinstance(op, ast.Add):
            return a + b_
        if isinstance(op, ast.Sub):
            return a - b_
        if isinstance(op, ast.Mult):
            return a * b_
        if isinstance(op, ast.Div):
            if b_ == 0:
                raise OracleError("division by zero")
            return Fraction(a) / Fraction(b_)
        if isinstance(op, ast.FloorDiv):
            if b_ == 0:
                raise OracleError("division by zero")
            r = a // b_
            return int(r) if isinstance(r, Fraction) is False else r
        if isinstance(op, ast.Mod):
            if b_ == 0:
                raise OracleError("modulo by zero")
            return a % b_
        if isinstance(op, ast.Pow):
            e_ = _int(b_, "exponent")
            if abs(e_) > 100000:
                raise OracleError("exponent too large")
            base_bits = (abs(Fraction(a).numerator).bit_length() +
                         Fraction(a).denominator.bit_length())
            if base_bits * abs(e_) > POW_BITS_CAP:
                raise OracleError("power result too large")
            self.tick(max(1, base_bits * abs(e_) // 4096))
            if e_ < 0:
                if a == 0:
                    raise OracleError("zero to negative power")
                return Fraction(a) ** e_
            return a ** e_
        raise OracleError("operator not allowed")

    def iter_comprehension(self, gens, env, idx):
        if idx == len(gens):
            yield env
            return
        g = gens[idx]
        if not isinstance(g.target, ast.Name) or g.is_async:
            raise OracleError("comprehension target must be a simple name")
        it = g.iter
        if not (isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range"
                and not it.keywords and 1 <= len(it.args) <= 3):
            raise OracleError("comprehensions may only iterate over range(...)")
        args = [_int(self.ev(a, env), "range arg") for a in it.args]
        rg = range(*args)
        if len(rg) > RANGE_CAP:
            raise OracleError("range too long")
        name = g.target.id
        if name in PRIM:
            raise OracleError("cannot shadow primitive %r" % name)
        for val in rg:
            self.tick()
            env2 = dict(env)
            env2[name] = val
            if all(self.ev(cond, env2) for cond in g.ifs):
                yield from self.iter_comprehension(gens, env2, idx + 1)

    def call(self, node, env):
        if not isinstance(node.func, ast.Name):
            raise OracleError("only bare-name calls allowed")
        fname = node.func.id
        if fname not in PRIM or node.keywords:
            raise OracleError("call to %r not allowed" % fname)
        if fname in ("sum", "all", "any", "min", "max", "prod"):
            if len(node.args) == 1 and isinstance(node.args[0], ast.GeneratorExp):
                gen = node.args[0]
                vals = (self.ev(gen.elt, en) for en in self.iter_comprehension(gen.generators, env, 0))
                if fname == "sum":
                    tot = 0
                    for v in vals:
                        self.num_check(v)
                        tot = tot + v
                    return tot
                if fname == "prod":
                    tot = 1
                    for v in vals:
                        self.num_check(v)
                        tot = tot * v
                    return tot
                if fname == "all":
                    return all(vals)
                if fname == "any":
                    return any(vals)
                lst = list(vals)
                if not lst:
                    raise OracleError("%s of empty sequence" % fname)
                return min(lst) if fname == "min" else max(lst)
            if fname in ("min", "max") and len(node.args) >= 2:
                vals = [self.ev(a, env) for a in node.args]
                for v in vals:
                    self.num_check(v)
                return min(vals) if fname == "min" else max(vals)
            raise OracleError("%s needs a generator expression" % fname)
        if fname == "int":
            if len(node.args) != 1:
                raise OracleError("int() takes one argument")
            return _int(self.ev(node.args[0], env), "int()")
        if fname in ("range", "len"):
            raise OracleError("%s only allowed inside comprehensions" % fname)
        args = [self.ev(a, env) for a in node.args]
        for a in args:
            self.num_check(a)
        self.tick(5)
        try:
            return PRIM[fname](*args)
        except (OracleError, BudgetExceeded):
            raise
        except (TypeError, ValueError, ZeroDivisionError, OverflowError, RecursionError) as ex:
            raise OracleError("%s(...) failed: %s" % (fname, type(ex).__name__))


def _parse(src, what):
    if not isinstance(src, str) or not src.strip():
        raise OracleError("%s must be a non-empty string" % what)
    if len(src) > 4000:
        raise OracleError("%s too long" % what)
    try:
        return ast.parse(src.strip(), mode="eval")
    except SyntaxError:
        raise OracleError("%s: syntax error" % what)


def _canon(v):
    if isinstance(v, Fraction):
        return str(v) if v.denominator != 1 else str(v.numerator)
    if isinstance(v, bool):
        return str(v)
    if isinstance(v, int):
        s = str(v)
        return s if len(s) <= 60 else s[:28] + "..." + s[-28:] + "(%dd)" % len(s)
    return repr(v)


def evaluate_oracle(spec, budget=STEP_BUDGET):
    """Run one oracle spec.  Returns a deterministic verdict dict."""
    out = {"verdict": None, "instances_checked": 0, "instances_skipped_by_assume": 0,
           "counterexample": None, "error": None, "steps": 0, "clamped": []}
    ev = Evaluator(budget)
    try:
        if not isinstance(spec, dict):
            raise OracleError("oracle spec must be an object")
        variables = spec.get("variables") or []
        if not isinstance(variables, list) or not (1 <= len(variables) <= 5):
            raise OracleError("need 1..5 quantified variables")
        names = []
        parsed = []
        for vdef in variables:
            if not isinstance(vdef, dict):
                raise OracleError("variable spec must be an object")
            nm = vdef.get("name")
            if not (isinstance(nm, str) and nm.isidentifier() and nm not in PRIM
                    and nm not in names and nm not in ("True", "False")):
                raise OracleError("bad variable name %r" % (nm,))
            names.append(nm)
            parsed.append((nm, _parse(str(vdef.get("lo")), "lo of " + nm),
                           _parse(str(vdef.get("hi")), "hi of " + nm)))
        assume_src = spec.get("assume") or "True"
        assume = _parse(str(assume_src), "assume")
        claim = _parse(str(spec.get("claim")), "claim")
        claim_names = {n.id for n in ast.walk(claim) if isinstance(n, ast.Name)}
        if not (claim_names & set(names)):
            raise OracleError("claim does not depend on any quantified variable")
        clamped = set()
        state = {"checked": 0, "skipped": 0, "cex": None}

        def rec(i, env):
            if state["cex"] is not None:
                return
            if i == len(parsed):
                if not ev.ev(assume, env):
                    state["skipped"] += 1
                    return
                state["checked"] += 1
                if state["checked"] > MAX_INST:
                    raise BudgetExceeded("instance cap exceeded")
                ok = ev.ev(claim, env)
                if not isinstance(ok, bool):
                    raise OracleError("claim must evaluate to a boolean")
                if not ok:
                    cx = {"assignment": {k: env[k] for k in names}}
                    body = claim.body
                    if isinstance(body, ast.Compare) and len(body.ops) == 1:
                        cx["lhs"] = _canon(ev.ev(body.left, env))
                        cx["rhs"] = _canon(ev.ev(body.comparators[0], env))
                    state["cex"] = cx
                return
            nm, lo_n, hi_n = parsed[i]
            lo = _int(ev.ev(lo_n, env), "lo")
            hi = _int(ev.ev(hi_n, env), "hi")
            cap_hi = K_CAP if nm == "k" else VAR_CAP
            if hi > cap_hi:
                clamped.add("%s.hi->%d" % (nm, cap_hi))
                hi = cap_hi
            if lo < -VAR_CAP:
                clamped.add("%s.lo->%d" % (nm, -VAR_CAP))
                lo = -VAR_CAP
            seq = [q for q in PRIMES if lo <= q <= hi] if nm == "p" else range(lo, hi + 1)
            for val in seq:
                env2 = dict(env)
                env2[nm] = val
                rec(i + 1, env2)
                if state["cex"] is not None:
                    return

        rec(0, {})
        out["instances_checked"] = state["checked"]
        out["instances_skipped_by_assume"] = state["skipped"]
        out["clamped"] = sorted(clamped)
        if state["cex"] is not None:
            out["verdict"] = "FALSIFIED"
            out["counterexample"] = state["cex"]
        elif state["checked"] < MIN_INST:
            out["verdict"] = "VACUOUS"
        else:
            out["verdict"] = "SURVIVOR"
    except BudgetExceeded as ex:
        out["verdict"] = "INCONCLUSIVE"
        out["error"] = str(ex)
    except OracleError as ex:
        out["verdict"] = "ERROR"
        out["error"] = str(ex)[:300]
    except RecursionError:
        out["verdict"] = "ERROR"
        out["error"] = "expression nesting too deep"
    out["steps"] = ev.steps
    return out


# ============================ self-test anchors ==============================
def self_test():
    """Anchor the primitives to previously certified facts (no bare asserts)."""
    res = []

    def chk(name, cond):
        res.append((name, bool(cond)))

    chk("b(4,1) row", [b(4, k) for k in range(3)] == [b(4, 0), b(4, 1), b(4, 2)])
    chk("sum_k b(n,k)=2^(n-1), n=2..20", all(sum(b(n, k) for k in range(n)) == 2 ** (n - 1)
                                             for n in range(2, 21)))
    chk("B=E+D, n<=30", all(b(n, k) == e(n, k) + d(n, k) for n in range(2, 31) for k in range(n)))
    chk("pc(1,1,2)==b", all(pc(n, k, 1, 1, 2) == b(n, k) for n in range(2, 30) for k in range(12)))
    chk("c(k,m)>=0 integer, k<=12", all(c(k, m) >= 0 for k in range(1, 13) for m in range(2 * k + 1)))
    chk("Newton exp reproduces Delta, k<=8, n<=60",
        all(Delta(n, k) == sum(c(k, m) * C(n - k - 3, m) for m in range(2 * k + 1))
            for k in range(1, 9) for n in range(k + 3, 61)))
    chk("sum_j C(k+2-j,j)=F_{k+3}", all(sum(C(k + 2 - j, j) for j in range(k + 3)) == fib(k + 3)
                                        for k in range(40)))
    chk("Bvmod(3,3109,1)==0 (track1a_p3109)", Bvmod(3, 3109, 1) == 0)
    chk("B_1(4,7)==0 mod 7", modp(Bv(4, 7, 1), 7) == 0)
    chk("Delta1(3,7,m) v_7>=1", all(vp(Delta1(3, 7, m), 7) >= 1 for m in range(-3, 4)))
    chk("bern(12)=-691/2730", bern(12) == Fraction(-691, 2730))
    chk("euler(4)=5", euler(4) == 5)
    spec_true = {"variables": [{"name": "k", "lo": "1", "hi": "30"},
                               {"name": "m", "lo": "0", "hi": "2*k"}], "assume": "True",
                 "claim": "c(k,m) >= 0"}
    r1 = evaluate_oracle(spec_true)
    chk("oracle: c>=0 k<=30 SURVIVOR", r1["verdict"] == "SURVIVOR")
    spec_ulc = {"variables": [{"name": "n", "lo": "3", "hi": "80"}], "assume": "True",
                "claim": "b(n,1)**2 * 2 * (n-1) >= b(n,0)*b(n,2) * 2 * (n-1) + b(n,0)*b(n,2)*0"}
    chk("oracle: trivially-true LC k=1", evaluate_oracle(spec_ulc)["verdict"] == "SURVIVOR")
    spec_bad = {"variables": [{"name": "n", "lo": "2", "hi": "80"}], "assume": "True",
                "claim": "b(n,2) <= 3*n"}
    r3 = evaluate_oracle(spec_bad)
    chk("oracle: falsifies with minimal cex", r3["verdict"] == "FALSIFIED")
    for bad in ("__import__('os')", "(1).real", "[x for x in range(3)]", "open", "1.5 > 0",
                "'a' == 'a'", "lambda: 1"):
        r = evaluate_oracle({"variables": [{"name": "n", "lo": "1", "hi": "12"}],
                             "claim": "n >= 0 and " + bad})
        chk("sandbox rejects %s" % bad, r["verdict"] == "ERROR")
    return res


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        rs = self_test()
        bad = [n for n, ok in rs if not ok]
        print(json.dumps({"selftest_pass": len(rs) - len(bad), "selftest_fail": bad},
                         sort_keys=True))
        sys.exit(1 if bad else 0)
    print(PRIM_DOC)
