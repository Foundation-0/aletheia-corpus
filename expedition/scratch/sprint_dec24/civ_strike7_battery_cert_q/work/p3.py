p='deliverable/check_battery_certificate.py'; s=open(p).read()
a=s.index("GRID = 2**104\n"); b=s.index("class Kinetics:")
s=s[:a]+'''GRID = 2**104        # enclosures are integers over this denominator
FINE = 2**192        # rates are snapped outward to this denominator
TERMS = 16
_FACT = 1
for _k in range(2, TERMS + 2):
    _FACT *= _k
# For 0 <= v <= 1/2 the tail after v^16/16! is at most
# v^17/17! * 1/(1 - v/18) <= (1/2)^17/17! * 36/35.
TAIL = Fraction(36, 35 * 2 ** (TERMS + 1) * _FACT)
TAIL_UNITS = -(-TAIL.numerator * GRID // TAIL.denominator)


def floor_ratio(a, b):
    return a // b


def ceil_ratio(a, b):
    return -(-a // b)


def growth(u, above):
    """Integer n with n/GRID a one-sided bound on exp(u), 0 <= u <= 400."""
    need(0 <= u <= 400, "exponent outside supported range")
    snap = ceil_ratio if above else floor_ratio
    halvings = 0
    while u > Fraction(2**halvings, 2):
        halvings += 1
    v = min(snap(u.numerator * GRID, u.denominator * 2**halvings), GRID // 2)
    total = GRID
    for k in range(TERMS, 0, -1):
        total = GRID + snap(v * total, GRID * k)
    if above:
        total += TAIL_UNITS
    for _ in range(halvings):
        total = snap(total * total, GRID)
    return total


'''+s[b:]
old=s[s.index("        key = (theta, T, above)"):s.index("    def rates(self, T, above):")]
new='''        key = (theta, T, above)
        if key not in self.cache:
            need(T > 0, "nonpositive absolute temperature")
            # exp(-u) is bounded above by 1/(lower bound of exp(u)).
            self.cache[key] = growth(theta / T, not above)
        return self.cache[key]

    def rate(self, i, T, above):
        """A * GRID / growth, snapped outward to a multiple of 1/FINE."""
        snap = ceil_ratio if above else floor_ratio
        A = self.A[i]
        return Fraction(snap(A.numerator * GRID * FINE,
                             A.denominator * self._growth(self.theta[i], T, above)), FINE)

'''
s=s.replace(old,new).replace("def _boltzmann(self, theta, T, above):","def _growth(self, theta, T, above):")
open(p,'w').write(s)
