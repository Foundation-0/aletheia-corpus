"""Exact rational AC power-flow and Kuramoto models on IEEE test topologies.

Standard library only and zero-float: every quantity is a fractions.Fraction
built from the decimal strings in data/ieee_cases.json.

Operating points
  Bus phasors use the rational half-angle map u(tau) = ((1 - tau^2) + 2 i tau) / (1 + tau^2),
  which lies exactly on the unit circle. tau_i = VA_i * 355 / 40680 is a rational
  proxy for tan(VA_i / 2) (VA in degrees, pi ~ 355/113), so the base phasor angles
  sit within 1% of the published solved angles.

Power flow (rectangular coordinates, slack bus fixed)
  V_i(t) = (1 - t) VM_i u_i for PQ buses, VM_i u_i otherwise.
  Unknowns (e_i, f_i) for every non-slack bus; equations P_i for every non-slack
  bus, Q_i for PQ buses, |V_i|^2 for PV buses. J(t) is the exact Jacobian.

Kuramoto / swing energy Hessian (lossless reduction)
  K_ij = VM_i VM_j |B_ij|, theta_i(s) = 2 arctan(s tau_i), and
  H(s) = weighted Laplacian with w_ij = K_ij cos(theta_i - theta_j), grounded at
  the slack bus. Every s gives an exact equilibrium for the injections
  P_i = sum_j K_ij sin(theta_i - theta_j).
"""
from fractions import Fraction
import json

PI_355_113_HALF_DEG = Fraction(355, 113 * 360)


def load_cases(path):
    with open(path) as fh:
        return json.load(fh)


def F(s):
    return Fraction(s)


class Case:
    def __init__(self, data, drop=None):
        """drop: optional index into data['branch'] removed for an N-1 contingency."""
        self.drop = drop
        self.base = F(data["baseMVA"])
        buses = data["bus"]
        self.ids = [int(b[0]) for b in buses]
        self.pos = {bid: k for k, bid in enumerate(self.ids)}
        self.n = len(buses)
        self.btype = [int(b[1]) for b in buses]
        self.gs = [F(b[4]) / self.base for b in buses]
        self.bs = [F(b[5]) / self.base for b in buses]
        self.vm = [F(b[6]) for b in buses]
        self.va = [F(b[7]) for b in buses]
        self.tau = [v * PI_355_113_HALF_DEG for v in self.va]
        self.slack = self.btype.index(3)
        n = self.n
        G = [[Fraction(0)] * n for _ in range(n)]
        B = [[Fraction(0)] * n for _ in range(n)]
        self.branches = []
        for kb, br in enumerate(data["branch"]):
            if kb == drop:
                continue
            f, t = self.pos[int(br[0])], self.pos[int(br[1])]
            r, x, bc = F(br[2]), F(br[3]), F(br[4])
            tap = F(br[5]) if F(br[5]) != 0 else Fraction(1)
            if F(br[6]) != 0 or int(br[7]) != 1:
                raise ValueError("phase shifters / out-of-service branches not supported")
            den = r * r + x * x
            gser, bser = r / den, -x / den  # y_s = 1/(r + jx)
            # MATPOWER branch model with real tap, no shift
            G[f][f] += gser / (tap * tap)
            B[f][f] += (bser + bc / 2) / (tap * tap)
            G[t][t] += gser
            B[t][t] += bser + bc / 2
            G[f][t] -= gser / tap
            B[f][t] -= bser / tap
            G[t][f] -= gser / tap
            B[t][f] -= bser / tap
            self.branches.append((f, t))
        for i in range(n):
            G[i][i] += self.gs[i]
            B[i][i] += self.bs[i]
        self.G, self.B = G, B

    # ---------------- phasors ----------------
    @staticmethod
    def unit(tau):
        d = 1 + tau * tau
        return ((1 - tau * tau) / d, 2 * tau / d)

    def voltages_pf(self, t):
        e, f = [], []
        for i in range(self.n):
            c, s = self.unit(self.tau[i])
            mag = self.vm[i] * ((1 - t) if self.btype[i] == 1 else 1)
            e.append(mag * c)
            f.append(mag * s)
        return e, f

    # ---------------- power-flow Jacobian ----------------
    def pf_jacobian(self, t):
        G, B = self.G, self.B
        n = self.n
        e, f = self.voltages_pf(Fraction(t))
        a = [sum(G[i][k] * e[k] - B[i][k] * f[k] for k in range(n)) for i in range(n)]
        b = [sum(G[i][k] * f[k] + B[i][k] * e[k] for k in range(n)) for i in range(n)]
        nons = [i for i in range(n) if i != self.slack]
        cols = []
        for k in nons:
            cols.append(("e", k))
            cols.append(("f", k))
        rows = []
        for i in nons:
            # P_i row
            r = []
            for kind, k in cols:
                d = 1 if i == k else 0
                if kind == "e":
                    r.append(e[i] * G[i][k] + f[i] * B[i][k] + d * a[i])
                else:
                    r.append(-e[i] * B[i][k] + f[i] * G[i][k] + d * b[i])
            rows.append(r)
            r = []
            if self.btype[i] == 2:  # PV: |V_i|^2 row
                for kind, k in cols:
                    if k != i:
                        r.append(Fraction(0))
                    else:
                        r.append(2 * e[i] if kind == "e" else 2 * f[i])
            else:  # PQ: Q_i row
                for kind, k in cols:
                    d = 1 if i == k else 0
                    if kind == "e":
                        r.append(f[i] * G[i][k] - e[i] * B[i][k] - d * b[i])
                    else:
                        r.append(-f[i] * B[i][k] - e[i] * G[i][k] + d * a[i])
            rows.append(r)
        return rows

    # ---------------- Kuramoto Hessian ----------------
    def couplings(self):
        K = {}
        for i in range(self.n):
            for j in range(i + 1, self.n):
                if self.B[i][j] != 0:
                    K[(i, j)] = self.vm[i] * self.vm[j] * abs(self.B[i][j])
        return K

    def kuramoto_weights(self, s):
        s = Fraction(s)
        u = [self.unit(s * tau) for tau in self.tau]
        W = {}
        for (i, j), k in self.couplings().items():
            cos_ij = u[i][0] * u[j][0] + u[i][1] * u[j][1]
            W[(i, j)] = k * cos_ij
        return W

    def kuramoto_hessian(self, s, grounded=True):
        n = self.n
        L = [[Fraction(0)] * n for _ in range(n)]
        for (i, j), w in self.kuramoto_weights(s).items():
            L[i][j] -= w
            L[j][i] -= w
            L[i][i] += w
            L[j][j] += w
        if not grounded:
            return L
        keep = [i for i in range(n) if i != self.slack]
        return [[L[i][j] for j in keep] for i in keep]

    def kron_partition(self):
        """Indices (into the grounded Hessian) of retained generator buses and
        eliminated load buses."""
        keep = [i for i in range(self.n) if i != self.slack]
        gens = [k for k, i in enumerate(keep) if self.btype[i] != 1]
        loads = [k for k, i in enumerate(keep) if self.btype[i] == 1]
        return gens, loads


def submatrix(M, rows, cols):
    return [[M[i][j] for j in cols] for i in rows]


def kron_reduce(M, keep, elim):
    """Exact Schur complement M/M[elim, elim] onto the keep block."""
    A = submatrix(M, keep, keep)
    Bm = submatrix(M, keep, elim)
    C = submatrix(M, elim, keep)
    D = submatrix(M, elim, elim)
    X = solve_exact(D, C)
    return [[A[i][j] - sum(Bm[i][k] * X[k][j] for k in range(len(elim))) for j in range(len(keep))]
            for i in range(len(keep))]


def solve_exact(D, C):
    """X = D^{-1} C over Q (Gauss-Jordan with nonzero pivot)."""
    n = len(D)
    m = len(C[0]) if C else 0
    a = [list(map(Fraction, D[i])) + list(map(Fraction, C[i])) for i in range(n)]
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] != 0), None)
        if p is None:
            raise ZeroDivisionError("singular elimination block")
        a[k], a[p] = a[p], a[k]
        piv = a[k][k]
        a[k] = [x / piv for x in a[k]]
        for i in range(n):
            if i != k and a[i][k] != 0:
                fct = a[i][k]
                ak = a[k]
                a[i] = [x - fct * y for x, y in zip(a[i], ak)]
    return [row[n:n + m] for row in a]


def round_binary64(x):
    """Exact round-to-nearest-even of Fraction x to the binary64 grid (finite range)."""
    x = Fraction(x)
    if x == 0:
        return Fraction(0)
    neg = x < 0
    q = -x if neg else x
    # find e with 2^e <= q < 2^(e+1)
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if Fraction(2) ** e > q:
        e -= 1
    elif Fraction(2) ** (e + 1) <= q:
        e += 1
    if e > 1023:
        raise OverflowError("beyond binary64 range")
    ulp_e = max(e, -1022) - 52
    scaled = q / Fraction(2) ** ulp_e
    fl = scaled.numerator // scaled.denominator
    rem = scaled - fl
    if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and fl % 2 == 1):
        fl += 1
    r = Fraction(fl) * Fraction(2) ** ulp_e
    return -r if neg else r


def round_matrix(M):
    return [[round_binary64(x) for x in row] for row in M]
