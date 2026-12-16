"""Trace-one Gram SDP by spectral maximization, checked at 90 digits."""
import mpmath as mp
import scipy.linalg

mp.mp.dps = 90
for m in range(1, 7):
    for q in (1, 2, 4, 10, 100):
        r = q*q
        A = mp.matrix(m+1)
        for i in range(m+1):
            for j in range(m+1):
                if i != j:
                    A[i,j] = 2*r**abs(i-j)
        W = mp.eigsy(A, eigvals_only=True)[m]
        approx = scipy.linalg.eigvalsh(
                  [[float(t) for t in row] for row in A.tolist()])[-1]
        if abs(approx/W-1) > mp.mpf('1e-12'):
            raise ArithmeticError('spectral check')
        print(m, q, mp.nstr(W, 48))
