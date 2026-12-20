from sympy import symbols, factor, expand, Matrix, Poly

n = symbols('n')
a = 2
b = n**2 + 2*n - 1
c = -(n+1)
det_un = expand(a**3 + b**3 + c**3 - 3*a*b*c)
print('det_un expanded:', det_un)
print('det_un factored:', factor(det_un))
den = expand((n*(n+3))**3)
print('den:', den, 'factored:', factor(den))
print('detM factored:', factor(det_un/den))
print('det_un coeffs asc:', Poly(det_un, n).all_coeffs()[::-1])
print('den coeffs asc:', Poly(den, n).all_coeffs()[::-1])
for k in [1,2,3]:
    M = Matrix([[2, k**2+2*k-1, -(k+1)],[-(k+1), 2, k**2+2*k-1],[k**2+2*k-1, -(k+1), 2]])/(k*(k+3))
    print(k, M.trace(), M.det())
