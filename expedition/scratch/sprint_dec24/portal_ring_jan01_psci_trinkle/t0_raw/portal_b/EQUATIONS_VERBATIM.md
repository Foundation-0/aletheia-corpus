# Portal B verbatim objects — arXiv:2612.31314v1

Source: https://arxiv.org/html/2612.31314v1 (fetched 2027-01-01). HTML-to-text doubled some tokens (`4.511518734.51151873`); the single values below are the mathematical ones. Lean names in parentheses are from `DavetheSlayer/3d-ising-formalization-evidence` README, which identifies `Bpoly n` with `Pal_n`.

## Pressure (Eq. 1 / repo Eq. 1.1 and 6.1)

K = J/(k_B T), h = H/(k_B T), y = e^{-4K}, V = L^3.

ψ_{3D}(y,h) = lim_{V→∞} V^{-1} log Z_V(K,h)

ψ_{3D}(y,h) = log(2 cosh h) + 3K − Σ_{n≥1} Pal_n(y)/n  ξ^n

ξ = (1−y) / (4 cosh² h)

Pal_n(y) = Σ_{k=0}^{2n} a_{n,k} y^k ,   a_{n,k} ∈ ℤ

## Truncation (Eq. 3)

0 ≤ ψ^{[N]}(y,h) − ψ_{3D}(y,h) ≤ sech^{2N+2}(h) / √N ,   N ≥ 1

Repo form with w = sech² h:  0 ≤ ψ^{[N]} − ψ_{3D} ≤ w^{N+1} / √N.

Uniform in temperature, including h = 0 and the critical point. Partial sums approach from below. In the ordered phase the N^{−1/2} rate is stated to be optimal.

## Spin-reversal coordinate and differential Galois branch

t = e^{-2h} (minus-spin fugacity). Spin reversal t ↦ 1/t leaves ξ = (1−y) t / (1+t)² fixed.

u = tanh h satisfies, for h ≠ 0,

(1 − y − 4ξ) du/dξ = −2u ,    u² = 1 − 4ξ/(1−y).

The two branches meet at zero field. The nontrivial differential Galois automorphism exchanges them.

## Normalized Newton sums (Eq. 4) and moment transform (Eq. 5)

Q_V(t,y) = partition function on the periodic cube, divided by the all-plus Boltzmann weight.

G_m(y) = −(m/V) [t^m] log Q_V(t,y)
       = −(1/V) [t^m] Π_{j=0}^{m−1} Q_V(ζ_m^j t, y) ,   L > 2m.

Division by V is exact in ℤ[y] and independent of L in that range.

(1−y)^n Pal_n(y) = (1/2) C(2n, n) + Σ_{m=1}^{n} C(2n, n+m) G_m(y)

Divisibility by (1−y)^n in ℤ[y] is proved by differentiation at the independent-spin point y = 1.

## Trace formula (Eq. 6)

a_{n,k} = 1/(2n+1)  Σ_{ζ^{2n+1}=1} ζ^{−k} Pal_n(ζ) ,   0 ≤ k ≤ 2n.

Also: all of Pal_n is recoverable from the single integer Pal_n(2^{9n}).

## First three polynomials (Appendix A.3, Eq. 240), matched by `data/b_nk_n1_to_34.csv`

G_1 = −y^3
G_2 = 7 y^6 − 6 y^5
G_3 = −45 y^7 + 108 y^8 − 64 y^9

Pal_1(y) = 1 + y + y^2
Pal_2(y) = 3 + 6y + 9y^2 + 8y^3 + 7y^4
Pal_3(y) = 10 + 30y + 60y^2 + 85y^3 + 105y^4 + 84y^5 + 64y^6

CSV continues through n = 34 with exactly 2n+1 integer coefficients per row (1224 data rows). Examples:

Pal_4 = 35 + 140 y + 350 y^2 + 644 y^3 + 1001 y^4 + 1232 y^5 + 1344 y^6 + 984 y^7 + 651 y^8
Pal_5 = 126 + 630 y + 1890 y^2 + 4200 y^3 + 7770 y^4 + 12006 y^5 + 16350 y^6 + 18255 y^7 + 17925 y^8 + 12115 y^9 + 7031 y^{10}

Low-order zero-field expansion stated in the text when only G_1 and G_2 enter:

ψ_{3D}(y,0) = 3K + y^3 + 3 y^5 − (7/2) y^6 + O(y^7)

## Lee–Yang moments and spontaneous magnetization (Eq. 8)

m_n(y) = 2 ((1−y)/4)^n Pal_n(y)

These are the moments of cos²(θ/2) for the limiting arguments θ of the Lee–Yang zeros. Magnetization bound ⇒ 0 ≤ m_n(y) ≤ 1/√(n+1).

lim_{n→∞} √(π n) m_n(y) = lim_{N→∞} √(π N) [ψ^{[N]}(y,0) − ψ_{3D}(y,0)] = m_sp(y)

Above T_c, 1 + Σ_{n≥1} m_n(y) is the reduced zero-field susceptibility.

## Critical temperature (Theorem 8.1, Eqs. 202–204)

X_N(y) = 1 + Σ_{n=1}^{N} m_n(y) = 1 + 2 Σ_{n=1}^{N} ((1−y)/4)^n Pal_n(y)

y_N = largest root in (0,1) of [4^N X_N(y)]^4 = (N+1) 4^{4N}
(intro form: 1 + Σ_{n=1}^N m_n(y) = (N+1)^{1/4})

K_N = −(1/4) log y_N

lim_{N→∞} K_N = K_c
lim_{N→∞} min_{1≤n≤N} 1 / (K_n √(1 − (n+1)^{−1/2})) = k_B T_c / J

## Specific heat exponent (conditional, Eq. 211)

τ = 1 − K/K_c = (T − T_c)/T
p(τ) = ψ_{3D}(e^{−4 K_c (1−τ)}, 0)

Assume c(T,0)/k_B = (1−τ)^2 p''(τ) ∼ A_+ τ^{−α} as τ ↓ 0, with A_+ > 0, α > 0 (and the text derives α < 1 from the Lipschitz bound of 3 on the pressure in K).

Second difference:

H_N(d) = [p_N(d) − 2 p_N(2d) + p_N(3d)] / d^2 ,   0 < d < 1/3

## Density of minus spins (Eq. 7)

ρ = y^3 t exp Φ_y(ρ)

Φ_y is a sum over two-connected graphs (Mayer). The factor t makes the equation recursive. Normalized pressure f_y(t) = ψ_{3D}(y,h) − 3K − h near t = 0. The series in Eq. 1 sums to log(1+t) − f_y(t) for h > 0.

## Differential transcendence (geometric input)

Among finite sets of reversed spins in ℤ^3 with 6ℓ² boundary bonds, a cube attains the largest volume, ℓ³. The coefficient of y^{3ℓ²} t^{ℓ³} in V^{−1} log Q_V has a strictly positive thermodynamic limit. For transcendental y this growth is used to rule out any algebraic differential equation for f_y(t) over ℂ(t), at all but countably many positive temperatures. Theorem 6.8, under its analyticity hypotheses, excludes logarithmic integrals of trigonometric polynomials in any finite number of angles at fixed temperature.

Whether the isotropic zero-field pressure is D-finite in tanh K near K = 0 is stated as open (discussion §9, citing Li et al. 2026 = arXiv:2612.02396 §5.2).

## Appendix D numbers (explicitly outside the Lean formalization)

Order-34 pressure series: k_B T_c / J = 4.51151873 , α ≃ 0.11015 at δ = 0.52.
δ = 0.49 → α = 0.11107; δ = 0.55 → α = 0.10892.

Comparisons printed in Table 2:
- Ferrenberg et al. 2018 Monte Carlo: 4.51152326(10) , α = 0.11026(26)
- Hasenbusch 2021: α = 0.11006(15)
- Chang et al. 2025 conformal bootstrap: α = 0.11008708(35), converted by α = 2 − 3ν with 1/ν = 3 − Δ_ε

Specific heat at all 50 temperatures of Feng & Blöte 2010 Table III, no fit to those data. Order-34 continuation lies inside the quoted errors at 45 temperatures. Largest |c_cont/c_MC − 1| = 0.6735%.
