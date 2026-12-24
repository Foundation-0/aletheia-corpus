# Sharaf al-Dīn al-Ṭūsī · two positive cubic equations · 2026-12-11
Foundation-0/bayt-al-hikma · feat/astra-w2b-classical-operator · 847ac6f292d167b40bfe8247defbaaedda2e80b8 · local only, no push or PR.
SOP-9 checked 20 remote heads with ancestry against fe53f83 and 6 open PRs (#10/19/23/27/28/29). Prior cusp and samples, no full classification. Work in studies/sharaf-cubics.
Stage A uses positive rational coefficients cleared to A z³+C=Bz, reciprocal z=1/x and A↔C for A x³+C=B x². Threshold 27AC² vs capacity 4B³, split 3C/(2B).
ZeroName encodes nested rational intervals with overlapping polynomial images. LeftOf detects strict separation. No external ℝ library. Linear peak 3m²=a, square peak 3m=2b.
```lean
theorem linear_gap (x m t : Nat) (h : Apart x m t) :
    cube x + 2*cube m = 3*m*m*x + t*t*(x+2*m)
theorem square_gap (x u t : Nat) (h : Apart x (2*u) t) :
    cube x + 4*cube u = 3*u*x*x + t*t*(x+u)
theorem linear_peak (q v : Nat) (hb : 0 < q+v) :
    27*q*v*v ≤ capacity (q+v) ∧ (27*q*v*v = capacity (q+v) ↔ 3*q = q+v)
theorem positive_root_iff (A B C : Nat) (hb : 0 < B) (hc : 0 < C) :
    Nonempty (ZeroName A B C) ↔ threshold A C ≤ capacity B
theorem two_roots_iff (A B C : Nat) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    (∃ r s : ZeroName A B C, LeftOf r s) ↔ threshold A C < capacity B
theorem no_three {A B C : Nat} (ha : 0 < A) (r s t : ZeroName A B C)
    (h : LeftOf r s) (g : LeftOf s t) : False
theorem square_criterion (A B C : Nat) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    (Nonempty (ZeroName C B A) ↔ 27*C*A*A ≤ 4*cube B) ∧
    ((∃ r s : ZeroName C B A, LeftOf r s) ↔ 27*C*A*A < 4*cube B)
theorem isolation {A B C l w d : Nat} (h : Cross A B C l w d) (n : Nat) :
    Cross A B C (lower A B C l w d n) w (grid d n)
theorem square_isolation {A B C l w d : Nat} (h : Cross C B A l w d) (n : Nat) :
    SquareCross A B C (lower C B A l w d n) w (grid d n)
```
Lean 4.36.0 Pure Init · 81 authored, 91 public theorem declarations including generated lemmas, all [] · 99 top-level Prop binders, 0 unused after β/ζ · leanchecker --fresh -v SharafCubics RC=0.
CUDA_VISIBLE_DEVICES="" · flock -w 900 /tmp/astra_lean_pool.lock · final check capped at 1250 MiB. An initial leanchecker --help checked the search path, reached ~5 GiB RSS and was stopped.
Independent Fraction Sturm oracle 3× python3 -I -B (+ -O / -W error), identical bytes, 1080 cases, 11552 refinements, 11/11 mutants killed, 0 bare asserts or float literals.
Law 4 N0 prior mathematics, N1 repository formalization ceiling. Arabic record metadata only (1,721 bytes), SHA-256 f766d65830fb34f02940bc50313d9287ea56d4385c5e05f29237a124e9f507db.
Law 5 Stage B EXACT_SCALAR on positive Q. continuum d02c95b cubic_bregman_div uses G=(x−m)²(x+2m) unchanged, 3D=ΣG. 15876 pairs, 3 vectors, 4 domain rejections.
NO_TRANSFER of full root decision/isolation to inspected LDL inertia or affine recurrence. Square gap at b=3,m=2,x=1 is 2 vs G=5.
SHA-256 SharafCubics.lean 67ed31b060e57cb79531f14d2727c1fe62858fc3955aaa068ca168b924ae9cc4 · Audit.lean 46d19b3a8202178ba5a4c9fcc24b379e5476a55f990983449298410ecf5fe0bf
SHA-256 oracle.py 1e18dac77c315d774a90136988d828542052a38d526bb4e3107d18ca481bfac0 · output c0dbaf14b83c1fb6a1bdebb5e72361f2344111557744250f540b5b13be8cc227
SHA-256 check_transfer.py 589d85331dda62bb912d8f341caeea63f05fb18f82f2421c67ddaa992f8c388b · target 7698973b4c294c2fcb2eca28d583b010863d630d270774ceddcf8a48639b0755
