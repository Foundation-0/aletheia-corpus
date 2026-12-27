import sys
from pathlib import Path
def edit(path,pairs):
    p=Path(path); s=p.read_text()
    for a,b in pairs:
        if s.count(a)!=1: raise SystemExit(f"x{s.count(a)} {a[:80]!r}")
        s=s.replace(a,b)
    p.write_text(s)
edit("verify_wick_continuum_phi.py",[
('''    d: int

    def __sub__(self, o: "Surd") -> "Surd":
''','''    d: int

    def __sub__(self, o: "Surd") -> "Surd":
        require(self.d == o.d, "surds with different radicands cannot be combined")
'''),
('''    def __mul__(self, o: "Surd") -> "Surd":
''','''    def __mul__(self, o: "Surd") -> "Surd":
        require(self.d == o.d, "surds with different radicands cannot be combined")
'''),
('''    l1_quad_rows: List[Dict[str, Any]] = []
''','''    # Scale check on the cosine itself, since the closed form below would not notice a constant factor.
    require(exact_cos_2pi_frac(Fraction(0)) == 1
            and abs(exact_cos_2pi_frac(Fraction(1, 6)) - Fraction(1, 2)) < Fraction(1, 10**12),
            "cosine must give 1 at 0 and 1/2 at a sixth of a turn")
    l1_quad_rows: List[Dict[str, Any]] = []
'''),
])
edit("mutation_suite.py",[
('''phi_lo"),
]
''','''phi_lo"),
    ("N11", "cosine is scaled correctly",
     "    num = Fraction(1)\\n    den = 1\\n", "    num = Fraction(2)\\n    den = 1\\n"),
    ("N12", "1/sqrt(5) uses the radicand 5",
     "inv_sqrt5 = Surd(Fraction(0), Fraction(1, 5), 5)", "inv_sqrt5 = Surd(Fraction(0), Fraction(1, 5), 6)"),
]
'''),
('phi_lo",\n     "k_mix','phi_lo",\n     "k_mix'),
("max_workers=max(1, min(8, os.cpu_count() or 1))","max_workers=max(1, min(5, (os.cpu_count() or 1) // 3))"),
])
