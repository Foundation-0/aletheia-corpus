"""Each substitution must be detected explicitly by the verifier under optimization."""
import subprocess
import sys
from pathlib import Path

fiber = [
    ("order two", "2 * d % 4 != 0", "d % 4 != 0"),
    ("largest odd", "n + 1 - n % 2", "n + 1"),
    ("rank cap", "(n + 1) ** 2", "n ** 2"),
    ("exception", "+ Fraction(1, 2 * size)", "+ 0"),
    ("short circuit", " + [size - 1]", " + []"),
    ("coset count", "32 >> r", "16 >> r"),
    ("compatibility", "if v in odd[q]", "if False"),
    ("anchor", "(v & p).bit_count() % 2", "(v & p).bit_count() % 2 == 0"),
    ("affine side", "for b in range(2)", "for b in range(1)"),
    ("missing direction", "for v in range(1, 32)", "for v in range(1, 31)"),
    ("incidence divisor", "11 // 15", "11 // 14"),
    ("light count", "6 * light", "5 * light"),
]
def test(path, cases):
    source = path.read_text()
    for label, old, new in cases:
        if source.count(old) != 1:
            raise ValueError((label, old))
        mutated = source.replace(old, new)
        cmd = [sys.executable, '-I', '-B', '-O', '-c',
               '__file__=' + repr(str(path)) + '\nexec(compile(' + repr(mutated) + ", __file__, 'exec'))"]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=25)
        reason = r.stderr.splitlines()[-1] if r.stderr else ''
        if r.returncode == 0 or not reason.startswith(('ValueError:', 'ArithmeticError:', 'RuntimeError:')):
            raise ValueError((label, r.returncode, reason))
        print(label, 'detected', reason[:120])
    print(path.name, len(cases), 'of', len(cases))
if sys.argv[1] == 'fiber':
    test(Path(sys.argv[2]).resolve(), fiber)
rows = [
    ("order", '0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 55aa', '0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff'),
    ("orthogonality", '17e8', '17e9'),
    ("normalization", '0000 550f', 'ffff 550f'),
    ("degenerate signs", '1 - 2 * ((x >> j)', '1 - 0 * ((x >> j)'),
    ("lag zero", 'k in range(1, 16)) for row in rows', 'k in range(16)) for row in rows'),
    ("drop last lag", 'k in range(1, 16)) for row in rows', 'k in range(1, 15)) for row in rows'),
    ("linear sidelobes", 'k) ** 2', 'k) ** 1'),
    ("wrong extremum", 'min(energies)', 'max(energies)'),
    ("drop ties", 'if e == energy)', 'if e == energy)[:1]'),
    ("all positive row", 'row in rows[1:]', 'row in rows'),
    ("constant peak", 'return Fraction(1)', 'return Fraction(0)'),
    ("singletons", 'if {c} in sides', 'if {c} not in sides'),
    ("wrong denominator", '6 + len(singles))\n\n\ndef check_shifts', '5 + len(singles))\n\n\ndef check_shifts'),
    ("invalid matching", 'a != b and', 'a == b and'),
    ("truncate supports", 'in combinations(range(16), 6)', 'in combinations(range(15), 6)'),
    ("cyclic for binary", '(j ^ k)', '((j + k) % 16)'),
    ("intersection", 'cols) == 2 for k', 'cols) == 3 for k'),
    ("cyclic false positive", 'cyclic += is_int_circulant_hadamard', 'cyclic += not is_int_circulant_hadamard'),
]
if sys.argv[1] == 'rows':
    test(Path(sys.argv[2]).resolve(), rows)
