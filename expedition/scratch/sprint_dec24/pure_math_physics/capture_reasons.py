#!/usr/bin/env python3
"""Capture actual rejection messages for each planned mutation row."""
import shutil, subprocess, sys, os
from pathlib import Path

BUNDLE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17")
WORK = Path("/dev/shm/capture_work")

ROWS = [
    ("cyclotomic constant", "ring",
     ("table[i - 2] - table[i - 4]", "table[i - 2] + table[i - 4]"),
     ("coefficients[k - 4] -= coefficients[k]", "coefficients[k - 4] += coefficients[k]")),
    ("root product without conjugation", "ring",
     ("Z[(a - b) % 12]", "Z[(a + b) % 12]"),
     ("multiply(a, conjugate(b)) for b in ROOTS", "multiply(a, b) for b in ROOTS")),
    ("increase norm target", "control",
     ("if norm == order:", "if norm == order + 1:"),
     ("if magnitude == (2 * size + 1, 0, 0, 0):", "if magnitude == (2 * size + 2, 0, 0, 0):")),
    ("reverse unit in quotient norm", "control",
     ("norm += 2 * (s + sum(Z[-i] for i in symbols)) + 1", "norm += -2 * (s + sum(Z[-i] for i in symbols)) + 1"),
     ("doubled = (2 * s0 + 1,", "doubled = (2 * s0 - 1,")),
    ("drop singleton symbols from tail generation", "control",
     ("alphabet = tuple(i for i, count in enumerate(remaining) if count)",
      "alphabet = tuple(i for i, count in enumerate(remaining) if count > 1)"),
     ("tail = [i for i, count in enumerate(counts) for _ in range(count - (i == anchor))]",
      "tail = [i for i, count in enumerate(counts) if count > 1 for _ in range(count - (i == anchor))]")),
    ("omit the identity automorphism", "control",
     ("if all(alpha[alpha[i]] == i for i in idx):",
      "if alpha != tuple(idx) and all(alpha[alpha[i]] == i for i in idx):"),
     ("if any(f[f[i]] != i for i in range(k)):", "if f == tuple(range(k)) or any(f[f[i]] != i for i in range(k)):")),
    ("omit the zero twist", "control",
     ("if alpha[i] == i)))", "if i and alpha[i] == i)))"),
     ("if i == v)))", "if i and i == v)))")),
    ("omit the cross twist", "cross",
     ("r[add[j][h]] + rc[neg[alpha[j]]]", "r[j] + rc[neg[alpha[j]]]"),
     ("s[inverse[add[action[j]][twist]]]", "s[inverse[action[j]]]")),
    ("omit cross conjugation", "cross",
     ("+ rc[neg[alpha[j]]]", "+ r[neg[alpha[j]]]"),
     ("plus(t, conjugate(s[inverse[add[action[j]][twist]]]))",
      "plus(t, s[inverse[add[action[j]][twist]]])")),
    ("omit the first nonzero autocorrelation lag", "keys",
     ("range(1, len(neg)) if i <= neg[i]", "range(2, len(neg)) if i <= neg[i]"),
     ("return out\n\n\ndef correlation", "return out[1:]\n\n\ndef correlation")),
    ("reverse complement constant", "keys",
     ("tuple(-1 - v for v in key)", "tuple(1 - v for v in key)"),
     ("tuple((-1 - a, -b, -c, -d)", "tuple((1 - a, -b, -c, -d)")),
    ("omit the elementary abelian half", "scope",
     ("CASES = ((3,), (7,), (8,), (4, 2), (2, 2, 2))", "CASES = ((3,), (7,), (8,), (4, 2))"),
     ("TYPES = [(3,), (7,), (8,), (4, 2), (2, 2, 2)]", "TYPES = [(3,), (7,), (8,), (4, 2)]")),
    ("invert the coset acceptance value", "control",
     ("if all(v == -1 for v in cross_values(r, rc, alpha, h, add, neg)):",
      "if all(v == 1 for v in cross_values(r, rc, alpha, h, add, neg)):"),
     (".count(MINUS_ONE) == size:", ".count(ONE) == size:")),
    ("corrupt the witness matrix construction", "control",
     ("((0,) * 7,) + tuple((0,) + tuple(c[table[x][inv[y]]]",
      "((0,) * 7,) + tuple((0,) + tuple(c[table[x][y]]]"),
     ("multiply_extension(add, action, twist, x, j) == row",
      "multiply_extension(add, action, twist, x, j) != row")),
    ("omit the group multiplication twist", "cross",
     ("z = add[z][h]", "z = z + 0"),
     ("add[result][twist] + size", "result + size")),
    ("omit the zero cross lag", "cross",
     ("rc[neg[alpha[j]]] for j in range(len(add))", "rc[neg[alpha[j]]] for j in range(1, len(add))"),
     ("for j, t in enumerate(s))", "for j, t in list(enumerate(s))[1:])")),
    ("corrupt the automorphism construction", "control",
     ("y = add[y][row[a]]", "y = add[y][row[0]]"),
     ("f[addition[x][y]] == addition[f[x]][f[y]]", "f[addition[x][y]] != addition[f[x]][f[y]]")),
    ("keep only the first autocorrelation lag", "search",
     ("for shift in shifts)", "for shift in shifts[:1])"),
     ("for lag in translated:", "for lag in translated[:1]:")),
    ("invert the isomorphism test", "search",
     ("mapping[left[x][y]] == right[mapping[x]][mapping[y]]",
      "mapping[left[x][y]] != right[mapping[x]][mapping[y]]"),
     ("colors_a[x] != colors_b[y]", "colors_a[x] == colors_b[y]")),
]

ENGINES = ("verify_butson_nonabelian.py", "independent_oracle.py")

if WORK.exists():
    shutil.rmtree(WORK)
shutil.copytree(BUNDLE, WORK)

env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
for label, topic, p_change, o_change in ROWS:
    for engine, (old, new) in zip(ENGINES, (p_change, o_change)):
        path = WORK / engine
        source = (BUNDLE / engine).read_text()
        assert source.count(old) == 1, (label, engine, old)
        path.write_text(source.replace(old, new, 1))
        run = subprocess.run([sys.executable, "-I", "-B", str(path), "--root", str(WORK),
                              "--math", topic], capture_output=True, env=env, timeout=120)
        out = run.stdout.decode().strip()
        err = run.stderr.decode().strip()
        print(f"{label} | {engine} | rc={run.returncode} | out={out!r} | err={err!r}")
        path.write_text(source)
shutil.rmtree(WORK)
