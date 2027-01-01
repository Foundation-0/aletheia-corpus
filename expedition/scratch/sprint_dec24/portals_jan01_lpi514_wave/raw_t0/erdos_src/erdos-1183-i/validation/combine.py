#!/usr/bin/env python3
"""Generate Erdos1183i.lean in a separate directory using only the release sources.

Usage: python3 validation/combine.py /path/to/Erdos1183i.lean
The 1,437 modules are included in dependency order with only Mathlib imports.
A short list of explicit qualifications prevents a name visible only after
combining the files from hiding an earlier lemma. No statement is changed.
Anonymous sections isolate open commands.
The independent statement review is appended as a final section.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
BANNER = """/-
Erdős–Ulam problem 1183(i)  ·  Jacob Budnitz  ·  1 January 2027
Compute sponsored by Luminal

The answer is Θ(n). A single infinite word colouring every subset by its
size works simultaneously in all dimensions. Search forward for
"theorem one_rank_colouring" or "theorem erdos_1183.parts.i". The last
section independently states the literal result with union and intersection.
The only imports are from Mathlib.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Check from a Mathlib project with the indicated versions using
  lake env lean -j2 Erdos1183i.lean

This file is an alternative to the modular build. Do not import both.
Section headers identify the original files. The generator makes a few
names fully qualified where multiple files define a lemma with the same
short name. It leaves the theorem statements intact. See the guide
for the argument, references, author contributions and use of AI.
-/
"""
IMPORT = re.compile(r'^\s*import\s+(\S+)\s*$')

# Each tuple specifies the exact source phrase, its unambiguous spelling
# and the required number of replacements. Refuse a changed input.
QUALIFY = {
    'Erdos1183.CapReserve': [
        ('(valid _).positive','(_root_.Erdos1183.Growth.valid _).positive',1)],
    'Erdos1183.CapActual': [
        ('(valid (group i)).u_', '(_root_.Erdos1183.Growth.valid (group i)).u_',2)],
    'Erdos1183.CleanBoardFresh': [
        ('outside (group a.i) (a.event.moves x)', '_root_.Erdos1183.Near.outside (group a.i) (a.event.moves x)', 1)],
    'Erdos1183.GiantCrossing': [
        ('(above hs)', '(_root_.Erdos1183.Terminal.Giant.Threshold.above hs)', 2),
        ('(below hs)', '(_root_.Erdos1183.Terminal.Giant.Threshold.below hs)', 1)],
    'Erdos1183.TerminalTariffTrip': [
        ('(frame : Frame ι l W)', '(frame : _root_.Erdos1183.Angle.Frame ι l W)', 1)],
    'Erdos1183.TerminalLocalTariff': [
        ('(frame : Frame ι l W)', '(frame : _root_.Erdos1183.Angle.Frame ι l W)', 1)],
    'Erdos1183.CleanZExecute': [
        ('charge J', '_root_.Erdos1183.Near.Schedule.Levy.charge J', 4)],
}

def combine():
    imports = {}
    bodies = {}
    visiting = set()
    def add(mod):
        if mod in bodies:
            return
        if mod in visiting:
            raise ValueError('import cycle: '+mod)
        if not re.fullmatch(r'(?:Erdos1183\.[A-Za-z0-9_]+|validation\.StatementReview)',mod):
            raise ValueError('unexpected module '+mod)
        visiting.add(mod)
        rel = mod.replace('.','/')+'.lean'
        lines = (ROOT/rel).read_text(encoding='utf-8').splitlines(keepends=True)
        body = []
        for line in lines:
            found = IMPORT.match(line)
            if not found:
                body.append(line)
                continue
            dep = found.group(1)
            if dep.startswith('Mathlib.'):
                imports[dep] = None
            else:
                add(dep)
        visiting.remove(mod)
        if not body[-1].endswith('\n'):
            body.append('\n')
        text = ''.join(body)
        for old,new,n in QUALIFY.get(mod,()):
            if text.count(old) != n:
                raise ValueError('unexpected occurrence count: '+mod+' '+old)
            text = text.replace(old,new)
        bodies[mod] = f'\n/- ==== {rel} ==== -/\nsection\n' + text + '\nend\n'
    add('Erdos1183.Universal')
    add('validation.StatementReview')
    if len(bodies) != 1438 or len(imports) != 88:
        raise ValueError(f'Unexpected input counts {len(bodies)}, {len(imports)}')
    return BANNER + ''.join('import '+dep+'\n' for dep in imports) + ''.join(bodies.values())

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dest',type=Path)
    args = parser.parse_args()
    data = combine().encode('utf-8')
    with args.dest.open('xb') as out:
        out.write(data)
    print(f'{args.dest.name} {len(data)} bytes SHA256 {sha256(data).hexdigest()}')
