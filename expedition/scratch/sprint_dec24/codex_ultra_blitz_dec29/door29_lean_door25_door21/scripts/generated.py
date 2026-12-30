"""Verify a generated section by default. Use --write to replace that section."""
import re
import sys
from pathlib import Path

project = Path(__file__).resolve().parents[1] / 'lean_project'

def section(module, name, text):
    file = project / (module.replace('.', '/') + '.lean')
    start = '/-! ## ' + name + ' -/\n\n'
    end = '\n\n/- End ' + name + ' -/'
    previous = file.read_text()
    head, rest = previous.split(start)
    body, tail = rest.split(end)
    value = re.sub(r'^import \S+\n', '', text, flags=re.M).strip()
    if body == value:
        print(module, name, 'identical')
    elif '--write' in sys.argv:
        file.write_text(head + start + value + end + tail)
        print(module, name, 'updated')
    else:
        raise ValueError(f'{module} {name} disagrees with its source')
