"""Supplementary independent Cartesian checks of every census row."""
import concurrent.futures
from pathlib import Path
from runpy import run_path

check = run_path('replay/independent.py')['check']


def inspect(row):
    n,u,v,g = map(int, row.split())
    extra = g - v - 2*((v-1)//(v-u))
    if check(u,v,extra) != n:
        raise ValueError(row)
    return f'{n}\t{u}\t{v}\t{g}'


if __name__ == '__main__':
    rows = Path('replay/census.tsv').read_text().splitlines()
    print(rows[0], flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as executor:
        for result in executor.map(inspect,rows[1:]):
            print(result,flush=True)
