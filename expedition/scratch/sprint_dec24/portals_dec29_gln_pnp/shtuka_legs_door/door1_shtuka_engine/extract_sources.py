"""Reconstruct the line-addressed source appendix offline from the supplied snapshots."""
from hashlib import sha1, sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CACHE = ROOT / 'astra_round2_oracle'
COMMIT = '9924a353b78b2920c20fdf585ae0e302d6206451'
CHALLENGE = '7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d'
F = 'GaussianModel/Foundations/'
V = F + 'Cube/Volumes/'
parts = [
    ('raw/mit_gln_challenge.lean', [
        (10215,10228), (10285,10298), (10329,10335), (10347,10359),
        (10387,10391), (10397,10408), (10422,10423), (10443,10448),
        (10479,10483), (10501,10503), (10528,10529), (10565,10663),
        (11768,11787), (12270,12277), (13673,13692), (13707,13711),
        (14047,14061), (14081,14111), (27608,27636), (27732,27761),
        (27835,27930), (27960,28045), (28063,28192), (28240,28314),
        (28570,28580), (28646,28689), (37222,37223), (37755,37755)]),
    ('Results/Clauses/Shtukas/Defs.lean', [(8,22),(30,51),(56,67),(104,111),(139,144),(221,230)]),
    ('GaussianModel/AllRanks/ShtukaField/Legs.lean', [(10,29),(37,48)]),
    ('GaussianModel/FormsAsCovers/FibrePowers/Shtuka/Legs.lean', [(6,13)]),
    ('GaussianModel/FormsAsCovers/MainTheorem/PiecesTheorem/Legs/Defs.lean', [(73,81)]),
    (V+'Defs.lean', [(9,56)]),
    (V+'ConvexDuality.lean', [(145,148)]),
    (V+'SwapDisplacement.lean', [(86,93),(158,175)]),
    (V+'Main.lean', [(66,73),(107,153)]),
    ('ForMathlib/CatZeroCone/Basic.lean', [(21,26)]),
    ('ForMathlib/CatZeroCone/Ultralimit.lean', [(9,15),(231,235)]),
    (F+'RiemannRoch/Main.lean', [(89,95)]),
    (F+'Orbits/WeilInequality.lean', [(16,24),(145,146)]),
    (F+'Theta/WeilInequality.lean', [(9,10)]),
    (F+'Hecke/Defs.lean', [(12,15)]),
    (F+'Hecke/WeilInequality.lean', [(9,21),(29,30)])]


def source(path):
    if path.startswith('raw/'):
        data = (ROOT / path).read_bytes()
        if sha256(data).hexdigest() != CHALLENGE:
            raise ValueError('Challenge snapshot differs')
        return data
    file = HERE / 'sources' / path
    if not file.exists():
        file = CACHE / 'sources' / path
    data = file.read_bytes()
    tree, name = path.split('/', 1)
    index = (CACHE / (tree + '.tsv')).read_text().splitlines()
    digest = sha1(b'blob %d\0' % len(data) + data).hexdigest()
    if f'{name}\t{len(data)}\t{digest}' not in index:
        raise ValueError(f'Git blob mismatch for {path}')
    return data


def main():
    out = ['# Door 1 source appendix\n\n',
           'The first file is the MIT challenge snapshot. Further excerpts come from '
           'individual gln modules checked against the local Git tree inventories. '
           'Line numbers start at 1 and include both endpoints. Source placeholders '
           'are preserved. This appendix is evidence, separate from the toy proofs.\n\n']
    for path, ranges in parts:
        data = source(path)
        title = path if path.startswith('raw/') else (
            f'[{path}](https://github.com/constantterm/gln/blob/{COMMIT}/{path})')
        out.append(f'## {title}\n\nSHA-256 `{sha256(data).hexdigest()}`\n\n')
        lines = data.decode().splitlines(keepends=True)
        for a, b in ranges:
            block = ''.join(lines[a-1:b])
            if b > len(lines) or not block.endswith('\n'):
                raise ValueError((path, a, b))
            out.append(f'### L{a}–{b}\n\n```lean\n{block}```\n\n')
    (HERE / 'SOURCE_EXTRACTS.md').write_bytes(''.join(out).encode())
    print(f'{len(parts)} sources, {sum(len(r) for _, r in parts)} verified ranges')


if __name__ == '__main__':
    main()
