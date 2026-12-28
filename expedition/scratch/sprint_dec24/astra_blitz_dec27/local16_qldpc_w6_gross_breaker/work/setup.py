from pathlib import Path
import json,re
D=Path('deliverable')
f=D/'data/patterns.json'
s=json.loads(f.read_bytes())
for tag,spec in json.loads(Path('work/cuts.json').read_bytes()).items():
 s[tag]=spec
 name=tag+'.json'
 (D/'data/codes'/name).write_bytes((Path('work')/name).read_bytes())
f.write_text('{\n'+',\n'.join(json.dumps(tag)+': '+json.dumps(spec)for tag,spec in sorted(s.items()))+'\n}\n')
o=Path('work/old')
l=(o/'lean/Frontier.lean').read_text().split('#print axioms')[0]
names=re.findall('^theorem (\\w+)',l,re.M)
l+=''.join('#print axioms '+n+'\n'for n in names)
l+='''
-- Positive reduced fractions represent the equality of two rational numbers.
def score (n k d num den : Nat) : Prop :=
  n > 0 ∧ den > 0 ∧ Nat.gcd num den = 1 ∧ k * d^2 * den = num * n

instance (n k d num den : Nat) : Decidable (score n k d num den) := by
  unfold score
  infer_instance

-- BEGIN DATA
'''
(D/'lean/Frontier.lean').write_text(l)
e=(o/'src/emit.py').read_text().replace('import json','import json\nfrom fractions import Fraction')
e=e.replace('    goals = {','''    if a["dx"] != d or a["dz"] != d:
        raise ValueError("sector mismatch")
    ratio = Fraction(k*d*d, n)
    goals = {
        "ratio": f"score {n} {k} {d} {ratio.numerator} {ratio.denominator}",''')
e=e.replace('if __name__ == "__main__":','''def measures(obj):
    def rank(rows):
        basis = {}
        for r in rows:
            v = int(mask(r), 16)
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if v:
                basis[v.bit_length()] = v
        return len(basis)
    x, z = [obj["checks"][t] for t in "XZ"]
    def degree(rr):
        return max(sum(j in row for row in rr) for j in range(obj["n"]))
    return dict(ranks=[rank(x), rank(z)], cols=[degree(x), degree(z)], degree=degree(x+z))


if __name__ == "__main__":''')
e='\n'.join(i for i in e.splitlines() if '    stats = {(' not in i)+'\n'
e=e.replace('stats[obj["n"],obj["k"]]','measures(obj)')
(D/'src/emit.py').write_text(e)
