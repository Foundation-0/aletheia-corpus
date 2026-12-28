from pathlib import Path
a=Path('signed6.py').read_text()
b=Path('signed6b.py').read_text()
def part(s):return '\n'.join('    '+k for k in s[s.index('    args ='):s.index('    A, pi =')].splitlines())
p=a[:a.index('    args =')].replace('def build():','def build(second=False):')
p+='    if second:\n'+part(b)+'\n    else:\n'+part(a)+'\n'
p+=a[a.index('    A, pi ='):a.index("if __name__ == '__main__'")]
s=a[a.index("if __name__ == '__main__'"):]
i=s.index('    c, X, Z = build()')
z=s[i:].replace('build()', 'build(second)').replace("ROOT/'data/search_witness6.json'", "ROOT/f'data/search_witness6{suffix}.json'").replace("ROOT/'results/search_distance6.json'", "ROOT/f'results/search_distance6{suffix}.json'").replace("compare_file(result, opts.write)", "compare_file(result, opts.write, f'6660-740-25{suffix}.json')").replace("print(json.dumps(dict(n=n,", "print(json.dumps(dict(shifts=c['spec'][2:], n=n,")
p+='def check(opts, second):\n    suffix = "-b" if second else ""\n'+z+'\n\n'+s[:i]+'    check(opts, False)\n    check(opts, True)\n'
Path('twosix.py').write_text(p)
u=Path('newlean.py').read_text().replace("def certificate(entry):", "def certificate(entry, suffix=''):").replace("name = 'signed' + str(entry[\"spec\"][0])","name = 'signed' + str(entry[\"spec\"][0]) + suffix")
u=u.replace('    yield "end Twists"', """    yield from certificate(json.loads((ROOT/'data/search_witness6-b.json').read_text()), 'B')
    yield ""
    yield "end Twists" """)
Path('twolean.py').write_text(u)
exec(u.replace("ROOT = Path(__file__).resolve().parents[2]","ROOT = Path('../deliverable')").replace("ROOT/'data/search_witness6.json'", "Path('sixselected.json')").replace("ROOT/'data/search_witness6-b.json'", "Path('sixsecond.json')").replace("if __name__ == '__main__':","if False:"))
Path('two_twists.lean').write_text('\n'.join(module())+'\n')
