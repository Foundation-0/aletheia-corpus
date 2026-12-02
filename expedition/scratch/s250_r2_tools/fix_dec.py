import re, sys
pat = re.compile(r'^(?P<ind>[ \t]*)have hdec : Decidable \((?P<p>.*)\) := inferInstance\n(?P=ind)rcases hdec with (?P<pat>.*)$', re.M)
for path in sys.argv[1:]:
    s = open(path).read()
    new, n = pat.subn(lambda m: f"{m['ind']}rcases Decidable.em ({m['p']}) with {m['pat']}", s)
    open(path, 'w').write(new)
    print(path, n, 'hdec left:', new.count('hdec'))
