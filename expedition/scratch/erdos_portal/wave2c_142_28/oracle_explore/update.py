from pathlib import Path
s=Path('normal_oracle.py').read_text().split("def representatives")[0]
s=s.replace("from functools import reduce","from functools import cache, reduce").replace("from itertools import combinations","from itertools import combinations, permutations")
s=s.replace("def cover(","def covers(").replace("return []","yield []\n            return").replace("answer = search(live & compatible[i], rest)\n            if answer is not None:\n                return [labels[i]] + answer","for answer in search(live & compatible[i], rest):\n                yield [labels[i]] + answer")
s=s.replace("return None","return").replace("        return\n\n    primary","\n    primary")
Path("v2.py").write_text(s)
