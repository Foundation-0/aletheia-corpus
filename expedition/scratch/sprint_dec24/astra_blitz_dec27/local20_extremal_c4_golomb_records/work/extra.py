from pathlib import Path
s=Path('prior3.py').read_text()
exec(s[:s.index('for query')]+'''for query in ['"girth at least five"', '"girth-five" AND "extremal"', '"extremal" AND "girth" AND "graphs" AND "145"', '"2508.05562"', '"A006856"', '"girth" AND "maximum size" AND "graphs"']:
'''+s[s.index(' for page'):])
