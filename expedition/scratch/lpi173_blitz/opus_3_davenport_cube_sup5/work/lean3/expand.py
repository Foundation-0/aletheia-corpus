import re,sys
s=open(sys.argv[1]).read()
s=re.sub(r'\bV(\d)\b', lambda m: f'(v {m.group(1)}).1 (v {m.group(1)}).2.1 (v {m.group(1)}).2.2', s)
open(sys.argv[2],'w').write(s)
