import sys
sys.argv+=['--counts']
exec(open("build.py").read().replace("if '--counts' in sys.argv:sys.exit()", "if '--counts' in sys.argv:pass").split("children=")[0])
from collections import Counter
print('Remaining',Counter(priority[m] for m in deps if m not in available))
print(*(m for m in deps if m not in available and priority[m]<2),sep='\n')
