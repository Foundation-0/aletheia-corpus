import sys; sys.path.insert(0,'.')
import stress as s
s.configure(8)
with s.ThreadPoolExecutor(4) as p:
 print(s.campaign("../work/sim2",p))
