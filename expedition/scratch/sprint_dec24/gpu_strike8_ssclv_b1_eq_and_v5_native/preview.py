import sys
sys.path.insert(0,"deliverable/src")
import replay
for name in sys.argv[1:]:
 if name in ("hybrid","dense"):replay.quant(name)
 else:getattr(replay,name)()
print(replay.boards)
