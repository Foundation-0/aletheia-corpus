import sys, time
from pathlib import Path
LOG = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/poll74_long.log")
budget = float(sys.argv[1]) if len(sys.argv) > 1 else 540.0
end = time.time() + budget
while time.time() < end:
    t = LOG.read_text() if LOG.exists() else ""
    for line in t.splitlines():
        if line.startswith("RESULT="):
            print("\n".join(t.splitlines()[-3:])); print(line); sys.exit(0)
    time.sleep(10)
t = LOG.read_text() if LOG.exists() else ""
print("\n".join(t.splitlines()[-2:])); print("STILL_WAITING")
