from pathlib import Path
import os,signal,time
while True:
 ids={int(line.split()[0]) for line in Path('middle').read_text().splitlines() if len(line.split())==4 and 'FAIL' not in line}
 if ids.issuperset(range(1950,2503)) and ids.issuperset(range(1000)): break
 time.sleep(3)
for pid in range(2018388,2018397):
 p=Path('/proc')/str(pid)
 if p.exists() and (p/'cwd').resolve()==Path.cwd() and (p/'cmdline').read_bytes().split(b'\x00')[:3]==[b'python3',b'-IB',b'fill.py']:
  os.kill(pid,signal.SIGTERM)
print("All assigned upper and lower bands written. Stopped redundant work.")
