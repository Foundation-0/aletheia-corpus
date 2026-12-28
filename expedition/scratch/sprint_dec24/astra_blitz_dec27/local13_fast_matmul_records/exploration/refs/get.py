import re,sys,subprocess
for line in open('additions.md'):
 m=re.search(r'`(\d+x\d+x\d+)`.*?\(\.\./(schemes/.*?json)\)',line)
 if m and m[1] in sys.argv:
  subprocess.run(['curl','-fsSL','https://raw.githubusercontent.com/dronperminov/FastMatrixMultiplication/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/'+m[2],'-o',m[1]+'.json'])
