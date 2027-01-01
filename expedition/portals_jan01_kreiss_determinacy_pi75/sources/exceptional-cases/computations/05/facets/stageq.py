import numpy as np,sys,subprocess
for path in sys.argv[1:]:
 x=np.load(path)
 assert len(x) and x.dtype==np.uint16 and x.shape[1]==21
 with open(path+'.pr','wb') as f:
  o=subprocess.run(['./quick'],input=x.tobytes(),stdout=f,check=True)
