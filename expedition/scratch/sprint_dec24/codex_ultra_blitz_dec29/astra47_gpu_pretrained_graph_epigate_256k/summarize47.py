from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analysis47 import *
for k,v in evaluate().items():table(k+'.csv',v)
