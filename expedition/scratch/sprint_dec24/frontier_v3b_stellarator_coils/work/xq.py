import sys
from unittest.mock import MagicMock
src=sys.argv[1]
for m in ('matplotlib','matplotlib.pyplot','matplotlib.colors','mpl_toolkits','mpl_toolkits.mplot3d','matplotlib.cm','matplotlib.ticker','matplotlib.patches','matplotlib.tri','matplotlib.collections'): sys.modules[m]=MagicMock()
sys.path.insert(0,src)
import numpy as np
try:
    from qsc import Qsc
except Exception as e: print('import',repr(e)); raise
for nm,kw in (('r2 5.1',dict(rc=[1,.155,.0102],zs=[0,.154,.0111],nfp=2,etabar=.64,order='r2',B2c=-.00322)),('r2 5.2',dict(rc=[1,.173,.0168,.00101],zs=[0,.159,.0165,.000985],nfp=2,etabar=.632,order='r2',B2c=-.158)),
  ('QH',dict(rc=[1,.17,.01804,.001409,5.877e-05],zs=[0,.1581,.01820,.001548,7.772e-05],nfp=4,etabar=1.569,order='r2',B2c=.1348)),
  ('2022QA',dict(rc=[1,-0.199449520320017,0.0239839546865877,-0.00267077266433249,0.000263369906075079,-2.28252686940861e-05,1.77481423558342e-06,-1.11886947533483e-07],zs=[0,0.153090987614971,-0.0220380957634702,0.00273207449905532,-0.000289902600946716,2.60032185367434e-05,-1.93900596618347e-06,1.07177057081779e-07],nfp=2,etabar=-.546960261227405,order='r2',B2c=-.226693190121799))):
    q=Qsc(nphi=61,**kw); print(nm,'iotaN=%.12f B20mean=%.8f B20var=%.4e d2V=%.6f minLgB=%.6f'%(q.iotaN,q.B20_mean,q.B20_variation,q.d2_volume_d_psi2,min(q.L_grad_B)))
