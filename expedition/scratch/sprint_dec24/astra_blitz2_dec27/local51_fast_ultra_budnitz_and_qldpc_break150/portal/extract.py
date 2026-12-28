from inspect_tex import *
import subprocess
for i,(sf,u,desc,data) in enumerate(m.rows,1):
 k=u.strip('/').split('/')[-1]
 if k in docs:continue
 pdfs=files(k)[0]
 if pdfs:
  b=subprocess.check_output(['pdftotext','-layout',str(path(pdfs[0])),'-'])
  Path(k+'.txt').write_bytes(b)
  s=' '.join(b.decode().split())
 else:
  b=sec(k)
  s=' '.join(html.unescape(re.sub('<[^>]*>',' ',b)).split())
  Path(k+'.txt').write_text(s)
 print(i,k,s[:315])
