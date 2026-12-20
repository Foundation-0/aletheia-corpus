import sys,subprocess,os,re,html
for k in sys.argv[1:]:
 if not os.path.exists(k+'.html'):
  u='https://www.erdosproblems.com/'+k if k.isdigit() else 'https://www.erdosproblems.com/forum/thread/'+k[1:]
  subprocess.run(['curl','-fsSL',u,'-o',k+'.html'])
 if os.path.exists(k+'.html'):
  s=re.sub(r'<(style|script)[^>]*>.*?</\1>','',open(k+'.html').read(),flags=re.S)
  print(k,' '.join(html.unescape(re.sub('<[^>]*>',' ',s)).split())[:int(os.getenv('LEN','5500'))])
