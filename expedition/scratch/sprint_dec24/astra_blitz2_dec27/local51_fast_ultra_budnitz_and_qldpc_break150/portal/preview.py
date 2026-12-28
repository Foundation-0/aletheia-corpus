import re,sys
A=open('abstracts.txt').readlines(); H=open('titles.txt').readlines(); C=open('compact.txt').readlines()
h={int(l.split()[0]):' '.join(l.split()[2:]) for l in H}
for i in range(int(sys.argv[1]),int(sys.argv[2])+1):
 a=A[i-1].strip(); short=re.sub(r'\\(?:mathbb|textbf|mathrm|textsc|emph|texttt|mathbf|em|text|operatorname|displaystyle|rm|quad|it|left|right)\b|[$\{\}]','',a)
 print(short[:int(sys.argv[3])], '|',h.get(i,'')[:int(sys.argv[4])])
