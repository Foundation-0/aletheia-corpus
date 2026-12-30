from search import *
for slug in '24-2-6 30-4-6 34-2-7 43-3-7 44-4-7 48-4-7 54-6-7 58-8-7 80-12-7 80-16-6 90-20-6-b 96-6-7 100-20-7 100-22-6 110-10-7 111-25-6 112-28-6'.split():
 try:scan(slug,cap=2,tot=400)
 except FileNotFoundError as e:print(e)
