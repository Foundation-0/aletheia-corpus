import sys
R,n,h=sys.argv[1:4]
s=open(R+'/work/tmp/README.tpl').read()
def r(a,b):
    global s
    assert s.count(a)==1,a; s=s.replace(a,b)
r("- The price of a burst found by a search over short histories, and not from its formula.",
  "- The sums that Kraft's inequality needs, over all histories of up to eight places with at most two arrivals in a place.")
r("- Kraft's inequality, which turns the price of a burst into the length of a note, and the growth of that price.",
  "- The general step from the price of a burst to the length of a note, by Kraft's inequality, and the growth of that price.")
r("The Python program tests the same statements from their definitions, in whole numbers and fractions, and does not read the Lean files.",
  "The Python program starts again from the definitions, tests most of the same subjects in whole numbers and fractions, and does not read the Lean files.")
r("a single dip for the simple code, and exact","a single dip for the simple code when no line is empty, and exact")
r("@N@",n); r("@H@",h)
open(R+'/deliverable/README.md','w').write(s)
