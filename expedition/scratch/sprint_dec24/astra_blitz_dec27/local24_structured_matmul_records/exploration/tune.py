from pathlib import Path
s=open("fastcore.cpp").read().replace("int id[19683]={},stamp=0;","unsigned id[19683]={},stamp=0;").replace('int i=__builtin_ctz(isolated);','int i=__builtin_ctz(isolated);').replace("A vector is stored as a base-three integer. Two short addition tables","A vector is stored as a base-three integer. Two digit blocks")
s=s.replace('#include <bits/stdc++.h>','''#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>''')
b=open('build.cpp').read().replace('lower(a,49)>49','lower(a,50)>50').replace('50 and 51','51 and 51')
s+=b
s=s.replace('int main(int argc,char **argv){','int main(int argc,char **argv){')
Path('deliverable/engine.cpp').write_text(s)
