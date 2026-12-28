#include "core.inc"
int main(){
 init();
 auto candidate=walk(walk(walk(read_seed(),94,200000),38,90000),19,80000);
 ofstream out("test.out");dump(candidate,out);
}
