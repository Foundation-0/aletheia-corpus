#include "core.inc"
#include "linear.inc"
int main(){
 auto p=optimize(read_seed());
 save(p,cout);
 ofstream out("stages");lean_data(p,out);
}
