#include "clockgate.hpp"
#include "inputs.hpp"
#include <iostream>
int main() {
    auto input=make_head(8192,2,true,1032);
    unsigned checked=0;
    for (unsigned i=0; i<input.n; ++i) {
        const auto* p=input.clock.data()+14*i;
        clockgate::Example ex{};
        std::copy_n(p,6,ex.initial.data());
        std::copy_n(p+6,6,ex.anchor.data());
        std::copy_n(p+12,2,ex.keys.data());
        const auto a=clockgate::predict(ex,clockgate::Method::l1);
        const auto b=loxo::clock_gate(p);
        if (a.steps!=b.steps || a.label!=b.label) return 1;
        ++checked;
    }
    std::cout<<"ClockGate matching labels and steps="<<checked<<'\n';
}
