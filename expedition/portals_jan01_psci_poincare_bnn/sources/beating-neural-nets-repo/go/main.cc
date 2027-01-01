#include "solution.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <cctype>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>

namespace session19 {
using namespace go19;
const std::string letters = "ABCDEFGHJKLMNOPQRST";
std::string vertex(int p) {
  int i = go19::index(p);
  return p ? letters.substr(i%19,1)+std::to_string(19-i/19) : "pass";
}
int parse(const std::string& v) {
  if (v=="pass" || v=="PASS") return 0;
  if (v.size()<2) throw std::runtime_error("vertex");
  size_t x=letters.find(std::toupper(v[0]));
  int y=std::stoi(v.substr(1));
  if (x>=19 || y>19 || y<1) throw std::runtime_error("vertex");
  return point(int(x)+19*(19-y));
}
int run(int argc,char** argv) {
  int games=0,budget=3072,mask=0;
  uint64_t seed=1;
  std::string file;
  for (int i=1; i<argc; i+=2) {
    if (i+1>=argc) throw std::runtime_error("missing value");
    std::string arg=argv[i], val=argv[i+1];
    if (arg=="--policy") file=val;
    else if (arg=="--visits") budget=std::stoi(val);
    else if (arg=="--seed") seed=std::stoull(val);
    else if (arg=="--ablate") mask=std::stoi(val);
    else if (arg=="--selfplay") games=std::stoi(val);
    else throw std::runtime_error("bad argument");
  }
  learner::Model model;
  if (!file.empty()) {
    std::ifstream in(file,std::ios::binary);
    if (!in) throw std::runtime_error("load");
    model.load(in);
  }
  if (mask) model.ablate(mask);
  learner::Player player(model,seed);
  Board b;
  History h{};
  long long simulations=0,steps=0;
  double cpu=0, maximum=0;
  std::mt19937_64 rng(mix(seed+81741323));
  auto reset=[&](){ b=Board(); h={}; player.clear(); };
  auto play=[&](int p){
    if (!b.legal(p,h)) throw std::runtime_error("illegal "+vertex(p));
    b.play(p,h); player.advance(p);
  };
  auto choose=[&](bool self, std::ostream& os=std::cout){
    task::Counts out{};
    std::clock_t start=std::clock();
    int fresh=player.search(b,h,budget,out);
    double t=double(std::clock()-start)/CLOCKS_PER_SEC;
    maximum=std::max(maximum,t);cpu+=t;
    if(fresh<0 || fresh>budget) throw std::runtime_error("budget");
    ++steps;simulations+=fresh;
    int best=-1;
    double mass=0;
    std::array<double,extent> prob{};
    for (int p=0; p<extent; ++p) {
      if(out[p]<0 || (out[p] && !b.legal(p,h)))
        throw std::runtime_error("illegal root count "+std::to_string(p)+" at "+std::to_string(b.ply));
      if(!out[p])continue;
      if(best<0 || out[p]>out[best])best=p;
      if(self)mass+=(prob[p]=std::pow(out[p],b.ply<30?1.:2.5));
    }
    if(best<0) throw std::runtime_error("empty root");
    if(self){
      double target=std::generate_canonical<double,53>(rng)*mass;
      for(int p=0; p<extent; ++p)
        if((target-=prob[p])<0){best=p;break;}
      os<<go19::index(best);
      for(int p=0;p<extent;++p) if(out[p])
        os<<' '<<go19::index(p)<<':'<<out[p];
      if (&os==&std::cout)os<<'\n';
    }
    play(best);
    return best;
  };
  if(games){
    for(int i=0;i<games;++i){
      reset();
      std::cout<<"game "<<seed+i<<" 7.5\n";
      while(!b.done()&&b.ply<limit)choose(true);
      if(b.done())std::cout<<"score "<<b.area()<<'\n';
      else std::cout<<"unresolved\n";
    }
    std::cerr<<"stats "<<steps<<" "<<simulations<<" "<<std::setprecision(12)<<cpu<<"\n";
    return 0;
  }
  for(std::string line;std::getline(std::cin,line);){
    std::istringstream request(line);
    std::ostringstream answer;
    std::string cmd,c,v;
    request>>cmd>>c>>v;
    if(cmd=="quit"){std::cout<<"=\n\n"<<std::flush;return 0;}
    if(cmd=="boardsize"&&c=="19")reset();
    else if(cmd=="clear_board")reset();
    else if(cmd=="komi"&&std::stod(c)==komi){}
    else if(cmd=="name")answer<<"Skill19";
    else if(cmd=="version")answer<<"1";
    else if(cmd=="final_score"){
      double diff=b.area()-komi;
      answer<<(diff>0?"B+":"W+")<<std::abs(diff);
    } else if(cmd=="stats"){
      answer<<steps<<' '<<simulations<<' '<<std::setprecision(12)<<cpu<<' '<<maximum;
    } else if(cmd=="play" || cmd=="sample" || cmd=="genmove"){
      if(c!=(b.us()==1?"B":"W"))throw std::runtime_error("turn");
      if(cmd=="play")play(parse(v));
      else if(cmd=="sample")choose(true,answer);
      else answer<<vertex(choose(false));
    } else {std::cout<<"? invalid command or board size\n\n"<<std::flush;continue;}
    std::cout<<"= "<<answer.str()<<"\n\n"<<std::flush;
  }
  return 0;
}
}
int main(int argc,char** argv) {
  try {return session19::run(argc,argv);}
  catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}
