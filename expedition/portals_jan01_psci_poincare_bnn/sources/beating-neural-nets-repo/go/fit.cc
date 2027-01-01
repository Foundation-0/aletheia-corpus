#include <fstream>
#include "solution.h"
#include <iostream>
#include <sstream>
#include <stdexcept>

int main(int argc,char** argv) {
  if(argc!=2&&argc!=3)return 1;
  try{
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::vector<task::Game> games;
    go19::Board b;
    go19::History h{};
    task::Game game;
    bool ongoing=false;
    auto need=[](bool yes){if(!yes)throw std::runtime_error("malformed self-play");};
    for(std::string line;std::getline(std::cin,line);){
      std::istringstream in(line);
      std::string token;
      in>>token;
      if(token=="game"){
        int id;double k;
        need(!ongoing && bool(in>>id>>k) && k==go19::komi);
        b=go19::Board();h={};game={};ongoing=true;
      }else if(token=="score"){
        int a;need(ongoing&&bool(in>>a)&&b.done()&&a==b.area());
        game.margin_black=a-go19::komi;
        games.emplace_back(std::move(game));ongoing=false;
      }else if(token=="unresolved"){
        need(ongoing&&b.ply==go19::limit&&!b.done());ongoing=false;
      }else{
        int flat=std::stoi(token);
        need(ongoing&&flat>=0&&flat<=361);
        task::Move m{go19::point(flat),{}};
        int i,v;char separator;go19::Bits seen;
        while(in>>i){
          need(bool(in>>separator>>v)&&separator==':'&&v>0&&i>=0&&i<=361);
          int p=go19::point(i);
          need(b.legal(p,h)&&!seen.has(p));seen.put(p);
          m.visits.emplace_back(p,v);
        }
        need(seen.has(m.played));b.play(m.played,h);
        game.moves.emplace_back(std::move(m));
      }
    }
    need(!ongoing&&!games.empty());
    learner::Model model;
    if(argc==3){std::ifstream in(argv[2],std::ios::binary);need(bool(in));model.load(in);}
    model.fit(games,std::stoull(argv[1]));
    model.save(std::cout);
    return std::cout?0:2;
  }catch (const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
