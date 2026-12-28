from pathlib import Path
src=Path('work/old/src/groups.cpp').read_text().replace('[96]', '[200]')
src=src.replace('vector<Group> groups(int m) {','''Group special() {
    using Mat=array<int,4>;
    vector<Mat> el{{1,0,0,1}};
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)
        if((a*d-b*c+9)%3==1 && Mat{a,b,c,d}!=el[0])el.push_back({a,b,c,d});
    if(el.size()!=24)throw runtime_error("SL2 order");
    Group g("SL2_3",24);
    for(int i=0;i<24;i++)for(int j=0;j<24;j++){
        Mat w{};
        for(int r=0;r<2;r++)for(int k=0;k<2;k++)for(int s=0;s<2;s++)
            w[r*2+s]=(w[r*2+s]+el[i][r*2+k]*el[j][k*2+s])%3;
        auto it=find(el.begin(),el.end(),w);
        if(it==el.end())throw runtime_error("closure");
        g.op[i][j]=it-el.begin();
    }
    return g;
}
vector<Group> groups(int m) {''')
src=src.replace('    if (!(m%2))', '''    if (!(m%24)) v.push_back(timesC(special(),m/24));
    for(int u=2;u*u*u<=m;u++) if(m%u==0)
        for(int t=u;t*t<=m/u;t++) if(m%(t*u)==0)
            v.push_back(timesC(meta(m/u/t,t),u));
    if (!(m%2))''')
src=src.replace('b<=8;', 'b<=13;').replace('if (trial%5==0 && aw>2)', 'if (trial%5==0 && aw>2 && w!=6)').replace('    int best[9][193][15]{};','    int best[9][401][17]{};').replace('N<=192','N<=400').replace('min(d,14)','min(d,16)')
src=src[:src.index('int main(')]+'''int main(int argc,char** argv) {
    if(argc!=2)return 2;
    Board b("data/board.csv");
    Board previous("data/prior.csv");
    mt19937 rng(165732);
    int samples=stoi(argv[1]);
    for(int m=36;m<=160;m++){
        auto gs=groups(m);
        for(auto& g:gs) {
            cout<<"table "<<g.name<<" size "<<m<<endl;
            for(int l:{1,2})for(int w:{6,5,7,8}) {
                int n=2*m*l,trials=w==6?samples:samples/4;
                if(n>(w==6?400:350))continue;
                int positive=0,screened=0,kept=0,maxk=0;
                for(int i=0;i<trials;i++){
                    auto p=draw(rng,m,w,l,i);
                    auto c=lift(g,p,l);
                    c.check(w);
                    int k=dimension(c);
                    if(!k)continue;
                    positive++;
                    maxk=max(k,maxk);
                    int d=8;
                    while(d<=16 && max(b.best[w][n][d],previous.best[w][n][d])>=k)d++;
                    if(d>16)continue;
                    screened++;
                    if(!passes(c,d,1,rng,4))continue;
                    kept++;
                    cout<<"hit "<<n<<" "<<k<<" floor "<<d<<" w "<<w<<" "<<l<<" "<<g.name;
                    for(auto& row:p){cout<<" |";for(int j:row)cout<<" "<<j;}
                    cout<<endl;
                }
                cout<<"size "<<n<<" l "<<l<<" w "<<w<<" tries "<<trials<<" positive "<<positive
                    <<" max "<<maxk<<" tested "<<screened<<" passed "<<kept<<" "<<g.name<<endl;
            }
        }
    }
}
'''
Path('deliverable/src/groups.cpp').write_text(src)
