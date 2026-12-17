/* Determine all possible marked triangulation edges. Input words need not be cyclic.
   The final rejection is always recomputed from all 52 faces. */
#define FAMILY
#include "../sieve/scan.cpp"
#include <bit>
using M=uint32_t;
M bit(int i){return 1u<<i;}
using Row=std::array<int,4>;
int64_t prices2[6][6];
int idx[3][3];
uint64_t total=0,marks=0,survived=0,firstpass=0;
struct Record{
    Graph g;
    M adj[N]{};
    Row edges[78];
    void initgraph(string const&s){
        int i=0;
        for(char c:s){
            if(c==','){++i;continue;}
            int y=c-'a';
            if(i>=28||y<0||y>=28||y==i||(adj[i]&bit(y)))abort();
            adj[i]|=bit(y);
        }
        if(i!=27)abort();
        int nf=0,ne=0;
        for(i=0;i<N;i++){
            g.D[i]=popcount(adj[i]);
            if(g.D[i]<4||g.D[i]>7)abort();
            for(M t=adj[i];t;t&=t-1){
                int j=countr_zero(t);
                if(!(adj[j]&bit(i)))abort();
                if(j<i)continue;
                M opp=adj[i]&adj[j];
                if(popcount(opp)!=2||ne>=78)abort();
                edges[ne++]={i,j,countr_zero(opp),countr_zero(opp&(opp-1))};
                for(M q=opp;q;q&=q-1){
                    int k=countr_zero(q);
                    if(k<j)continue;
                    if(nf>=F)abort();
                    int* face=g.face[nf++];
                    face[1]=i;face[3]=j;face[5]=k;
                    for(int z=0;z<6;z+=2){
                        M m=adj[face[(z+3)%6]]&adj[face[(z+5)%6]]&~bit(face[z+1]);
                        if(popcount(m)!=1)abort();
                        face[z]=countr_zero(m);
                    }
                }
            }
        }
        if(nf!=F||ne!=78)abort();
    }
    cost change(Row const&e){
        auto [a,b,i,j]=e;
        return prices2[idx[g.lab[i]][g.lab[j]]][idx[g.lab[a]][g.lab[b]]];
    }
    bool improve(Row const&e,int offset){
        auto&T=prices[0];g.eval(T);
        for(int iter=0;iter<8;iter++){
            bool fixed=true;
            for(int t=0;t<N+4;t++){
                int i=t<4?e[t]:((iter&1?N-1-(t-4):t-4)+offset)%N;
                int old=g.lab[i],opt=old;cost best=g.local(T,i,old)+change(e);
                for(int c=0;c<3;c++)if(c!=old){
                    cost score=g.local(T,i,c);
                    g.lab[i]=c;score+=change(e);g.lab[i]=old;
                    if(score>best)opt=c,best=score;
                }
                if(opt!=old){
                    for(int k=0;k<g.nf[i];k++)g.idx[g.inc[i][k]]+=(opt-old)*g.delta[i][k];
                    g.lab[i]=opt;fixed=false;
                }
            }
            if(fixed)break;
        }
        return g.eval(T)+change(e)>0;
    }
    void test(string const&s){
        initgraph(s);
        ++total; marks+=78;
        bool good[78]{};
        int saved[N]{};cost maximum=INT64_MIN;
        g.preprocess(prices[0]);
        for(int k=0;k<int(size(init));k++){
            for(int i=0;i<N;i++)g.lab[i]=init[k][g.D[i]-4];
            for(int z=0;z<2;z++){
                if(z)g.improve(prices[0],k*7);
                cost score=g.eval(prices[0]);
                if(score>maximum)maximum=score,copy_n(g.lab,N,saved);
                bool all=true;
                for(int e=0;e<78;e++){
                    if(!good[e] && score+change(edges[e])>0)good[e]=true;
                    all=all&&good[e];
                }
                if(all){firstpass+=78;return;}
            }
        }
        M hi=0,lo=0,back=0;
        for(int e=0;e<78;e++){
            if(good[e]){++firstpass;continue;}
            auto &a=edges[e];
            copy_n(saved,N,g.lab);
            if(improve(a,0))continue;
            for(int k=0;k<3;k++){
                for(int i=0;i<N;i++)g.lab[i]=init[k][g.D[i]-4];
                if(improve(a,7*k)){good[e]=true;break;}
            }
            if(good[e]) continue;
            ++survived;
            if(e<32)lo|=bit(e);else if(e<64)hi|=bit(e-32);else back|=bit(e-64);
        }
        if(lo||hi||back)cout<<s<<' '<<lo<<' '<<hi<<' '<<back<<'\n';
    }
};
#ifndef MARKED_LIBRARY
int main(int argc,char**argv){
    if(argc!=3)abort();
    load(argv[1]);if(ntable!=1)abort();
    ifstream in(argv[2]);
    for(auto& row:prices2)for(auto& x:row)if(!(in>>x)||x<-(1LL<<40)||x>(1LL<<40))abort();
    int z=0;
    for(int i=0;i<3;i++)for(int j=i;j<3;j++)idx[i][j]=idx[j][i]=z++;
    string name,s;
    while(cin>>name){
        if(name!="28"||!(cin>>s)||s.size()!=183)abort();
        Record r;r.test(s);
    }
    cout.flush();if(!cin.eof()||!cout.good())abort();
    cerr<<"records "<<total<<" marked "<<marks<<" first "<<firstpass<<" open "<<survived<<"\n";
}
#endif
