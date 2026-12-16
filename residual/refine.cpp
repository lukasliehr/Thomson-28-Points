/* Explore more label assignments. Only scores recomputed on the full graph are used. */
#define MARKED_LIBRARY
#include "../diagonal/edges.cpp"
struct Search:Record{
    M seed=13579753u;
    unsigned randomword(){
        seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;
        return seed;
    }
    cost run(Table &t, int pos, int rounds){
        int saved[N]{};
        cost high=INT64_MIN;
        Row edge=edges[pos<0?0:pos];
        auto fee=[&]()->cost{return pos<0?0:change(edge);};
        for(int iter=0;iter<rounds;iter++){
            int order[N];
            int k=iter%8;
            for(int i=0;i<N;i++){
                order[i]=i;
                if(iter>=16 && k>=3){
                    g.lab[i]=saved[i];
                    if((randomword()%32)<(k-2)*2)g.lab[i]=randomword()%3;
                }else if(k==4||k==5)g.lab[i]=randomword()%3;
                else if(k==6)g.lab[i]=g.D[i]>=6?2:1;
                else g.lab[i]=init[k][g.D[i]-4];
            }
            if(iter>=1)for(int i=N-1;i>0;i--)swap(order[i],order[randomword()%(i+1)]);
            g.eval(t);
            for(int pass=0;pass<9;pass++){
                bool fixed=true;
                for(int l=pos<0?0:-4;l<N;l++){
                    int i=l<0?edge[l+4]:order[pass%2?N-1-l:l];
                    int old=g.lab[i],opt=old;cost best=g.local(t,i,old)+fee();
                    for(int j=0;j<3;j++)if(j!=old){
                        cost score=g.local(t,i,j);
                        g.lab[i]=j;score+=fee();g.lab[i]=old;
                        if(score>best)opt=j,best=score;
                    }
                    if(opt!=old){
                        for(int j=0;j<g.nf[i];j++)g.idx[g.inc[i][j]]+=(opt-old)*g.delta[i][j];
                        g.lab[i]=opt;fixed=false;
                    }
                }
                if(fixed)break;
            }
            for(int v:g.lab)if(v<0||v>=3)abort();
            cost z=g.eval(t)+fee();
            if(z>0)return z;
            if(z>high)high=z,copy_n(g.lab,N,saved);
        }
        return high;
    }
    void test(const string&word,int rounds,int table,M mask[3]){
        initgraph(word);
        g.preprocess(prices[0]);
        if(table<0){
            cost score=INT64_MIN;
            for(int k=0;k<ntable;k++){
                score=max(score,run(prices[k],-1,rounds));
                if(score>0)return;
            }
            cout<<word<<' '<<score<<'\n';
        }else{
            if(table!=0||ntable!=1)abort();
            for(int i=0;i<78;i++)if(mask[i/32]&bit(i%32)){
                if(run(prices[0],i,rounds)>0)mask[i/32]^=bit(i%32);
            }
            if(mask[0]|mask[1]|mask[2])cout<<word<<' '<<mask[0]<<' '<<mask[1]<<' '<<mask[2]<<'\n';
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3&&argc!=4)abort();
    load(argv[1]);int rounds=atoi(argv[2]);
    if(rounds<1||rounds>100000)abort();
    if(argc==4){
        ifstream in(argv[3]);
        for(auto& row:prices2)for(auto& x:row)if(!(in>>x)||x<-(1LL<<40)||x>(1LL<<40))abort();
        int z=0;
        for(int i=0;i<3;i++)for(int j=i;j<3;j++)idx[i][j]=idx[j][i]=z++;
    }
    int rows=0;
    string s;
    while(cin>>s){
        M mask[3]{};
        if(s.size()!=183)abort();
        if(argc==4&&(!(cin>>mask[0]>>mask[1]>>mask[2])||mask[2]>=(1u<<14)))abort();
        Search q;q.test(s,rounds,argc==4?0:-1,mask);rows++;
    }
    cout.flush();if(!cin.eof()||!cout.good())abort();
    cerr<<rows<<" rows processed\n";
}
