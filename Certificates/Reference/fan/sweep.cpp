/* Price all possible central triangles in the full-width catalogue.
   Any successful test uses a complete sum, including all three changes. */
#define MARKED_LIBRARY
#include "../diagonal/edges.cpp"

static cost changes[4][2][9][9][9];
static cost prices_marked[4][2][3][729];
static uint64_t wins[4];

static void read_tables(const char* filename) {
    load(filename);
    ifstream in(filename);
    cost tmp;
    for(int k=0;k<169*ntable+1;k++) if(!(in>>tmp)) abort();
    for(int t=0;t<ntable;t++) {
        for(auto& row:changes[t])for(auto& sel:row)for(auto& one:sel)for(auto& x:one)
            if(!(in>>x)||x<-(1LL<<40)||x>(1LL<<40))abort();
        for(int mode=0;mode<2;mode++)for(int k=0;k<3;k++)for(int code=0;code<729;code++){
            int a=code%9,b=code/9%9,c=code/81;
            if(k==1)swap(a,b);else if(k==2)swap(a,c);
            if(mode)swap(a,c);
            prices_marked[t][mode][k][code]=prices[t].A[code]+changes[t][mode][a][b][c];
        }
    }
}

struct Sweep:Record{
    int loc[3],pos[3];
    M seed=13579753u;
    unsigned randomword(){
        seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;
        return seed;
    }

    // Recompute the full integer bound independently of the search updates.
    cost price(int t) {
        for(int c:g.lab) if(c<0||c>=3) abort();
        cost sum=g.eval(prices[t]);
        for(int j=0;j<3;j++){
            const int *f=g.face[loc[j]];
            int a[3];
            for(int i=0;i<3;i++) a[i]=3*g.lab[f[2*i+1]]+g.lab[f[2*i]];
            int k=pos[j],l=(k+1)%3,m=(k+2)%3;
            if(!j)sum+=changes[t][1][a[l]][a[m]][a[k]];
            else sum+=changes[t][0][a[k]][a[l]][a[m]];
        }
        return sum;
    }

    cost run(int id,int rounds){
        auto& t=prices[id];
        const cost *by_face[F];
        fill_n(by_face,F,t.A);
        for(int j=0;j<3;j++)by_face[loc[j]]=prices_marked[id][!j][pos[j]];
        int saved[N]{};
        cost high=INT64_MIN;
        for(int iter=0;iter<rounds;iter++){
            int order[N];
            int k=iter%8;
            for(int i=0;i<N;i++){
                order[i]=i;
                if(iter>=4 && k>=3){
                    g.lab[i]=saved[i];
                    if(int(randomword()%32)<(k-2)*2)g.lab[i]=randomword()%3;
                }else g.lab[i]=init[k][g.D[i]-4];
            }
            if(iter>=1)for(int i=N-1;i>0;i--)swap(order[i],order[randomword()%(i+1)]);
            g.eval(t);
            for(int pass=0;pass<9;pass++){
                bool fixed=true;
                for(int l=0;l<N;l++){
                    int i=order[pass%2?N-1-l:l],old=g.lab[i],opt=old;
                    cost v[3]={t.V[0],t.V[1],t.V[2]};
                    for(int j=0;j<g.nf[i];j++){
                        int f=g.inc[i][j],delta=g.delta[i][j],idx=g.idx[f]-old*delta;
                        for(int h=0;h<3;h++) v[h]+=by_face[f][idx+h*delta];
                    }
                    for(int h=0;h<3;h++)if(v[h]>v[opt])opt=h;
                    if(opt!=old){
                        for(int j=0;j<g.nf[i];j++)g.idx[g.inc[i][j]]+=(opt-old)*g.delta[i][j];
                        g.lab[i]=opt;fixed=false;
                    }
                }
                if(fixed)break;
            }
            cost z=price(id);
            if(z>0)return z;
            if(z>high)high=z,copy_n(g.lab,N,saved);
        }
        copy_n(saved,N,g.lab);
        return high;
    }

    void test(const string&word,int rounds){
        initgraph(word);
        g.preprocess(prices[0]);
        int saved[N]{};
        int starts[40];
        for (int i = 0; i < 8; ++i)
            copy_n(init[i], 5, starts + 5 * i);
        g.solve(prices[0],starts,8);
        copy_n(g.lab,N,saved);
        for(int k=0;k<F;k++)for(int i=0;i<3;i++){
            int root=g.face[k][2*i+1];
            if(g.D[root]<5)continue;
            loc[0]=k;pos[0]=i;
            for(int j=1;j<3;j++){
                int far=g.face[k][2*((i+j)%3)+1],ear=g.face[k][2*((i+j)%3)];
                int endpoint=g.face[k][2*((i+3-j)%3)+1];
                loc[j]=-1;
                for(int h=0;h<F;h++)for(int l=0;l<3;l++){
                    if(g.face[h][2*l+1]!=ear || g.face[h][2*l]!=far)continue;
                    int y=g.face[h][2*((l+1)%3)+1],z=g.face[h][2*((l+2)%3)+1];
                    if((y!=root||z!=endpoint)&&(y!=endpoint||z!=root))continue;
                    if(loc[j]!=-1)abort();
                    loc[j]=h;pos[j]=l;
                }
                if(loc[j]<0||loc[j]==k)abort();
            }
            if(loc[1]==loc[2])abort();
            total++;
            copy_n(saved,N,g.lab);
            if(price(0)>0)continue;
            firstpass++;
            int t=0;
            cost score=INT64_MIN;
            for(;t<ntable;t++){
                score=max(score,run(t,rounds));
                if(score>0){wins[t]++;break;}
            }
            if(t<ntable)continue;
            survived++;
            cout<<word<<' '<<k<<' '<<i;
            cout<<'\n';
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3)abort();
    read_tables(argv[1]);
    int rounds=atoi(argv[2]);
    if(rounds<1||rounds>100000)abort();
    string s;
    cost tmp;
    while(cin>>s>>tmp){
        if(s.size()!=183)abort();
        Sweep q;
        q.test(s,rounds);
    }
    cout.flush();if(!cin.eof()||!cout.good())abort();
    cerr<<total<<" placements, "<<total-firstpass<<" initial, ";
    for(int t=0;t<ntable;t++)cerr<<wins[t]<<" table "<<t<<", ";
    cerr<<survived<<" survivors\n";
}
