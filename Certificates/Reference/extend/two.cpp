/* Root at a marked degree-four vertex if there is no seven, otherwise at a seven.
   Enumerate all sphere triangulations with two fours for this profile, with repetitions. */
#define FAMILY
#include "../sieve/scan.cpp"
#include <bit>
using M=uint32_t;
constexpr M bit(int j){return 1u<<j;}
constexpr int LIMIT=28;
int seven;
uint64_t nodes=0,leaves=0;
struct Disk{
   int n;
   unsigned char p[LIMIT];
   int get(int i)const{return p[i%n];}
};
struct Patch{
    M adj[N]{};
    int n=0;
    int deg(int v)const{return popcount(adj[v]);}
    bool join(int x,int y){
        if((adj[x]&bit(y)) || deg(x)>=7 || deg(y)>=7)return false;
        M cm=adj[x]&adj[y];
        if(popcount(cm)>2)return false;
        for(M m=cm;m;m&=m-1){
            auto u=adj[countr_zero(m)];
            if(popcount(u&adj[x])>=2||popcount(u&adj[y])>=2)return false;
        }
        adj[x]|=bit(y);adj[y]|=bit(x);
        return true;
    }
    void end()const{
        Graph g;
        int cnt=0;
        for(int i=0;i<N;++i){
            g.D[i]=deg(i);
            M left=adj[i] & ~(bit(i+1)-1);
            while(left){
                int j=countr_zero(left);
                left&=left-1;
                M cm=adj[j]&adj[i];
                if(popcount(cm)!=2)abort();
                for(M klist=cm&left;klist;klist&=klist-1){
                    int k=countr_zero(klist);
                    if(cnt>=F)abort();
                    int *p=g.face[cnt++];
                    p[1]=i;p[3]=j;p[5]=k;
                    for(int t=0;t<6;t+=2){
                        M other=adj[p[(t+3)%6]]&adj[p[(t+5)%6]]&~bit(p[t+1]);
                        if(popcount(other)!=1)abort();
                        p[t]=countr_zero(other);
                    }
                }
            }
        }
        if(cnt!=F)abort();
        int a=sift(g);stats[a]++;
        if(a)return;
        // Only adjacency matters for the subsequent pair tests.
        cout<<"28 ";
        for(int i=0;i<N;i++){
            if(i)cout<<',';
            for(M m=adj[i];m;m&=m-1)cout<<char('a'+countr_zero(m));
        }
        cout<<'\n';
    }
};
Disk hole[40];
void add(Disk const& d,int p,int n,int& h){
    if(n<=3)return;
    if(h>=40||n>N)abort();
    Disk& out=hole[h++];out.n=n;
    for(int j=0;j<n;++j)out.p[j]=d.get(p+j);
}
void step(const Patch& g, int h){
    ++nodes;
    // The last hole is active, all earlier ones are preserved by recursion.
    M open=0;
    for(int i=0;i<h;i++)for(int j=0;j<hole[i].n;j++)open|=bit(hole[i].p[j]);
    int fives=0,sixes=0,sevens=(seven>0); M fours=0;
    for(int i=(seven>0);i<g.n;i++){
        int d=g.deg(i);
        if(d>7)abort();
        if(d>=6){sixes++;sevens+=d==7;continue;}
        if(open&bit(i))continue;
        if(d<4)return;
        if(d==4){if(g.adj[i]&fours)return; fours|=bit(i);}
        if(d==5)fives++;
    }
    if(popcount(fours)>2||fives>8+seven||sixes>18-seven-(seven>0)||sevens>seven)return;
    if(h==0){
        if(g.n!=N)return;
        ++leaves;g.end();return;
    }
    const int cap=sevens==seven?6:7;
    Disk d=hole[--h];
    int best=-1,p=0;
    for(int k=0;k<d.n;k++){
        int a=g.deg(d.get(k)),b=g.deg(d.get(k+1));
        int score=max(a,b)*10+min(a,b);
        if(score>best)best=score,p=k;
    }
    int a=d.get(p),b=d.get(p+1);
    if(g.n<N&&d.n<N &&g.deg(a)<cap&&g.deg(b)<cap){
        Patch x=g;int c=x.n++;
        if(x.join(a,c)&&x.join(b,c)){
            Disk& e=hole[h];
            e.n=d.n+1;
            e.p[0]=c;
            for(int j=1;j<=d.n;j++)e.p[j]=d.get(p+j);
            step(x,h+1);
        }
    }
    int from=2, to=g.deg(b)==cap?2:d.n-1;
    if(g.deg(a)==cap)from=d.n-1;
    for(int j=from;j<=to;j++){
        Patch x=g;int c=d.get(p+j);
        if(j>2&&!x.join(b,c))continue;
        if(j<d.n-1&&!x.join(c,a))continue;
        int next=h;
        add(d,p+1,j,next);
        add(d,p+j,d.n-j+1,next);
        step(x,next);
    }
    hole[h]=d;
}
int main(int argc,char**argv){
    if(argc!=3)abort();
    load(argv[1]);seven=atoi(argv[2]);
    if(seven<0||seven>2)abort();
    Patch p;
    int d=seven?7:4;
    p.n=d+1;hole[0].n=d;
    for(int i=1;i<=d;i++){
        int j=i%d+1;
        hole[0].p[i-1]=i;
        p.adj[0]|=bit(i);p.adj[i]|=bit(0);
        p.adj[i]|=bit(j);p.adj[j]|=bit(i);
    }
    step(p,1);
    cout.flush();if(!cout.good())abort();
    cerr<<"sevens "<<seven<<" nodes "<<nodes<<" rooted "<<leaves<<" open "<<stats[0]<<" direct "<<stats[1]<<" improved "<<stats[2]<<"\n";
}
