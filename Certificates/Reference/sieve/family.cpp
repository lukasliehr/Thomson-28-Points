/* Complete one-four branches. Each proposal is a labelled triangulation, or is discarded for a necessary local obstruction. */
#define FAMILY
#include "scan.cpp"
#include <bit>
using M=uint32_t;
M bit(int i){return M(1)<<i;}
constexpr M all= (1u<<28)-1;
#define EACH(i,m) for(M rem_##i=(m), i;rem_##i && ((i=countr_zero(rem_##i)),true);rem_##i&=rem_##i-1)
struct Map {
    int n,d[N], adj[N][N];
    M mask[N];
    bool edge(int a,int b)const{return mask[a]&bit(b);}
    void parse(const string& word,int k){
        n=k;int i=0;
        fill_n(mask,N,0);fill_n(d,N,0);
        for(char c:word){
            if(c==','){++i;continue;}
            int y=c-'a';
            if(i>=k||y<0||y>=k||i==y||edge(i,y))abort();
            mask[i]|=bit(y);
            adj[i][d[i]++]=y;
        }
        if(i+1!=k)abort();
        for(i=0;i<k;i++)if(d[i]<5||d[i]>=k)abort();
    }
    int next(int i,int p,int t)const{return adj[i][(p+t+d[i])%d[i]];}
    void replace_one(int i,int j,int x){
        if(!edge(i,j)||edge(i,x))abort();
        int a=0;
        while(adj[i][a]!=j)++a;
        adj[i][a]=x;mask[i]^=bit(j)|bit(x);
    }
    void insert(int i,int a,int b,int x){
        if(!edge(i,a)||!edge(i,b)||edge(i,x))abort();
        int j=0;while(adj[i][j]!=a)++j;
        if(next(i,j,1)!=b)abort();
        for(int p=d[i];p>j+1;p--)adj[i][p]=adj[i][p-1];
        adj[i][j+1]=x;mask[i]|=bit(x);d[i]++;
    }
    void drop(int i,int a){
        if(!edge(i,a))abort();
        int j=0;while(adj[i][j]!=a)++j;
        for(int p=j+1;p<d[i];++p)adj[i][p-1]=adj[i][p];
        d[i]--;mask[i]^=bit(a);
    }
    // If i has order (a,j,b), j has (b,i,a).
    void grow(int i,int j,int a,int b){
        int x=n++;
        replace_one(i,j,x);replace_one(j,i,x);
        insert(a,j,i,x);insert(b,i,j,x);
        mask[x]=bit(i)|bit(j)|bit(a)|bit(b);
        d[x]=4;adj[x][0]=i;adj[x][1]=a;adj[x][2]=j;adj[x][3]=b;
    }
    void flip(int i,int j,int a,int b){
        drop(i,j);drop(j,i);
        insert(a,j,i,b);insert(b,i,j,a);
    }
    string word()const{
        string s;
        for(int i=0;i<n;i++){
            if(i)s+=',';
            for(int j=0;j<d[i];j++)s+='a'+adj[i][j];
        }
        return s;
    }
    void send()const{
        stats[0]++;
        Graph g; int count=0;
        for(int i=0;i<n;i++){
            g.D[i]=d[i];if(d[i]<4||d[i]>8)abort();
            for(int t=0;t<d[i];t++){
                int a=adj[i][t],b=next(i,t,1);
                if(i>a||i>b)continue;
                if(count>=F)abort(); int *p=g.face[count++];
                p[1]=i;p[3]=a;p[5]=b;
                for(int u=0;u<6;u+=2){
                    M opp=mask[p[(u+3)%6]] & mask[p[(u+5)%6]] & ~bit(p[u+1]);
                    if(popcount(opp)!=1){stats[1]++;return;}
                    p[u]=countr_zero(opp);
                }
            }
        }
        if(count!=F)abort();
        int ans=sift(g);
        if(ans){stats[1+ans]++;return;}
        stats[7]++;
        cout<<28<<' '<<word()<<'\n';
    }
};
int main(int argc,char **argv){
    if(argc!=2)abort();load(argv[1]);
    int k;string s;long long read=0;
    while(cin>>k>>s){
        ++read;
        if(k!=27&&k!=28)abort(); Map g{};g.parse(s,k);
        int mx=*max_element(g.d,g.d+k);
        if(k==27){
            if(mx>8)continue;
            for(int i=0;i<k;i++)for(int t=0;t<g.d[i];t++){
               int j=g.adj[i][t],a=g.next(i,t,-1),b=g.next(i,t,1);
               if(i>=j||g.d[a]>=8||g.d[b]>=8)continue;
               // i,j keep their degrees, a,b increase. In a valid output a and b are nonadjacent.
               if(g.edge(a,b))continue;
               if(min(g.d[i],g.d[j])>=6 && g.d[i]+g.d[j]<g.d[a]+g.d[b]+2)continue;
               Map h=g;h.grow(i,j,a,b);h.send();
            }
        }else if(k==28){
            if(mx>9)continue;
            int n9=count(g.d,g.d+N,9);if(n9>1)continue;
            for(int i=0;i<k;i++)if(g.d[i]==5)
              for(int t=0;t<5;t++){
                 int j=g.adj[i][t],a=g.next(i,t,-1),b=g.next(i,t,1);
                 if(g.d[j]<6||(n9&&g.d[j]!=9)||g.d[a]>=8||g.d[b]>=8||g.edge(a,b))continue;
                 if(g.d[g.next(i,t,-2)]!=5||g.d[g.next(i,t,2)]!=5)continue;
                 Map h=g;h.flip(i,j,a,b);h.send();
              }
        }else abort();
    }
    cout.flush(); if(!cin.eof()||!cout.good())abort();
    cerr<<"parents "<<read<<" generated/triangles/direct/improved1/improved3/spare/cuts/unresolved";
    for(auto x:stats)cerr<<" "<<x;cerr<<'\n';
}
