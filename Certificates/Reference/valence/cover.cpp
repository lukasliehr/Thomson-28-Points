/* Generate mixed valences without plantri. Two fixed rings about an eight.
   All decisions are integer tests. Faces are reconstructed from adjacency. */
#define FAMILY
#include "../sieve/scan.cpp"
#include <bit>
using M=uint32_t;
constexpr M bit(int x){return 1u<<x;}
constexpr int pc(M a){return popcount(a);}
struct Disk{
  int n;
  unsigned char v[N];
  M bits;
  int get(int i)const{return v[i%n];}
};
Disk holes[40];
int f4, f7, f8, limit5, limit6;
long long visits=0, leaves=0;
int words=0;
struct Map {
  M a[N]{}, by[9]{};
  int n=0;
  int d(int u)const{return pc(a[u]);}
  bool edge(int u,int v)const{return a[u]&bit(v);}
  bool join(int x,int y,int cap){
    int dx=d(x),dy=d(y);
    if(dx>=cap||dy>=cap||edge(x,y))return false;
    M common=a[x]&a[y];
    if(pc(common)>2)return false;
    for(M m=common;m;m&=m-1){
      M r=a[countr_zero(m)];
      if(pc(r&a[x])>=2||pc(r&a[y])>=2)return false;
    }
    by[dx]&=~bit(x);by[dy]&=~bit(y);
    by[dx+1]|=bit(x);by[dy+1]|=bit(y);
    a[x]|=bit(y);a[y]|=bit(x);return true;
  }
  void finish()const{
    if(pc(by[4])!=f4||pc(by[7])!=f7||pc(by[8])!=f8)return;
    ++leaves;
    Graph g;
    int cnt=0;
    for(int i=0;i<N;i++){
      g.D[i]=d(i);
      if(g.D[i]<4||g.D[i]>8)abort();
      if(g.D[i]==4){
        int n5=pc(a[i]&by[5]);
        if(n5>2||(a[i]&by[4]))return;
      }
      M L=a[i] & (-bit(i+1));
      while(L){
        int j=countr_zero(L); L&=L-1;
        M cm=a[i]&a[j];
        if(pc(cm)!=2)abort();
        for(M klist=cm&L;klist;klist&=klist-1){
          int k=countr_zero(klist);
          if(cnt>=F)abort();
          int *p=g.face[cnt++];
          p[1]=i;p[3]=j;p[5]=k;
          for(int u=0;u<6;u+=2){
            M opp=a[p[(u+3)%6]]&a[p[(u+5)%6]]&~bit(p[u+1]);
            if(pc(opp)!=1)abort();
            p[u]=countr_zero(opp);
          }
        }
      }
    }
    if(cnt!=F)abort();
    int ans=sift(g);stats[ans]++;
    if(ans)return;
    cout<<"28 ";
    for(int i=0;i<N;i++){
        if(i)cout<<',';
        for(M s=a[i];s;s&=s-1)cout<<char('a'+countr_zero(s));
    }
    cout<<'\n';
  }
};
void add(const Disk& d,int p,int size,int& h){
   if(size<=3)return;
   if(size>N||h>=40)abort();
   Disk& z=holes[h++];
   z.n=size;z.bits=0;
   for(int j=0;j<size;j++){
       int i=d.get(p+j);
       z.v[j]=i;z.bits|=bit(i);
   }
}
void step(const Map& g,int h){
    ++visits;
    int sevens=pc(g.by[7]),eights=pc(g.by[8]);
    if(eights>f8||sevens+eights>f7+f8||pc(g.by[6])+sevens+eights>limit6)return;
    if(!h){
        if(g.n==N)g.finish();
        return;
    }
    M open=holes[h-1].bits;
    for(int j=0;j<h-1;j++)open|=holes[j].bits;
    if((~open&(g.by[1]|g.by[2]|g.by[3]))||pc(g.by[5]&~open)>limit5)return;
    M fixed4=g.by[4]&~open;
    if(pc(fixed4)>f4 || pc(open&(g.by[2]|g.by[3]|g.by[4]))+(N-g.n)+pc(fixed4)<f4)return;
    for(M m=fixed4;m;m&=m-1)if(g.a[countr_zero(m)]&fixed4)return;
    if(pc(g.by[7]&~open)>f7)return;
    if(pc(open)+pc((g.by[7]|g.by[8])&~open)+N-g.n<f7+f8)return;
    int cap=eights<f8?8:sevens<f7?7:6;
    // Process a disk before the earlier ones. Restore it on return.
    Disk d=holes[--h];
    int best=-1,p=0;
    for(int j=0;j<d.n;j++){
        int dx=g.d(d.v[j]),dy=g.d(d.get(j+1));
        int score=8*max(dx,dy)+min(dx,dy);
        if(score>best){p=j;best=score;}
    }
    int a=d.get(p),b=d.get(p+1);
    bool fullA=g.d(a)==cap,fullB=g.d(b)==cap;
    M across=g.a[a]&g.a[b];
    bool filled=pc(across)>=2;
    if(g.n<N && !fullA && !fullB && !filled){
        Map x=g;int c=x.n++;
        if(x.join(a,c,cap)&&x.join(b,c,cap)){
            Disk& e=holes[h];
            e.n=d.n+1;
            e.bits=d.bits|bit(c); e.v[0]=c;
            for(int j=1;j<=d.n;j++)e.v[j]=d.get(p+j);
            step(x,h+1);
        }
    }
    int first=fullA?d.n-1:2,last=fullB?2:d.n-1;
    for(int j=first;j<=last;j++){
        int c=d.get(p+j);
        if(filled&&!(across&bit(c)))continue;
        if(g.d(c)+(j>2)+(j<d.n-1)>cap)continue;
        if(j>2 && g.edge(b,c))continue;
        if(j<d.n-1 && g.edge(a,c))continue;
        Map x=g;
        if(j>2&&!x.join(b,c,cap))continue;
        if(j<d.n-1&&!x.join(c,a,cap))continue;
        int next=h;
        add(d,p+1,j,next);
        add(d,p+j,d.n-j+1,next);
        step(x,next);
    }
    holes[h]=d;
}

void start(const string &code){
    int d[8],size=0;
    for(int i=0;i<8;i++){
        d[i]=code[i]-'0';
        if(d[i]<4||d[i]>8)abort();
        size+=d[i]-4;
    }
    if(size<6||size>19)abort();
    ++words;
    Disk& hole=holes[0];hole.n=size;hole.bits=0;
    Map g;
    g.n=9+size;
    auto join=[&](int a,int b){if(!g.join(a,b,8))abort();};
    for(int i=0;i<8;i++){
        join(0,i+1);join(i+1,(i+1)%8+1);
    }
    for(int i=0;i<size;i++){
        hole.bits|=bit(i+9);hole.v[i]=i+9;
        join(i+9,(i+1)%size+9);
    }
    int j=0;
    for(int i=0;i<8;i++){
        for(int k=0;k<=d[i]-4;k++)join(i+1,9+(j+k)%size);
        j+=d[i]-4;
        if(g.d(i+1)!=d[i])abort();
    }
    step(g,1);
    if(!(words%25))cerr<<"root "<<code<<" cumulative "<<words<<" "<<visits<<" "<<leaves<<" "<<stats[0]<<"\n";
}
int main(int argc,char**argv){
    if(argc!=5)abort();
    load(argv[1]);f4=atoi(argv[2]);f7=atoi(argv[3]);f8=atoi(argv[4]);
    limit5=12-2*f4+f7+2*f8;limit6=16+f4-f7-2*f8;
    if(f4<0||f4>6||f7<0||f7>6||f8<1||f8>2||limit5<0||limit6<f7+f8)abort();
    string code;
    while(cin>>code){
        if(code.size()!=8)abort();
        start(code);
    }
    if(!cin.eof()||!words)abort();
    cout.flush();if(!cout.good())abort();
    cerr<<"done "<<f4<<" "<<f7<<" "<<f8<<" "<<words<<" "<<visits<<" "<<leaves;
    for(int i=0;i<=ntable+1;i++)cerr<<" "<<stats[i];cerr<<"\n";
}
