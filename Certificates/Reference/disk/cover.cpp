/* Generate mixed valences without plantri. Two fixed rings about a four.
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
int f4, f7, limit5, limit6, root_score, requested;
long long visits=0, leaves=0;
int words=0;
int least(int a,int b,int c,int d) {
   int x[]={a,b,c,d,a,b,c,d};
   int lo=10000;
   for(int i=0;i<4;i++) lo=min(lo,1000*x[i]+100*min(x[i+1],x[i+3])+10*x[i+2]+max(x[i+1],x[i+3]));
   return lo;
}
struct Map {
  M a[N]{}, by[8]{};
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
  bool four(int v,M frozen) const{
    if(a[v]&frozen)return false;
    int x=countr_zero(a[v]);
    M sides=a[x]&a[v];
    if(pc(sides)!=2)abort();
    int z=countr_zero(a[v]^sides^bit(x));
    int y=countr_zero(sides),w=countr_zero(sides&~bit(y));
    if((a[y]&a[w]&bit(v))==0||!edge(y,z)||!edge(w,z))abort();
    int vx=max(d(x),5),vy=max(d(y),5),vz=max(d(z),5),vw=max(d(w),5);
    int score=least(vx,vy,vz,vw);
    if(score>root_score)return false;
    return true;
  }
  void finish()const{
    if(pc(by[4])!=f4||pc(by[7])!=f7)return;
    ++leaves;
    Graph g;
    int cnt=0;
    for(int i=0;i<N;i++){
      g.D[i]=d(i);
      if(g.D[i]<4||g.D[i]>7)abort();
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
    int sevens=pc(g.by[7]);
    if(sevens>f7||pc(g.by[6])+sevens>limit6)return;
    if(!h){
        if(g.n==N)g.finish();
        return;
    }
    M open=holes[h-1].bits;
    for(int j=0;j<h-1;j++)open|=holes[j].bits;
    if((~open&(g.by[1]|g.by[2]|g.by[3]))||pc(g.by[5]&~open)>limit5)return;
    M fixed4=g.by[4]&~open;
    if(pc(fixed4)>f4 || pc(open&(g.by[2]|g.by[3]|g.by[4]))+(N-g.n)+pc(fixed4)<f4)return;
    for(M m=fixed4&~1u;m;m&=m-1)if(!g.four(countr_zero(m),fixed4))return;
    if(pc(open)+pc(g.by[7]&~open)+N-g.n<f7)return;
    int cap=sevens==f7?6:7;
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
void start(int code){
    if(requested && requested!=code)return;
    int d[4],m=code;
    for(int i=3;i>=0;i--){d[i]=m%10;m/=10;}
    if(code!=least(d[0],d[1],d[2],d[3]))return;
    if(count(d,d+4,5)>2||count(d,d+4,7)>f7)return;
    ++words;root_score=code;
    Disk& hole=holes[0];hole.n=0;hole.bits=0;
    Map g;
    int size=0;
    for(int i=0;i<4;i++)size+=d[i]-4;
    g.n=5+size;
    auto join=[&](int a,int b){if(!g.join(a,b,7))abort();};
    for(int i=0;i<4;i++){
        join(0,i+1);join(i+1,(i+1)%4+1);
    }
    for(int i=0;i<size;i++){
        hole.bits|=bit(i+5);hole.v[i]=i+5;
        join(i+5,(i+1)%size+5);
    }
    hole.n=size;
    int j=0;
    for(int i=0;i<4;i++){
        for(int k=0;k<=d[i]-4;k++)join(i+1,5+(j+k)%size);
        j+=d[i]-4;
        if(g.d(i+1)!=d[i])abort();
    }
    step(g,1);
    cerr<<"root "<<code<<" cumulative "<<visits<<" "<<leaves<<" "<<stats[0]<<"\n";
}
int main(int argc,char**argv){
    if(argc!=5)abort();
    load(argv[1]);f4=atoi(argv[2]);f7=atoi(argv[3]);requested=atoi(argv[4]);
    limit5=12-2*f4+f7;limit6=16+f4-f7;
    if(f4<1||f4>6||f7<0||f7>6||limit5<0||limit6<f7)abort();
    for(int a=5;a<=7;a++)for(int b=5;b<=7;b++)for(int c=5;c<=7;c++)for(int d=5;d<=7;d++)start(1000*a+100*b+10*c+d);
    if(!words)abort();
    cout.flush();if(!cout.good())abort();
    cerr<<"done "<<f4<<" "<<f7<<" "<<words<<" "<<visits<<" "<<leaves;
    for(int i=0;i<=ntable+1;i++)cerr<<" "<<stats[i];cerr<<"\n";
}
