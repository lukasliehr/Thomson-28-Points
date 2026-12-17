/* Floating point search only. C++ L-BFGS follows sieve/engine/search.cpp.
   One fixed central triangle and its two ears, plus dual matchings elsewhere. */
#include <algorithm>
#include <array>
#include <cmath>
#include <random>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <cstring>
using namespace std;
#ifndef DEPTH
#define DEPTH 15
#endif
#ifndef RANK
#define RANK 16
#endif
static constexpr int N=28,P=378,d=DEPTH,r=RANK,L=N*d*r,hd=L,td=L+N,rate=td+5*P,curv=rate+P,Q=curv+P+2;
static constexpr double priceScale=.025, turnScale=1.6;
static constexpr double scl=0.11, hs=0.32, ts=0.7;
constexpr double initLegendre[] = {
    .58828,.50365,.41792,.33368,.2533,.17895,.11264,.05614,.001,.001,
    .02823,.03501,.03251,.02413,.01333,.001,.001,.001,.001,.001,.001,.001,.001,.001};
struct alignas(64) Vec {
 double v[Q];
 double &at(int i,int l,int k){return v[(i*d+l)*r+k];}
 double dot(const Vec &z) const{double y=0;for(int j=0;j<Q;++j)y+=v[j]*z.v[j];return y;}
 void add(double c,const Vec &z){for(int j=0;j<Q;++j)v[j]+=c*z.v[j];}
 void scale(double c){for(double& y:v)y*=c;}
 void diff(const Vec &a,const Vec &b){for(int j=0;j<Q;++j)v[j]=a.v[j]-b.v[j];}
};
template<int n>
struct Grid {
 double a[d+1][n],v[n],b[n];
 void fill(double lo,double hi){
  for(int j=0;j<n;++j){
   double x=lo+(hi-lo)*j/(n-1),t=1-x*x/2;
   v[j]=x-.725;b[j]=6*v[j]*v[j];a[0][j]=1/x;a[1][j]=t;
   for(int l=2;l<=d;++l)a[l][j]=((2*l-1)*t*a[l-1][j]-(l-1)*(l==2?1:a[l-2][j]))/l;
  }
 }
};
template<int n,int nb>
struct Tables{
 static constexpr int w=n*n*n;
 Grid<nb> grid[5][7];
 Grid<n> sh,lg;
 double h[3][4][w];
 Tables(){
  for(int k=0;k<4;k++){
    for(int m=0;m<=2*k;m++){
     constexpr double c=.595,a=1-1.078*1.078/2;
     int h=k-(m+1)/2;
     double lo=k>=3?.903:h==0?1.16:h==1?.97:.903;
     double sum=(2*k-m)*c+m*a;
     int f=max(0,k-m);
     double v=k==0?-1:sum*sum/(2*k*(1+(k-1)*.842078))-1;
     v=max(v,2*f*c*c/(1+(f-1)*.842078)-1);
     grid[k][m].fill(lo,sqrt(2-2*v));
    }
  }
  grid[4][0].fill(.903,sqrt(4-4*.595*.595));
  sh.fill(.56,.90);lg.fill(.90,1.078);
  for(int m=0;m<3;m++)for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int k=0;k<n;++k){
   int p=(i*n+j)*n+k;
   double x[3]={(m?lg:sh).a[1][i],(m==2?lg:sh).a[1][j],sh.a[1][k]};
   for(int t=0;t<3;t++){
    double a=x[t],b=x[(t+1)%3],c=x[(t+2)%3];
    h[m][t][p]=acos(clamp((a-b*c)/sqrt((1-b*b)*(1-c*c)),-1.,1.));
   }
   h[m][3][p]=0;
   if(m){
    double D=1+2*x[0]*x[1]*x[2]-x[0]*x[0]-x[1]*x[1]-x[2]*x[2];
    double a=lg.v[i]+.725,b=(m==2?lg:sh).v[j]+.725,c=sh.v[k]+.725;
    h[m][3][p]=D*(1-.838*.838)>=.838*.838*2*(1-x[0])*(1-x[1])*(1-x[2])?-.25*(a-.89)*(b*b+c*c-a*a)/(2*b*c):100.;
    if(m==2)h[m][3][p]-=.25*(b-.89)*(a*a+c*c-b*b)/(2*a*c);
   }
  }
 }
};
static int bounds[P];
extern "C" void assign_side(const int*p){copy_n(p,P,bounds);}
struct Fit {
 struct Face{int v[3],e[3],sg[3],mark,parent,len;};
 vector<Face> face;
 int grade[P]; bool active[P];
 vector<int> marks,owes[P];
 int depth[P]{};
 double margin[P],common,turn=.25; int least=2,most=9;
 void init(const int *idx){
  int ij[N][N],cnt[P]={},n=0;
  face.clear();marks.clear();
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++,n++){
   ij[i][j]=ij[j][i]=n;grade[n]=idx[n];active[n]=idx[n]>=5;
   if(idx[n]==5)marks.push_back(n);
  }
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(grade[ij[i][j]]>=4)
   for(int k=j+1;k<N;k++)if(grade[ij[i][k]]>=4&&grade[ij[j][k]]>=4){
     Face f={{i,j,k},{ij[j][k],ij[i][k],ij[i][j]},{},-1,-1,0};
     for(int l=0;l<3;l++)f.sg[l]=(cnt[f.e[l]]++?-1:1);
     for(int l=0;l<3;l++)if(grade[f.e[l]]==6){
      int p=f.len++;swap(f.v[p],f.v[l]);swap(f.e[p],f.e[l]);swap(f.sg[p],f.sg[l]);
     }
     face.push_back(f);
   }
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
      int e=ij[i][j],b=grade[e],got=0;
      if(b<=0||b>=4)continue;
      for(int y=0;y<N&&got<b;y++){
        if(y==i||y==j)continue;
        int a=ij[i][y],c=ij[j][y];
        if(grade[a]<4||grade[a]>5||grade[c]<4||grade[c]>5)continue;
        ++got;
        for(int v:{a,c})if(grade[v]==5){owes[v].push_back(e);++depth[e];}
      }
      if(got!=b)abort();
  }
  for(int q=0;q<52;q++)for(int l=0;l<3;l++)if(grade[face[q].e[l]]==5){
   Face f=face[q];
   swap(f.v[0],f.v[l]);swap(f.e[0],f.e[l]);swap(f.sg[0],f.sg[l]);
   f.mark=f.e[0];f.parent=q;f.len=1;face.push_back(f);
  }
 }
 template<int n,int nb>
 double run(const Vec&x,Vec*g,double t,double tmark){
  static const auto data=make_unique<Tables<n,nb>>();
  auto &T=*data;
  Vec w=x;
  double cost=310.491543;
  for(int i=0;i<N;i++)for(int l=0;l<d;l++)w.at(i,l,0)*=scl;
  for(int i=0;i<L;i++)cost+=w.v[i]*w.v[i];
  for(int i=0;i<N;i++)cost-=2*M_PI*hs*x.v[hd+i];
  if(g){
   for(int i=0;i<L;i++)g->v[i]=2*w.v[i];
   for(int i=0;i<N;i++)g->v[hd+i]=-2*M_PI*hs;
   fill(g->v+td,g->v+Q,0.);
  }
  struct Seg{double f[2][n],grad[2][n];};
  Seg row[P];
  for(int e:marks)margin[e]=0;
  int a=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++,a++){
   double z[d];
   for(int l=0;l<d;l++){
    double v=0;
    for(int k=0;k<r;k++)v+=w.at(i,l,k)*w.at(j,l,k);
    z[l]=v;
   }
   if(grade[a]>=4){
    for(int m=0;m<=int(active[a]);m++){
      auto &seg=m?T.lg:T.sh;
      for(int k=0;k<n;k++){row[a].f[m][k]=.5*seg.a[0][k];row[a].grad[m][k]=0;}
      for(int l=0;l<d;l++)for(int k=0;k<n;k++)row[a].f[m][k]-=z[l]*seg.a[l+1][k];
    }
    continue;
   }
   int kind=grade[a]<0?4:grade[a];
   double y[7][nb];
   double v=1e10;
   for(int m=0;m<=depth[a];m++){
      auto&b=T.grid[kind][m].a;
      for(int k=0;k<nb;k++)y[m][k]=b[0][k]+m*priceScale*x.v[rate+a];
      for(int l=0;l<d;l++)for(int k=0;k<nb;k++)y[m][k]-=2*z[l]*b[l+1][k];
      for(int k=0;k<nb;k++)v=min(v,y[m][k]);
   }
   cost-=v;
   if(g){
      double sum=0.,count=0.,grad[d]{};
      for(int m=0;m<=depth[a];m++){
        auto&b=T.grid[kind][m].a;
        double weight=0.;
        for(int k=0;k<nb;k++){
            y[m][k]=exp(max(-39.,(v-y[m][k])/t));
            weight+=y[m][k];
        }
        sum+=weight;count+=m*weight;
        for(int l=0;l<d;l++){
          double p=0;for(int k=0;k<nb;k++)p+=b[l+1][k]*y[m][k];
          grad[l]+=p;
        }
      }
      cost+=t*log(sum);
      g->v[rate+a]-=priceScale*count/sum;
      for(int l=0;l<d;l++){
        double p=2*grad[l]/sum;
        for(int k=0;k<r;k++){g->at(i,l,k)+=p*w.at(j,l,k);g->at(j,l,k)+=p*w.at(i,l,k);}
      }
   }
  }
  struct R{double price,g[3][n],angle[3],wt,dt;};
  R st[208];
  int q=0;
  constexpr int W=n*n*n;
  static thread_local double tmp[W];
  constexpr double jump=.075;
  constexpr double balance=.012;
  double lam=balance*(x.v[Q-2]*x.v[Q-2]-x.v[Q-1]*x.v[Q-1]);
  cost-=balance*(2*least*x.v[Q-2]*x.v[Q-2]-2*most*x.v[Q-1]*x.v[Q-1]);
  for(auto &f:face){
   int m=f.len;
   const auto &h=T.h[m];
   double c[3][n],b[3];
   for(int l=0;l<3;l++){
    int j=l<m,e=f.e[l],u=td+2*j*P+e;
    auto &seg=j?T.lg:T.sh;
    b[l]=hs*x.v[hd+f.v[l]];
    for(int k=0;k<n;k++)c[l][k]=row[e].f[j][k]+ts*f.sg[l]*(seg.v[k]*x.v[u]+seg.b[k]*x.v[u+P]);
    if(bounds[e])for(int k=0;k<n;k++){
     int dif=2048*k-(n-1)*abs(bounds[e]);if((bounds[e]>0?1:-1)*dif < -1024)c[l][k]+=100;
    }
   }
   double par=f.mark<0?0:.65+turnScale*x.v[curv+f.mark];
   double pressure=f.mark<0?turn:min(2.,par*par);
   double v=1e10;
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    int x0=(i*n+j)*n;
    for(int k=0;k<n;++k){
     int z=x0+k;
     tmp[z]=c[0][i]+c[1][j]+c[2][k]+(h[3][z]>50?100.:4*pressure*h[3][z])-h[0][z]*b[0]-h[1][z]*b[1]-h[2][z]*b[2];
     v=min(v,tmp[z]);
    }
   }
   R&out=st[q++];
   if(g){
    double s=0,u=0,y=0,z=0;
    for(int p=0;p<W;p++){
     double v1=exp(max(-40.,(v-tmp[p])/t));tmp[p]=v1;
     s+=v1;u+=h[0][p]*v1;y+=h[1][p]*v1;z+=h[2][p]*v1;
    }
    out.dt=0.;
    if(f.mark>=0&&pressure<2.){
      double dh=0.;for(int p=0;p<W;p++)dh+=h[3][p]*tmp[p];
      out.dt=8*turnScale*par*dh/s;
    }
    out.angle[0]=u/s;out.angle[1]=y/s;out.angle[2]=z/s;
    memset(out.g,0,sizeof(out.g));
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
     double u=0;
     for(int k=0;k<n;k++){double a=tmp[(i*n+j)*n+k]/s;u+=a;out.g[2][k]+=a;}
     out.g[0][i]+=u;out.g[1][j]+=u;
    }
    v-=t*log(s);
   }
   if(f.mark>=0){
      v+=jump*f.sg[0]*x.v[td+4*P+f.mark]-lam;
      for(int l:owes[f.mark])v-=.5*priceScale*x.v[rate+l];
   }
   out.price=v;out.wt=1.;
   if(f.mark<0)margin[q-1]=v;else margin[f.parent]=min(margin[f.parent],v);
  }
  for(int j=0;j<52;j++)cost-=margin[j];
  if(!g)return cost;
  double sum[52]={};
  for(int j=0;j<q;j++){
    int p=j<52?j:face[j].parent;
    sum[p]+=st[j].wt=exp(max(-45.,(margin[p]-st[j].price)/tmark));
  }
  for(int j=0;j<52;j++)cost+=tmark*log(sum[j]);
  double mass=0.;
  for(int j=0;j<q;j++){
    int p=j<52?j:face[j].parent;
    st[j].wt/=sum[p];
    if(j>=52){
      g->v[td+4*P+face[j].mark]-=st[j].wt*jump*face[j].sg[0];
      for(int l:owes[face[j].mark])g->v[rate+l]+=.5*priceScale*st[j].wt;
      g->v[curv+face[j].mark]-=st[j].wt*st[j].dt;
      mass+=st[j].wt;
    }
  }
  g->v[Q-2]=2*balance*x.v[Q-2]*(mass-2*least);
  g->v[Q-1]=2*balance*x.v[Q-1]*(2*most-mass);
  for(int j=0;j<q;j++){
   auto &f=face[j];auto&o=st[j];
   for(int l=0;l<3;l++){
    int m=l<f.len,e=f.e[l],u=td+2*m*P+e;
    auto &seg=m?T.lg:T.sh;
    g->v[hd+f.v[l]]+=hs*o.angle[l]*o.wt;
    double m1=0,m2=0;
    for(int k=0;k<n;k++){
     double v=o.wt*o.g[l][k];
     m1+=v*seg.v[k];m2+=v*seg.b[k];row[e].grad[m][k]+=v;
    }
    g->v[u]-=ts*f.sg[l]*m1;g->v[u+P]-=ts*f.sg[l]*m2;
   }
  }
  a=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++,a++)if(grade[a]>=4){
   for(int m=0;m<=int(active[a]);m++){
    auto &seg=m?T.lg:T.sh;
    for(int l=0;l<d;l++){
     double p=0;for(int k=0;k<n;k++)p+=row[a].grad[m][k]*seg.a[l+1][k];
     for(int k=0;k<r;k++){g->at(i,l,k)+=p*w.at(j,l,k);g->at(j,l,k)+=p*w.at(i,l,k);}
    }
   }
  }
  for(int i=0;i<N;i++)for(int l=0;l<d;l++)g->at(i,l,0)*=scl;
  return cost;
 }
 static constexpr int mm=7;
 Vec DX[mm],DG[mm];
 int evals=0;
 template<int n,int nb>
 double minimize(Vec &x,double tau,double tau2,int steps,double tol){
  double alpha[mm],rho[mm];
  Vec g,ng,dir,trial;
  double f=run<n,nb>(x,&g,tau,tau2),gscale=.1;
  int count=0;
  for(int iter=0;iter<steps;iter++){
   dir=g;dir.scale(-1);
   for(int i=count-1;i>=max(0,count-mm);--i){int k=i%mm;alpha[k]=rho[k]*DX[k].dot(dir);dir.add(-alpha[k],DG[k]);}
   dir.scale(gscale);
   for(int i=max(0,count-mm);i<count;++i){int k=i%mm;double beta=rho[k]*DG[k].dot(dir);dir.add(alpha[k]-beta,DX[k]);}
   double step=1,fnew=0,dot=g.dot(dir);
   if(dot>-1e-16)break;
   for(;;){
    trial=x;trial.add(step,dir);fnew=run<n,nb>(trial,&ng,tau,tau2);++evals;
    if(fnew<=f+1.e-4*dot*step)break;
    double next=-.5*dot*step*step/(fnew-f-dot*step);
    step=clamp(next,.1*step,.5*step);
    if(step<1e-12)return f;
   }
   int k=count%mm;
   DX[k].diff(trial,x);DG[k].diff(ng,g);
   double prod=DX[k].dot(DG[k]);
   if(prod>1e-16){rho[k]=1/prod;gscale=prod/DG[k].dot(DG[k]);++count;}else count=0;
   f=fnew;g=ng;x=trial;
   if(f< -tol)break;
  }
  return f;
 }
};
extern "C" int propose(const int*idx,double*data,double*margin,int warm,int phase,int turn,int least,int most){
 auto fit=make_unique<Fit>();
 Fit&A=*fit;A.init(idx);A.turn=.25*turn;A.least=least;A.most=most;
 Vec x{};
 if(warm)copy(data,data+Q,x.v);
 else{
  x.v[Q-2]=x.v[Q-1]=.08;
  mt19937 gen(42);normal_distribution<double>z;
  for(int i=0;i<N;i++){
   for(int l=0;l<d;l++)for(int k=0;k<r;k++)x.at(i,l,k)=k?.0075*z(gen):initLegendre[l]/scl;
   x.v[hd+i]=-.02/hs;
  }
 }
 switch(phase) {
    case 0:A.minimize<8,88>(x,.00003,.00008,640,.02);break;
    case 1:A.minimize<12,144>(x,.000003,.00001,1200,.015);break;
    case 2:A.minimize<16,200>(x,.000001,.000002,1080,.012);break;
    case 3:A.minimize<20,252>(x,.00000035,.000001,900,.010);break;
    case 4:A.minimize<24,288>(x,.00000012,.00000028,640,.005);break;
 }
 double m=A.run<32,704>(x,nullptr,0.,0.);
 copy(x.v,x.v+Q,data);
 margin[0]=-m;
 return A.evals;
}
