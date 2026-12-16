/* A central triangle. Its two long sides are at the positions other
   than root. Use the same signed turn twice and the same angle table. */
#include "../single/check.cpp"
struct Center {
    Bounds b;
    int pos,turn;
    wide scale;
    i64 tol,best=INT64_MAX,bottom=INT64_MAX;
    uint64_t count=0;

    int status(int i,int j,int k,int n) const {
        constexpr i64 K=1LL<<18;
        int xyz[3]={i,j,k};
        i64 lo[3],hi[3];
        for(int p=0;p<3;++p){
            int x=xyz[p]+(p==pos?0:NN);
            lo[p]=(b.T[x+n]*K)/b.den;
            hi[p]=(b.T[x]*K+b.den-1)/b.den;
        }
        auto prod=[](i64 *u){return 2*u[0]*u[1]*u[2];};
        auto sq=[](i64 *u){return K*(u[0]*u[0]+u[1]*u[1]+u[2]*u[2]);};
        const i64 lower=K*K*K+prod(lo)-sq(hi);
        const i64 upper=K*K*K+prod(hi)-sq(lo);
        constexpr i64 H=838*838, T=1000000-H;
        auto prod2=[](i64 *u){return 2*(K-u[0])*(K-u[1])*(K-u[2]);};
        if(wide(upper)*T<wide(H)*prod2(hi))return -1;
        if(wide(upper)*10000 < wide(441)*K*K*K) return -1;
        if(wide(lower)*10000 < wide(324)*K*K*K) return 0;
        return wide(lower)*T>=wide(H)*prod2(lo)?2:1;
    }
    i64 point(int i,int j,int k) const {
        int idx[3]={i,j,k};
        i64 sum=0;
        i64 side[3];
        for(int t=0;t<3;t++){
            sum+=b.p[t*NN+idx[t]];
            side[t]=t==pos?560*G+340*idx[t]:900*G+178*idx[t];
            if(t!=pos)idx[t]+=NN;
        }
        sum*=S;
        for(int t=0;t<3;t++){
            sum+=b.angle(idx[t],idx[(t+1)%3],idx[(t+2)%3],b.h[t]);
            if(t==pos || !turn)continue;
            i64 a=side[t],c=side[(t+1)%3],d=side[(t+2)%3];
            wide num= -wide(turn)*(a-890LL*G)*(c*c+d*d-a*a)*S*S;
            wide bot=8*wide(c)*d*1000*G;
            sum+=floor_div(num,bot);
        }
        return sum;
    }
    void visit(int i,int j,int k,int n,bool safe=false){
        bool can=safe;
        if(!safe){
            int c=status(i,j,k,n);
            if(c<0)return;
            can=c>0; safe=c>1;
        }
        if(can){
            i64 low=INT64_MAX;
            for(int x=i;x<=i+n;x+=n)
              for(int y=j;y<=j+n;y+=n)
                for(int z=k;z<=k+n;z+=n) {
                  i64 v=point(x,y,z);
                  low=std::min(low,v);
                  if((safe || status(x,y,z,0)>1) && v<best)best=v;
                }
            const i64 den=80LL*1000000*G*G;
            low-=i64((scale*n*n+den-1)/den);
            if(n==1 || low>=best-tol){bottom=std::min(bottom,low);count++;return;}
        }
        assert(n>1);
        for(int a:{0,n/2}) for(int d:{0,n/2}) for(int c:{0,n/2})
            visit(i+a,j+d,k+c,n/2,safe);
    }
};
extern "C" uint64_t central(const i64 *T,const i64 *V,const i64 *Y,const i64 *p,const i64 *h,
                             int pos,int turn,i64 tol,i64 curvature,i64 *value) {
    assert(pos>=0 && pos<3 && tol>0 && tol<=S*S);
    for(int k=0;k<3;++k)assert(-S<=h[k] && h[k]<=S);
    for(int k=0;k<3*NN;++k)assert(-8*S<=p[k] && p[k]<=8*S);
    assert(turn>=0 && turn<=8 && curvature>=0 && curvature<=60000);
    Center m{{T,V,Y,p,h,nullptr},pos,turn,wide(curvature)*340*340*S*S,tol};
    for(int i=0;i<=G;i+=G/8)for(int j=0;j<=G;j+=G/8)for(int k=0;k<=G;k+=G/8)
        if(m.status(i,j,k,0)>1)m.best=std::min(m.best,m.point(i,j,k));
    m.visit(0,0,0,G);
    assert(m.count && m.bottom!=INT64_MAX);
    *value=m.bottom;
    return m.count;
}
