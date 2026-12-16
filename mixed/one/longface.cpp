/* Replace two face bounds of the .90 verifier. A designated edge has an independent chord grid. */
#include "../../maps/angles.cpp"
struct Marked {
    Bounds b;
    const i64 *special;
    int pos;
    int low0,high0,turn;
    i64 best=INT64_MAX, bottom=INT64_MAX, tol;
    uint64_t count=0;

    // D=absolute determinant. Floors and ceilings at K=2^18.
    int status(int i,int j,int k,int n) const {
        constexpr i64 K=1LL<<18;
        int xyz[3]={i,j,k};
        xyz[pos]+=G+1;
        i64 lo[3],hi[3];
        for(int p=0;p<3;++p){
            int x=xyz[p];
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
        for(int t=0;t<3;t++)
            sum+= t==pos ? special[idx[t]] : b.p[t*(G+1)+idx[t]];
        wide correction=0;
        if(turn) {
           const i64 den=1000*G;
           i64 a=low0*G+(high0-low0)*idx[pos];
           i64 c=560*G+340*idx[(pos+1)%3];
           i64 d=560*G+340*idx[(pos+2)%3];
           wide num= -wide(turn)*(a-890LL*G)*(c*c+d*d-a*a)*S*S;
           wide bot=8*wide(c)*d*den;
           correction=num/bot - (num<0);
        }
        idx[pos]+=G+1;
        for(int t=0;t<3;t++){
            i=idx[t]; j=idx[(t+1)%3]; k=idx[(t+2)%3];
            if(t==0) sum*=S;
            sum+=b.angle(i,j,k,b.h[t]);
        }
        return sum+i64(correction);
    }
    void visit(int i,int j,int k,int n,bool safe=false){
        if(i+n<=b.box[0] || i>=b.box[1] || j+n<=b.box[2] || j>=b.box[3] || k+n<=b.box[4] || k>=b.box[5])return;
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
                  if((safe || status(x,y,z,0)>1) && x>=b.box[0] && x<=b.box[1] && y>=b.box[2] && y<=b.box[3] && z>=b.box[4] && z<=b.box[5])best=std::min(best,v);
                }
            const i64 den=8LL*1000000*G*G;
            low-=i64((wide(3)*200*340*340*S*S*n*n+den-1)/den);
            if(n==1 || low>=best-tol){bottom=std::min(bottom,low);count++;return;}
        }
        assert(n>1);
        for(int a:{0,n/2}) for(int d:{0,n/2}) for(int c:{0,n/2})
            visit(i+a,j+d,k+c,n/2,safe);
    }
};
extern "C" i64 marked(const i64 *T,const i64 *V,const i64 *Y,const i64 *p,const i64 *h,const i64 *box,
                       const i64 *v,int pos,int low0,int high0,int turn,i64 tol,uint64_t *leaves){
    assert(pos>=0 && pos<3 && tol>0 && tol<=S*S);
    for(int k=0;k<3;++k){
        assert(-S<=h[k] && h[k]<=S);
        assert(0<=box[2*k] && box[2*k]<box[2*k+1] && box[2*k+1]<=G);
    }
    for(int k=0;k<3*(G+1);++k)assert(-8*S<=p[k] && p[k]<=8*S);
    for(int k=0;k<=G;++k)assert(-8*S<=v[k] && v[k]<=8*S);
    assert(low0>=900 && low0<high0 && high0<=1092 && turn>=0 && turn<=8);
    Marked m{{T,V,Y,p,h,box},v,pos,low0,high0,turn}; m.tol=tol;
    for(int i=0;i<=G;i+=G/8)for(int j=0;j<=G;j+=G/8)for(int k=0;k<=G;k+=G/8)
        if(m.status(i,j,k,0)>1)m.best=std::min(m.best,m.point(i,j,k));
    m.visit(0,0,0,G);
    assert(m.count && m.bottom!=INT64_MAX);
    *leaves=m.count;
    return m.bottom;
}
