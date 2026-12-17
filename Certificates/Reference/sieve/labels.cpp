#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <cstring>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
using namespace std;
constexpr int N=28,F=52;
using cost = int64_t;
struct Table {
    cost V[6],A[46656],base;
    int C, weight[6];
    void init(int R, const cost *data){
        C=R;
        if(C<2||C>6)abort();
        weight[0]=1;for(int j=1;j<6;j++)weight[j]=weight[j-1]*C;
        base=*data++;for(int i=0;i<C;i++)V[i]=*data++;
        int c2=C*C;
        for(int i=0;i<c2;i++)for(int j=i;j<c2;j++)for(int k=j;k<c2;k++){
           int t[3]={i,j,k};cost v=*data++;
           do A[t[0]+c2*(t[1]+c2*t[2])]=v;while(next_permutation(t,t+3));}
    }
};
struct Graph {
    int D[N], adj[N][N+1],face[F][6],lab[N],bestlab[N];
    int nf[N],inc[N][F],delta[N][F],idx[F];
    int order[N];
    bool read(const string &s){
        int i=0,j=0;
        for(char c:s){
            if(i>=N)abort();
            if(c==','){D[i++]=j;j=0;}
            else if(c>='a'&&c<='|'&&j<N)adj[i][j++]=c-'a';
            else abort();
        }
        if(i!=27)abort();D[i]=j;
        int n4=0,n=0, across[N][N];
        memset(across,-1,sizeof(across));
        for(int a=0;a<N;a++){
            if(D[a]>8||D[a]<4)return false;
            n4+=D[a]==4;
            adj[a][D[a]]=adj[a][0];
            for(int j=0;j<D[a];j++){
                int b=adj[a][j],c=adj[a][j+1];across[b][c]=a;
                if(a<b&&a<c){if(n>=52)abort();face[n][1]=a;face[n][3]=b;face[n++][5]=c;}
            }
        }
        if(n!=52)abort();
        for(auto& row:face){
            for(int k=0;k<6;k+=2){
                int d=across[row[(k+5)%6]][row[(k+3)%6]];
                if(d<0)abort(); row[k]=d;
            }
        }
        return n4<=8;
    }
    void preprocess(const Table &T){
        fill_n(nf,N,0);
        for(int r=0;r<F;r++)for(int j=0;j<6;j++){
            int i=face[r][j];
            if(nf[i]&&inc[i][nf[i]-1]==r)delta[i][nf[i]-1]+=T.weight[j];
            else {inc[i][nf[i]]=r;delta[i][nf[i]++]=T.weight[j];}
        }
        for(int i=0;i<N;i++)order[i]=i;
    }
    cost eval(const Table &T){
        cost sum=T.base;
        for(int i=0;i<N;i++)sum+=T.V[lab[i]];
        for(int r=0;r<F;r++){
            int z=0; for(int j=0;j<6;j++)z+=lab[face[r][j]]*T.weight[j];
            idx[r]=z;sum+=T.A[z];
        }
        return sum;
    }
    cost local(const Table &T,int i,int c){
        cost t=T.V[c];int grad=c-lab[i];
        for(int j=0;j<nf[i];j++)t+=T.A[idx[inc[i][j]]+grad*delta[i][j]];
        return t;
    }
    cost improve(const Table &T, int init,int rounds=12){
        cost curr=eval(T);
        for(int r=0;r<rounds;r++){
            bool diff=false;
            for(int h=0;h<N;h++){
                int i=(init+((r&1)?N-1-h:h))%N;
                int opt=lab[i];cost val=local(T,i,opt);cost orig=val;
                for(int c=0;c<T.C;c++)if(c!=lab[i]){
                    cost trial=local(T,i,c);if(trial>val){val=trial;opt=c;}
                }
                if(opt!=lab[i]){
                    diff=true;
                    for(int j=0;j<nf[i];j++) idx[inc[i][j]]+=(opt-lab[i])*delta[i][j];
                    lab[i]=opt;curr+=val-orig;
                }
            }
            if(!diff)break;
        }
        return curr;
    }
    cost solve(const Table &T,const int* init,int starts){
        cost best=INT64_MIN;
        for(int r=0;r<starts;r++){
            for(int i=0;i<28;i++){
                lab[i]=init[5*r+D[i]-4];
                if(lab[i]<0||lab[i]>=T.C)abort();
            }
            cost t=improve(T,r*7);
            if(t>best){best=t;copy_n(lab,28,bestlab);}
        }
        copy_n(bestlab,28,lab);
        if(best!=eval(T))abort();
        return best;
    }
};
extern "C" int batch(const char **words,int n,int C,const cost *data,const int *init,int starts,cost *out,int *labs){
    Table T;T.init(C,data);
    for(int r=0;r<n;r++){
        Graph G;
        if(!G.read(words[r]))return -1;
        G.preprocess(T);
        out[r]=G.solve(T,init,starts);
        copy_n(G.bestlab,28,labs+28*r);
    }
    return 0;
}
