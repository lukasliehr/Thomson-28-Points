#include "labels.cpp"
static constexpr int init[][5]={{0,0,1,2,2},{0,1,1,2,2},{0,0,1,1,2},{0,1,1,1,2},{1,1,1,1,1},{0,0,0,2,2},{2,2,2,2,2},{0,0,0,0,0}};
static Table prices[4];
static int ntable;
static uint64_t stats[8], hist[29][2],h7[29][2],h8[29][2];
void load(const char *file){
    ifstream f(file); int count;
    if(!(f>>count)||count<1||count>4)abort();
    ntable=count;
    for(int t=0;t<count;t++){
        int64_t data[169];
        for(auto &v:data)if(!(f>>v)||v<-(1LL<<52)||v>(1LL<<52))abort();
        prices[t].init(3,data);
    }
}
int sift(Graph &g){
    for(int i=0;i<N;i++)g.lab[i]=init[0][g.D[i]-4];
    if(g.eval(prices[0])>0)return 1;
    g.preprocess(prices[0]);
    for(int start=0;start<int(size(init));++start)for(int t=0;t<ntable;t++){
        for(int i=0;i<N;i++)g.lab[i]=init[start][g.D[i]-4];
        if(g.improve(prices[t],7*start)>0){
            if(g.eval(prices[t])<=0)abort();
            return 2+t;
        }
    }
    return 0;
}
#ifndef FAMILY
int main(int argc,char **argv){
    if(argc!=2)abort();
    load(argv[1]);
    string word,key;
    while(cin>>key){
        if(!(cin>>word)||key!="28"||word.size()!=183)abort();
        Graph g;
        int n4=0,n7=0,n8=0,n=0;
        for(char c:word) {
            if(c==','){n4+=n==4;n7+=n==7;n8+=n==8;n=0;}else ++n;
        }
        n4+=n==4;n7+=n==7;n8+=n==8;
        if(!g.read(word)){stats[6]++;continue;}
        int ans=sift(g);
        hist[n4][bool(ans)]++;h7[n7][bool(ans)]++;h8[n8][bool(ans)]++;stats[ans]++;
        if(!ans)cout<<key<<' '<<word<<'\n';
    }
    cout.flush(); if(!cin.eof()||!cout.good())abort();
    for(auto& row:{hist,h7,h8}){
        for(int i=0;i<=28;i++)if(row[i][0]+row[i][1])cerr<<i<<"/"<<row[i][0]<<"/"<<row[i][1]<<" ";
        cerr<<'\n';
    }
    cerr<<"survive, direct, improved, degree filter(6)";for(auto a:stats)cerr<<" "<<a;cerr<<'\n';
}
#endif
