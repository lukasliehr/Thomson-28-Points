/* Numerical proposal only. Keep the angular grid fixed while fitting the
   24-degree, rank-26 coefficients. The verifier checks the continuous domain. */
#define DEPTH 24
#define RANK 26
#ifdef FULL
#define Fit FullFit
#define Tables FullTables
#else
#define CONTACT_LIMIT
#endif
#include "../fan/fit.cpp"
extern "C" double deep(const int *idx,double*data,int phase,int turn,int lower,int upper){
    auto f=std::make_unique<Fit>();
    f->init(idx);
    f->turn=.25*turn;f->least=lower;f->most=upper;
    Vec x;
    copy_n(data,Q,x.v);
    switch(phase){
    case 0:f->minimize<8,88>(x,.00003,.00008,720,.022);break;
    case 1:f->minimize<12,144>(x,.000003,.00001,1200,.018);break;
    case 2:f->minimize<16,200>(x,.000001,.000002,1080,.018);break;
    case 3:f->minimize<20,252>(x,.00000035,.000001,900,.010);break;
    case 4:f->minimize<24,288>(x,.00000012,.00000028,640,.005);break;
    }
    copy_n(x.v,Q,data);
    return -f->run<32,704>(x,nullptr,0.,0.);
}
