/* Numerical proposals for fixed sets of pairs. */
#define DEPTH 24
#define RANK 26
#define TURN_FIT
#define CONTACT_TRIAL
#define PAIR_TRIAL
#define DISSECT
#include "../matching/fit.cpp"
extern "C" double fit_set(const int *idx, const int *pairs, int count,
                          double *trial, int phase) {
  set_pairs(pairs, count);
  auto search = make_unique<Fit>();
  auto &A = *search;
  A.init(idx);
  A.turn = .5;
  A.least = A.most = 2;
  Vec x;
  copy_n(trial, Q, x.v);
  switch (phase) {
#ifdef TRIM_WEIGHTS
  case 0:
    A.minimize<9, 96>(x, .000012, .000038, 220, .025);
    break;
  case 1:
    A.minimize<13, 148>(x, .000002, .000005, 320, .012);
    break;
  case 2:
    A.minimize<17, 214>(x, .0000005, .0000012, 350, .005);
    break;
  case 3:
    A.minimize<25, 368>(x, .00000011, .0000003, 325, .0028);
    break;
  case 4:
    A.minimize<33, 528>(x, .00000004, .00000015, 220, .0018);
    break;
  case 5:
    A.minimize<41, 752>(x, .000000014, .00000004, 180, .0012);
    break;
  case 6:
    A.minimize<9, 96>(x, .000012, .000038, 980, .025);
    break;
  case 7:
    A.minimize<13, 148>(x, .000002, .000005, 1250, .012);
    break;
  case 8:
    A.minimize<17, 214>(x, .0000005, .0000012, 850, .005);
    break;
  case 9:
    A.minimize<25, 368>(x, .00000011, .0000003, 710, .0028);
    break;
#else
  case 15:
    A.minimize<6, 64>(x, .00008, .00024, 720, .06);
    break;
  case 16:
    A.minimize<8, 88>(x, .00002, .000055, 1080, .025);
    break;
  case 17:
    A.minimize<11, 120>(x, .000006, .000014, 2400, .018);
    break;
  case 18:
    A.minimize<14, 152>(x, .0000012, .000003, 1800, .009);
    break;
  case 19:
    A.minimize<18, 208>(x, .00000035, .000001, 1250, .005);
    break;
  case 20:
    A.minimize<24, 312>(x, .00000010, .00000025, 920, .0028);
    break;
  case 21:
    A.minimize<31, 472>(x, .000000035, .000000092, 600, .0018);
    break;
  case 22:
    A.minimize<39, 752>(x, .000000012, .000000034, 480, .0012);
    break;
#endif
  default:
    abort();
  }
  copy_n(x.v, Q, trial);
#ifdef TRIM_WEIGHTS
  if (phase == 0 || phase == 1 || phase == 6 || phase == 7)
    return -A.run<25, 368>(x, nullptr, 0., 0.);
  return -A.run<45, 976>(x, nullptr, 0., 0.);
#else
  return -A.run<49, 1072>(x, nullptr, 0., 0.);
#endif
}
