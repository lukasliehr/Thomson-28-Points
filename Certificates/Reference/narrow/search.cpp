/* Coefficients only. The proof checks each terminal box separately. */
#define DEPTH 24
#define RANK 26
#define TURN_FIT
#define CONTACT_TRIAL
#define PAIR_TRIAL
#define DISSECT
#define TRIM_WEIGHTS
#include "../matching/fit.cpp"
extern "C" void advance(const int *idx, const int *cuts, double *trial,
                        int phase) {
  int e = -1, b = -1;
  for (int i = 0; i < P; i++) {
    if (idx[i] == 5)
      e = i;
    if (idx[i] < 4)
      b = i;
  }
  if (e < 0 || b < 0)
    abort();
  // A nonedge as the second index contributes no face replacement.
  options = {{e, b}};
  auto search = make_unique<Fit>();
  auto &A = *search;
  A.init(idx);
  copy_n(cuts, P, flags);
  A.turn = .5;
  A.least = A.most = 1;
  Vec x;
  copy_n(trial, Q, x.v);
  switch (phase) {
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
  case 10:
    A.minimize<13, 148>(x, .0000011, .000004, 75, .006);
    break;
  case 11:
    A.minimize<17, 214>(x, .0000005, .0000012, 110, .005);
    break;
  default:
    abort();
  }
  copy_n(x.v, Q, trial);
}
