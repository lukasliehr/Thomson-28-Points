/* Untrusted solver. Reuse the matching objective with compulsory diagonals
   and free turn multipliers, letting the low-resolution fit converge first. */
#define ROOTED
#define TURN_FIT
#define DEPTH 24
#define RANK 26
#define propose truncated_schedule
#include "../matching/fit.cpp"
#undef propose
extern "C" int deepen(const int *idx, double *data, double *margin, int phase,
                      int least, int most) {
  auto obj = make_unique<Fit>();
  Fit &A = *obj;
  A.init(idx);
  A.turn = .5;
  A.least = least;
  A.most = most;
  Vec x{};
  copy(data, data + Q, x.v);
  if (phase == 0)
    A.minimize<6, 64>(x, .00008, .00024, 720, .06);
  if (phase == 1)
    A.minimize<8, 88>(x, .00002, .000055, 1080, .025);
  if (phase == 2)
    A.minimize<11, 120>(x, .000006, .000014, 2400, .018);
  if (phase == 3)
    A.minimize<14, 152>(x, .0000012, .000003, 1800, .009);
  if (phase == 4)
    A.minimize<18, 208>(x, .00000035, .000001, 1250, .005);
  if (phase == 5)
    A.minimize<24, 312>(x, .00000010, .00000025, 920, .0028);
  if (phase == 6)
    A.minimize<31, 472>(x, .000000035, .000000092, 600, .0018);
  if (phase == 7)
    A.minimize<39, 752>(x, .000000012, .000000034, 480, .0012);
  if (phase == 8)
    A.minimize<11, 120>(x, .000006, .000014, 200, .018);
  if (phase == 9)
    A.minimize<14, 152>(x, .0000012, .000003, 225, .009);
  if (phase == 10)
    A.minimize<18, 208>(x, .00000035, .000001, 210, .005);
  if (phase == 11)
    A.minimize<24, 312>(x, .00000010, .00000025, 175, .0028);
  double m = phase <= 2 ? -A.run<35, 740>(x, nullptr, 0., 0.)
                        : -A.run<42, 840>(x, nullptr, 0., 0.);
  margin[0] = m;
  copy(x.v, x.v + Q, data);
  return A.evals;
}
