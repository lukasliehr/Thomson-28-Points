/* Numerical proposal on a prescribed count, using one signed price. */
#define ROOTED
#define TURN_FIT
#define DEPTH 24
#define RANK 26
#define DISSECT
#define propose truncated_schedule
#include "../matching/fit.cpp"
#undef propose
extern "C" int probe(const int *idx, const int *mask, double *data,
                     double *margin, int phase, int least, int most) {
  auto obj = make_unique<Fit>();
  Fit &A = *obj;
  A.init(idx);
  assign_side(mask);
  A.turn = .5;
  A.least = least;
  A.most = most;
  Vec x{};
  copy(data, data + Q, x.v);
  if (phase == 8)
    A.minimize<9, 96>(x, .000009, .00002, 480, .018);
  if (phase == 9)
    A.minimize<13, 136>(x, .000002, .000005, 720, .010);
  if (phase == 0)
    A.minimize<13, 136>(x, .000002, .000005, 115, .010);
  if (phase == 1)
    A.minimize<17, 208>(x, .00000055, .0000014, 160, .0055);
  if (phase == 2)
    A.minimize<25, 344>(x, .00000012, .0000003, 210, .0026);
  if (phase == 3)
    A.minimize<33, 528>(x, .000000035, .00000009, 245, .00175);
  if (phase == 4)
    A.minimize<41, 824>(x, .000000011, .00000003, 160, .0012);
  if (phase == 5)
    A.minimize<17, 208>(x, .00000055, .0000014, 520, .0055);
  if (phase == 6)
    A.minimize<25, 344>(x, .00000012, .0000003, 620, .0026);
  if (phase == 7)
    A.minimize<13, 136>(x, .000002, .000005, 25, .010);
  double m = (phase <= 0 || phase == 7) ? -A.run<25, 432>(x, nullptr, 0., 0.)
             : (phase <= 2 || phase == 5)
                 ? -A.run<37, 728>(x, nullptr, 0., 0.)
                 : -A.run<49, 1080>(x, nullptr, 0., 0.);
  margin[0] = m;
  copy(x.v, x.v + Q, data);
  return A.evals;
}
