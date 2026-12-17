from refine import fit, sys

for task in sys.argv[1:]:
    a, top, D, N = task.split("-")
    m, s, r, q = map(int, a)
    fit(m, s, r, q, D=int(D), N=int(N), top=int(top), verbose=True)
