from common import mesh, run, np
import pair, pent, colors, json, sys


def solve(code):
    if code == 3:
        L = 9
        v = run(mesh(0.012, L), 3)
        v[L] -= 0.00001
        v[L + 1 : L + 5] -= [0.006, 0.002, 0.006, 0.007]
    elif code == 2:
        L = 13
        v = pair.sd(mesh(0.009, L))
        v[L] -= 0.000006
        v[L + 1 : L + 5] -= [0.002, 0.003, 0.00036, 0.002]
    elif code in (41, 42):
        a, b = (0.56, 1.02) if code % 10 == 1 else (1.02, 1.16)
        L = 13
        val, v = pent.run(mesh(0.01, L), code // 10, 5, a, b, verbose=False)
        print("pent", code, val)
        print("ends", code, v[-2:])
        v = v[:-2]
        v[L] -= 0.000003
        v[L + 1 : L + 5] -= [0.0005, 0.00012, 0.00065, 0.00065]
    elif code == 7:
        L = 15
        v = colors.run(mesh(0.007, L), code, verbose=False)
        v[:L] += 3e-8
        v[2 * L : 3 * L] += 3e-8
        v[3 * L : 3 * L + 3] -= 8e-7
        v[3 * L + 3 : 3 * L + 5] -= [0.00012, 0.00012]
    else:
        raise ValueError(code)
    open(f"separators/cert{code}.json", "w").write(
        json.dumps(np.rint(v * 1e11).astype(int).tolist()) + "\n"
    )


if __name__ == "__main__":
    for code in map(int, sys.argv[1:]):
        solve(code)
