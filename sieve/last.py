"""Price the remaining eight mixed representatives on the strengthened domains."""

from finish import (
    HERE,
    canonical,
    labels,
    certify,
    setup,
    require,
    np,
    sys,
    Path,
    tempfile,
    A,
    S,
    U,
)


def write(dest):
    old = np.load(HERE / "e900.npz", allow_pickle=False)
    data = {}
    for i in [19, 22, 23, 74, 91, 111, 162, 205]:
        data["c" + str(i)] = str(old["c" + str(i)].item())
        src = np.load(dest / f"strong{i}.npz")
        for k, scale, dt in [
            ("F", S, np.int32),
            ("h", A, np.int64),
            ("B", A, np.int64),
        ]:
            data[k + str(i)] = np.rint(src[k] * scale).astype(dt)
    np.savez_compressed(HERE / "extra.npz", **data)


def test(rows):
    with (
        tempfile.TemporaryDirectory() as work,
        np.load(HERE / "extra.npz", allow_pickle=False) as book,
    ):
        lib = setup(work)
        left = {canonical(r): r for r in rows}
        for width in [900, 885]:
            for i in [19, 22, 23, 74, 91, 111, 162, 205]:
                row = str(book["c" + str(i)].item())
                c = canonical(row)
                if c not in left:
                    continue
                F, h, B = [book[k + str(i)] for k in "FhB"]
                f = certify(
                    lib,
                    i,
                    F,
                    h,
                    B,
                    {},
                    7 * U * U // 10**6,
                    128,
                    width=width,
                    labels=labels(row),
                    crossing=True,
                )
                if f > 0:
                    del left[c]
            print("remaining through", width, len(left), flush=True)
            if width == 900:
                require(
                    left.keys()
                    == {
                        canonical(str(book["c" + str(i)].item())) for i in [19, 22, 205]
                    }
                )
            else:
                require(
                    left.keys()
                    == {canonical(str(book["c" + str(i)].item())) for i in [22, 205]}
                )


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    if len(sys.argv) > 2:
        write(dest)
    test((dest / "angular_left").read_text().splitlines())
