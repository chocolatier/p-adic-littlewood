"""Replay a binary cover over [0,1/2] with exact Python integers. No packages."""
import argparse
import hashlib
from math import isqrt
from pathlib import Path


def records(stream, digest):
    """Decode a byte n followed by the unsigned LEB128 encoding of d."""
    n = None
    d = shift = 0
    while block := stream.read(1 << 20):
        digest.update(block)
        for x in block:
            if n is None:
                n = x
            elif x >= 128:
                d |= (x - 128) << shift
                shift += 7
                if shift > 126:
                    raise ValueError("oversized d")
            else:
                if shift and x == 0:
                    raise ValueError("nonminimal d")
                yield n, d | (x << shift)
                n = None
                d = shift = 0
    if n is not None:
        raise ValueError("truncated record")


def check(p, E, stream, *, predecessor=False):
    if p < 2 or any(p % k == 0 for k in range(2, isqrt(p) + 1)) or E < 2:
        raise ValueError("expected a prime p and E >= 2")
    if predecessor and (p != 2 or E < 5):
        raise ValueError("the optional predecessor rule requires p=2 and E>=5")
    powers = [p**n for n in range(256)]
    digest = hashlib.sha256()
    a, b = 1, 2
    count = descents = 0
    for n, d in records(stream, digest):
        count += 1
        if a <= 0:
            raise ValueError("data after completion")
        t = powers[n]
        # Reconstruct c from the current right frontier. Even a wrong choice
        # of c cannot create a false positive, as both inequalities are tested.
        if d == 0:
            if n == 0:
                raise ValueError("invalid descent exponent")
            # At x=1/2 for odd p, take the lower of the two tied centres.
            c = (t*a + (b-1)//2)//b
            # c/(t+1) < a/b <= c/(t-1)
            lo, den = c, t+1
            covered = a*(t-1) <= b*c
            descents += 1
        else:
            c = (t*d*a + b//2)//b
            radius = 2 if predecessor and n == 0 and c % 2 and d % 2 else 1
            # (Ecd-radius)/(Etd²) < a/b <= (Ecd+radius)/(Etd²)
            lo, den = E*c*d-radius, E*t*d*d
            covered = a*den <= b*(lo+2*radius)
        if not covered or not lo*b < a*den:
            raise ValueError(f"gap or no progress at {count}, {a}/{b}, {n=}, {d=}")
        a, b = lo, den
    if a > 0:
        raise ValueError(f"incomplete cover, stopped at {a}/{b}")
    return dict(p=p, E=E, steps=count, descent=descents,
                approx=count-descents, sha256=digest.hexdigest())


if __name__ == "__main__":
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("E", type=int)
    parser.add_argument("cert", type=Path)
    parser.add_argument("--predecessor", action="store_true")
    args = parser.parse_args()
    with args.cert.open("rb") as source:
        result = check(args.p, args.E, source, predecessor=args.predecessor)
        if args.predecessor:
            result["predecessor"] = True
        print(json.dumps(result))
