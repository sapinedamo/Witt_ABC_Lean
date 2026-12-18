"""Optional integer search. Lean independently verifies all selected budgets."""
from itertools import permutations
import cupy as cp


def degree(m):
    return m*(3*m-1)//2


def sweep(row, t, scale, chosen, columns):
    assert all(t % m == 0 for m in row)
    assert sum(t - t//m for m in row) == 2*t + 2
    largest = max(row)
    deg = degree(largest)
    # The second summand is the one with the smaller threshold.
    discount = min((t - t//b) * (deg-degree(b))
                   for a,b,_ in permutations(row) if b <= a)
    k = cp.arange(1, 10001, dtype=cp.int64)[:, None]
    # D(p+t)=D(p)+2t+1. The excess of t(D+1) over (2t+1)p is
    # periodic, so the first positive representative gives the worst ratio.
    p = k + cp.arange(1, t+1, dtype=cp.int64)
    D = p + sum(p-p//m for m in row)//2
    excess = 1000*(t*(D+1)-(2*t+1)*p)
    needed = ((excess + p-1)//p).max(axis=1)[:, None]
    eps = cp.arange(1, 144, dtype=cp.int64)[None, :]
    ok = ((needed <= eps)
          & ((eps*k + 1000*scale)*(2*largest-1) <= 1000*k)
          & (deg*(1000*(2*t+1)+eps) <= 1000*(k+discount)))
    candidates = cp.flatnonzero(ok.any(axis=1))
    best = int(candidates.min().item()) + 1
    assert ok[best-1, chosen-1].item()
    # Recompute these integer inequalities on the host for the selected pair.
    W = 1000*(2*t+1) + chosen
    for q in range(best+1, best+t+1):
        Dq = q + sum(q-q//m for m in row)//2
        assert 2*q < Dq and 1000*t*(Dq+1) <= W*q
    assert (chosen*best + 1000*scale)*(2*largest-1) <= 1000*best
    assert deg*W <= 1000*(best+discount)
    a = sum(row)+1+4*columns
    c = 5*a
    x = 2000*best**8+2
    v = (x**(36*c+30)).bit_length()
    y = (128*8*81*(2*c)**4*x**64).bit_length()
    ba = 2+972*c+2*c*y
    bm = v+1+2*ba
    bl = (84*2+94+2000)*530*(200*(7+3*bm)+800)
    J = 2*(14+8*best.bit_length()+(bl+1+v)+1)+1
    top = ((J+1)**1000).bit_length()
    assert (J+1)**1000 < 2**top
    print(f"{row} k={best} W={W//1000}.{W%1000:03} columns={columns} a={a} "
          f"bits=({v},{y}) J={J} top={top//1000}.{top%1000:03}")


if __name__ == "__main__":
    print("CUDA", cp.cuda.runtime.getDeviceProperties(0)["name"].decode(), "CuPy", cp.__version__)
    print("Search per row: k=1..10000, epsilon=1..143 thousandths. Exploratory only.")
    for cols in (3, 2):
        sweep((3,3,4), 24, 72, 60, cols)
        sweep((2,4,5), 40, 128, 41, cols)
        sweep((2,3,7), 84, 288, 23, cols)
