"""Outward interval check of a local homogeneous upper-return model.

Not a square-free Jordan curve or the original starting-component problem.
"""
try:
    from mpmath import iv
except ModuleNotFoundError:
    import pytest
    pytest.skip("requires archive extras", allow_module_level=True)


def test_upper_chord_spiral():
    iv.dps = 40
    def I(a, b=None):
        return iv.mpf([a, b]) if b is not None else iv.mpf(a)

    def inside(x, l, h):
        assert x.a > I(l) and x.b < I(h)

    def arg(z):
        return iv.atan2(z.imag, z.real)

    phi = I("1.44")
    C = iv.mpc(1, 0)
    i = iv.mpc(0, 1)

    def A(t):
        return iv.exp(iv.mpc(1, -15)*t)

    def B(t):
        return (1+i)*A(t)-i

    def phase(z):
        return arg(z)+15*iv.ln(abs(z))

    def f(t):
        return phase(B(t))-phi+4*iv.pi

    assert f(I("-.919398")) > 0 > f(I("-.9193978"))
    t = I("-.919398", "-.9193978")
    a, b = A(t), B(t)
    q = b+C-a
    inside(phase(q), ".02576", ".02582")

    def U(x):
        return C+x*(a-C)

    def h(x):
        return phase(U(x))-phi+2*iv.pi

    assert h(I(".3425")) > 0 > h(I(".3427"))
    assert h(I("1.4935")) < 0 < h(I("1.4937"))
    y, w = U(I(".3425", ".3427")), U(I("1.4935", "1.4937"))
    for p, l, u in [(a,".39875",".39877"), (b,".54515",".54517"),
                    (w,".63147",".63163"), (y,".71530",".71549")]:
        inside(abs(p), l, u)

    def outer(p, u, j):
        assert abs(u).a > abs(p).b
        return -15*iv.ln(abs(u))+j*phi+arg(1-p/u)+(1-j)*2*iv.pi

    def inner(p, u, jp):
        assert abs(u).b < abs(p).a
        return -15*iv.ln(abs(p))+jp*phi+iv.pi+arg(1-u/p)

    def degrees(x):
        return x*180/iv.pi

    inside(degrees(inner(b,a,1)-outer(b,C,0)), "404.99", "405.01")
    inside(degrees(outer(a,b,1)-outer(a,C,0)), "269.99", "270.01")
    inside(degrees(inner(y,a,1)-outer(y,C,0)), "179.8", "180.2")
    inside(degrees(inner(w,a,1)-outer(w,C,0)), "359.8", "360.2")


def test_common_end_spiral_labels():
    import runpy
    from pathlib import Path
    script = Path(__file__).resolve().parents[1] / "research/2026-12-30-common-end-labels.py"
    runpy.run_path(str(script))
