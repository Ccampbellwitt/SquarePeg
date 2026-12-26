#!/usr/bin/env python3
"""Pass 47: common-winding pocket coupling.

Float exploration (not exact arithmetic, not a Lean proof).
The pinch loop (gap contact -> far contact arc plus segment
return) has winding difference zero at same-level contacts
(pass 45); this script checks the common value
w = winding around P = winding around P*R.

Findings:
* Designs (split-lobe, best hill-climb): w = 1, complementary
  loop 0, far contact before gap contact (pass 45 script).
* Toy Jordan bay polygons with the same contact order
  tau_u < tau_v and total winding 1 around both predictions
  realize both w = 1 (bay opening upward, arc u->v is the long
  way around) and w = 0 (bay opening downward, arc u->v is the
  short way around the bay tip).  So Jordan + contact order +
  total winding do not determine w; which side the arc passes
  does.  The toys do not satisfy the package marks/NoExtra.
* A non-simple spiral closed curve with total winding 1 around
  P has pinch winding w = 2 and complementary winding -1:
  the bound w in {0,1} needs the Jordan-loop input, it is not
  a consequence of the winding sum w + w' = 1 alone.
"""
import cmath
import importlib.util
import math
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "pll", Path(__file__).with_name(
        "2026-12-25-pinch-loop-linking.py"))
pll = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pll)


def wind(loop, z):
    total = sum(cmath.phase((b - z) / (a - z))
                for a, b in zip(loop, loop[1:] + loop[:1]))
    return total / (2 * math.pi)


# Toy bay polygons.  P=(0,0), PR=(2,0); segment contacts
# u=(0.8,0) tau=0.4, v=(1.2,0) tau=0.6 in both.
P0, PR0 = 0j, 2 + 0j
U, V = 0.8 + 0j, 1.2 + 0j

# Bay opening upward: region is the rectangle minus the slit
# [0.8,1.2]x[0,2].  Boundary CCW starting at u: up the bay
# wall, around the rectangle the long way, down to v, then
# along the slit bottom back to u.  Arc u->v is long.
top_arc = [U, 0.8 + 2j, -2 + 2j, -2 - 2j, 3 - 2j, 3 + 2j,
           1.2 + 2j, V]
top_comp = [V, U]  # slit bottom, degenerate return
top_full = top_arc[:-1] + [U]

# Bay opening downward: rectangle minus [0.8,1.2]x[-2,0].
# Boundary CCW starting at u: along the slit top to v first
# (short arc), then down and around the long way back to u.
bot_arc = [U, V]
bot_comp = [V, 1.2 - 2j, 3 - 2j, 3 + 2j, -2 + 2j, -2 - 2j,
            0.8 - 2j, U]
bot_full = bot_arc[:-1] + bot_comp[:-1] + [U]

for name, arc, comp, full in [
        ("top-bay", top_arc, top_comp, top_full),
        ("bottom-bay", bot_arc, bot_comp, bot_full)]:
    w_p, w_pr = wind(arc, P0), wind(arc, PR0)
    c_p, c_pr = wind(comp, P0), wind(comp, PR0)
    f_p, f_pr = wind(full, P0), wind(full, PR0)
    print(f"{name}: tau_u=0.4 tau_v=0.6 pinch wind "
          f"P={w_p:.3f} PR={w_pr:.3f} complementary "
          f"P={c_p:.3f} PR={c_pr:.3f} full P={f_p:.3f} "
          f"PR={f_pr:.3f}")
    assert abs(f_p - 1) < 1e-9 and abs(f_pr - 1) < 1e-9
    assert abs(w_p + c_p - 1) < 1e-9
    assert abs(w_p - w_pr) < 1e-9  # common value

assert abs(wind(top_arc, P0) - 1) < 1e-9
assert abs(wind(bot_arc, P0) - 0) < 1e-9

# Non-simple spiral: arc u->v spirals twice around P from
# radius 0.8 to 1.6 (both endpoints on the segment), the
# complementary arc spirals back once clockwise.  Total
# winding around P is 1, pinch winding is 2.
def spiral(a0, a1, r0, r1, n=400):
    return [complex((r0 + (r1 - r0) * i / n)
                    * math.cos(a0 + (a1 - a0) * i / n),
                    (r0 + (r1 - r0) * i / n)
                    * math.sin(a0 + (a1 - a0) * i / n))
            for i in range(n + 1)]

sp_arc = spiral(0, 4 * math.pi, 0.8, 1.6)
sp_comp = spiral(0, -2 * math.pi, 1.6, 0.8)
sp_full = sp_arc[:-1] + sp_comp[:-1] + [sp_arc[0]]
w_sp, c_sp, f_sp = (wind(sp_arc, P0), wind(sp_comp, P0),
                    wind(sp_full, P0))
print(f"spiral (non-simple): pinch wind P={w_sp:.3f} "
      f"complementary P={c_sp:.3f} full P={f_sp:.3f}")
assert abs(w_sp - 2) < 1e-6 and abs(c_sp + 1) < 1e-6
assert abs(f_sp - 1) < 1e-6

# Designs, via the pass-45 script machinery.
split = [(t, p) if i != 3 else (.40, (0.45, 0.35))
         for i, (t, p) in enumerate(pll.ds.SPLIT)]
for name, verts in [('best', pll.sc.best),
                    ('split-lobe', split)]:
    cs = pll.contacts(verts)
    gap = [c for c in cs if .5 < c[0] < .6]
    far = [c for c in cs if .6 < c[0] < 1.5]
    assert len(gap) == 1 and len(far) == 1
    (u, tau_u, _), (v, tau_v, _) = gap[0], far[0]
    loop = pll.arc_pts(verts, u, v)
    comp = pll.arc_pts(verts, v, u + 1)
    w = wind(loop, pll.P)
    print(f"{name}: tau_v={tau_v:.4f} < tau_u={tau_u:.4f} "
          f"common wind={w:.3f} complementary="
          f"{wind(comp, pll.P):.3f}")
    assert tau_v < tau_u and abs(w - 1) < 1e-6

print("common-winding checks passed")
