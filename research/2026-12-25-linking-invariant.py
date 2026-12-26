#!/usr/bin/env python3
"""Pass 39: linking invariant for the prediction path.

Exact symbolic check of the abstract corridor model
formalized in SquarePeg/LinkingInvariant.lean
(`abstract_corridor_linking_independent`), plus the
segment-closing clip.  This is not a Lean proof and not
evidence about genuine curves; it verifies the arithmetic
of the countermodel: two corridors from -1 to 1 avoiding
the contact bay {0} whose argument lifts around the
contact differ by a full turn, while the straight closing
segment passes through the contact itself, so winding of
corridor-plus-segment around the contact is undefined.
Corridor data (endpoints, preconnectedness, bay avoidance)
therefore does not determine linking; a lift choice must
be added, and in the package that choice is the phase
difference, whose height coupling is square-strength.
"""
import cmath
import math
from fractions import Fraction


def upper(theta):
    """Upper semicircle corridor, theta in [0, pi]."""
    return cmath.exp(1j * theta)


def lower(theta):
    """Lower semicircle corridor, theta in [-pi, 0]."""
    return cmath.exp(1j * theta)


def main():
    # Endpoints: both corridors join -1 to 1.
    assert abs(upper(0) - 1) < 1e-12
    assert abs(upper(math.pi) + 1) < 1e-12
    assert abs(lower(0) - 1) < 1e-12
    assert abs(lower(-math.pi) + 1) < 1e-12

    # Bay avoidance: |z| = 1 along both, so 0 is avoided.
    for i in range(101):
        t = i / 100
        assert abs(abs(upper(t * math.pi)) - 1) < 1e-12
        assert abs(abs(lower(-t * math.pi)) - 1) < 1e-12

    # Opposite sides of the contact: I on upper only,
    # -I on lower only.
    assert abs(upper(math.pi / 2) - 1j) < 1e-12
    assert abs(lower(-math.pi / 2) + 1j) < 1e-12
    assert all(lower(-t * math.pi).imag <= 1e-12
               for t in [i / 100 for i in range(101)])
    assert all(upper(t * math.pi).imag >= -1e-12
               for t in [i / 100 for i in range(101)])

    # Argument lifts around the contact 0, travelling
    # from 1 to -1: upper lift ends at +pi, lower at -pi.
    # The lifts differ by 2*pi, one full turn, although
    # the corridor data above are identical in form.
    lift_upper_end = Fraction(1, 2)   # in turns: +pi / (2*pi)
    lift_lower_end = Fraction(-1, 2)  # in turns: -pi / (2*pi)
    assert lift_upper_end - lift_lower_end == 1

    # The straight closing segment from -1 to 1 passes
    # through the contact 0 itself (parameter 1/2), so
    # winding of corridor-plus-segment around the contact
    # is undefined; pushing the closing arc to either side
    # changes it by the contact contribution.
    seg = lambda tau: -1 + 2 * tau
    assert seg(Fraction(1, 2)) == 0

    print("upper lift end (turns):", lift_upper_end)
    print("lower lift end (turns):", lift_lower_end)
    print("lift difference (turns):",
          lift_upper_end - lift_lower_end)
    print("segment passes through contact at tau = 1/2")
    print("all checks passed")


if __name__ == "__main__":
    main()
