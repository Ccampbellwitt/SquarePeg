# Quantitative radial record constraints on the bilateral lower half

Conditional elementary geometry supplement to [bilateral lower-half markers](bilateral-lower-half-terminal-markers.md). All actual selected marks are retained; this is a pointwise consequence of their lying in the same terminal record hull, not a new continuation or degree comparison.

At a terminal radial record P from the shared endpoint S, put r=|P−S|>0, d=|R−P|=|Z−P|>0, translate P to 0 and rotate PR to the positive real axis. Write P−S=(a,b) in these coordinates. The record hull is contained in the closed disk of center S and radius r. All of R, Z, the selected U=d(x,y) on the lower unit semicircle, and the outer T=λd (λ>1) lie in that hull: at early records the nonzero exact old-X loop windings place Z,U,T in the short-arm hull and the paired X bracket places R there; at late records these D marks are on the prefix and the paired X's lie in its hull. Thus

    a²+b²=r²;
    2a≤−λd, 2b≤−d;
    x²+y²=1, y<0, 2(ax+by)≤−d.

These follow by expanding |P+w−S|²≤r² for each normalized vector w and dividing by its positive length. The two coordinate inequalities give

    (λd)²+d²≤4r²,

in particular d<√2 r. The angle-specific constraint also gives

    d²≤2r²(1+y).

Indeed a x+b(1+y)≤−d, so d²≤(ax+b(1+y))²; the identity (ax+b(1+y))²+(a(1+y)−bx)²=(a²+b²)(x²+(1+y)²) bounds this by 2r²(1+y). The normalized angle of U below PR is θ with y=−sin θ, so d/r≤√(2−2 sin θ). These inequalities hold at BOTH early and late record supports of the same selected row. In particular an asymptotically antipodal U to Z forces d/r→0, while a substantial d/r precludes that angular escape.

They do not exclude θ→0, a vanishing d/r, or a strictly exterior R at every scale. The scalar inequalities are submitted to Lean separately; they do not formalize the inherited winding and ordinary degree inputs. Lead derivation and Gauss independent check passed, elementary exact inequalities; no unrestricted proof.
