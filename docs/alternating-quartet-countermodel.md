# Same-point endpoint model for a global alternating side quartet

**Status:** abstract parameter-cylinder obstruction only. Neither a Jordan realization nor a counterexample to the Square Peg conjecture. It tests the information retained by the side/diagonal projection comparisons and the crossing endpoint table, even with all four original strands continued together over the entire positive gap interval. No actual signed Jordan fiber degree is asserted.

## 1. Four continued parameter triples

Work on the parameter circle \(\mathbb R/\mathbb Z\), with one fixed traversal direction \(g\). Write a triangle's three parameter marks as \((x,y,z)\), using roles \(X,Y,Z\) with \(X-Y=i(Z-Y)\) in the actual geometric problem. Let \(0<h<1\), \(H(t)=t(1-t)\). The old I,E triangles use their ordered leg \(XY\) at gap \(h\); the new R0,R1 triangles use \(YZ\) at that same gap. For the four rows choose exactly

| Row | \(k\) | \(c_0\) |
|---|---:|---:|
| I | \(1/10\) | \(1/1000\) |
| R0 | \(1/5\) | \(1/20\) |
| E | \(3/10\) | \(1/500\) |
| R1 | \(2/5\) | \(7/100\) |

Hereafter \(H=H(h)\). For an old row set \(c=c_0\) and
\[
(x,y,z)=(kH,\ h+kH,\ h+(k+c)H).
\]
For a new row set \(c=c_0(1+h/100)\). Choose a single common \(\eta\in\{-1,+1\}\) for BOTH new rows, and put
\[
(x,y,z)=((k+\eta c)H,\ kH,\ h+kH).
\]
The case \(\eta=-1\) is the same triangle cyclic order as I,E; \(\eta=+1\) is its reverse. All three parameters lie in \((0,1)\), and are pairwise distinct: for the first order \(x<y<z\), for the second \(y<x<z\) (using \(cH<h\)). The common ordered side pair first feet are exactly \((1/10)H,(1/5)H,(3/10)H,(2/5)H\), in the strict alternating cyclic order I,R0,E,R1 for every \(h\). The four ordered main pairs are therefore distinct.

There is one continuous simultaneous four-row graph over \((0,1)\), compact connected over every compact positive gap band. At \(h\to0\) all triples have lifts tending to \((0,0,0)\). At \(h\to1\) the old rows tend to \((0,1,1)\), the new rows to \((0,0,1)\). Both ends therefore shrink at one and the same parameter \(p=0\bmod1\) for all four rows. In the notation of [crossing ends](crossing-ends.md), I,E use the indirect A/C row, same-order R rows use B/C; for reverse-order R, the lifts in their own order direction are \((-x,-y,1-z)\), giving B at the \(h\to0\) end and C at the \(h\to1\) end. No direct A/B crossing is needed.

## 2. Side-cylinder disjointness

Use first foot and forward gap in the common direction \(g\) for all projections. For each row project BOTH ordered legs \(XY\) and \(YZ\) into the side cylinder. Its main projection is \((kH(h),h)\), hence the four main images are pairwise disjoint.

The secondary side images are as follows, writing their own gap as \(q\).

- Old rows (YZ): \(q=cH(h)\) and first foot \(u=h+kH(h)\). In particular \(0<u<1\) and \(u\ge q/c\ge500q\).
- New rows, same order (XY): \(q=cH(h)\), \(u=(k-c)H(h)\), so \(u/q=k/c-1\).
- New rows, opposite order (XY): \(q=1-cH(h)\), \(u=(k+c)H(h)\), so \(u/(1-q)=k/c+1\).

All these first feet lie in \((0,1)\). At any gap \(q\), a main first foot is at most \((2/5)q(1-q)\). Both old returns are strictly above that bound. The distinct new ratios \(k/c-1\) lie respectively in \([,2.96,3\,]\) and \([,4.65,4.72\,]\); the opposite-order ratios are exactly these plus two. Each interval is strictly above \(2/5\). Thus neither new return intersects a main image. In the same-order case new ratios are below 500, so old and new returns cannot intersect; in the opposite-order case their gap ranges are disjoint (old below \(1/100\), new above \(99/100-1/100\)). The two new returns are disjoint by their separated ratio intervals. To see that the two old returns are disjoint, compare at a common first foot \(u=h+kH(h)\). The identity
\[
H(u)=H(h)(1+k(1-h))(1-kh)
\]
gives \(1-k\le H(u)/H(h)\le1+k\). Therefore the I-return gap divided by \(H(u)\) is at most \((1/1000)/(9/10)=1/900\), whereas the E-return gap divided by \(H(u)\) is at least \((1/500)/(13/10)=1/650\).

Moreover each main projection is injective in \(h\). Each old return is injective since \(h+kH(h)\) is strictly increasing. Each new return is injective because its displayed ratio is strictly decreasing in \(h\); two identical pair coordinates would have the same ratio. This avoids a spurious model where the same secondary ordered leg is supplied twice with different third marks.

Thus all eight side images are pairwise disjoint in the open cylinder and individually injective. In particular assigning either of the two possible prediction signs to each R row cannot create a prohibited crossing between distinct ray labels. Each row can keep its assigned sign and order throughout its full continuation.

## 3. Diagonal-cylinder disjointness including reversal

For each row let \(d=z-x\), the common-direction forward gap of XZ. Thus \(d=h+cH(h)\) in every old row, and \(d=h-\eta cH(h)\) in a new row. In every case \(d\) is strictly increasing from zero to one: \(|(cH)'|\le c_{\max}+c'_\max/4<1\). Each XZ image is \((x,d)\) with \(0<x<1-d\). This last inequality follows from \(z<1\).

With \(d=h\pm cH(h)\),
\[
1-c_{\max}\le H(d)/H(h)\le1+c_{\max}.
\]
The first-foot ratios \(x/H(d)\) therefore lie in the following closed intervals; the given decimal endpoints are exact finite rationals, not floating-point tolerances.

| Row | same-order new rows | opposite-order new rows |
|---|---|---|
| I | \([.1/1.001,.1/.999]\) | same |
| R0 | \([.1495/1.0505,.15/.9495]\) | \([.25/1.0505,.2505/.9495]\) |
| E | \([.3/1.002,.3/.998]\) | same |
| R1 | \([.3293/1.0707,.33/.9293]\) | \([.47/1.0707,.4707/.9293]\) |

In either column these four intervals are strictly separated in the displayed order, by direct cross multiplication. At each common diagonal gap the four XZ first feet are therefore distinct. Their reversed ZX images have coordinates \((x+d,1-d)\). At a fixed gap \(q\) the XZ first feet are all in \((0,1-q)\), while the reversed ZX first feet are in \((1-q,1)\), since they are \((1-q)+x(1-q)\). The latter are pairwise distinct by the XZ separation at gap \(1-q\). Consequently all eight diagonal images are pairwise disjoint, individually injective, and the reversal involution is respected exactly. Changing the common parameter direction in either chart sends \((u,q)\) to \((-u\bmod1,1-q)\), preserving every disjointness. No claim is needed about extra reversed side projections not among the two actual side rays in the crossing-ends table.

## 4. Scope and phase compatibility

Even the bare continuous phase-map winding requirement can be added abstractly. For any fixed odd integer \(m\), the finite union of the eight selected side images is relatively closed in the open side cylinder (their only omitted endpoints lie on its rims). The images are disjoint and their first coordinates have the continuous lift just displayed. On each image prescribe the bounded continuous reading \(r=\theta_j-mu\), where \(\theta_j\) is any fixed real angle in turns representing its assigned side ray. Extend \(r\) continuously over the cylinder by Tietze extension. The abstract phase \(\exp(2\pi i(mu+r))\) then has generator winding \(m\) and the prescribed rays on the selected images. Additional ray roots are allowed.

Similarly the paired diagonal projections carry a degree-zero phase compatible with the diagonal swap \(\iota(u,d)=(u+d\bmod1,1-d)\): choose real ray representatives satisfying \(\theta(\iota v)=1/4-\theta(v)\) exactly on the selected images (for XZ with positive prediction use \(1/4\), with negative prediction \(-1/4\); for ZX use respectively \(0\), \(1/2\)). Extend to a real \(a\), then use \((a+1/4-a\circ\iota)/2\) as the global real angle. Its exponential satisfies the reflection identity and has winding zero. These constructions only assign abstract phase values; they do not establish a physically induced signed-distance map or projected fiber degree.

**Conclusion.** Full-band connected cyclic alternation of the four main leg feet, the endpoint table including simultaneous access to the same shrinking parameter at both rims, each actual role's strict parameter order, all cross-ray side/diagonal disjointness, and even the abstract generator winding numbers alone are compatible. The model also keeps the ordered pair-to-triple incidence injective on each individual strand. The missing ingredient is metric realization by one Jordan curve, the relation of its two geometric test maps, and the actual indexed joint weights and winding-label constraints. The selected positive triangles of the research theorem have these additional properties, unlike this parameter model. Nothing here proves they can follow the displayed paths, or recovers a fourth boundary contact at positive physical size.

Euclid, independent endpoint-order audit; paper and exact rational inequalities only.
