# Reverse-order diagonal return at the earlier pocket support

Conditional paper refinement of the after-order alternative in the high-face pocket projection (#313 stack). Derived by audit_retarget; Gauss independently passed both the fixed-support obstruction and complete free projection, retaining the exceptional b=1 wall. No unrestricted proof or Lean verification. This excludes a positive-size adjacent-cell collision in a fixed-support retarget and gives a further exact projection. The exceptional zero-weight support wall is retained explicitly.

## Fixed-support reverse u-box

Use the complete odd fixed-P=A after-order high row from the high-face dichotomy. The directed adjacent support-free cells are J_X=(A,S), J_Z=(S,B), with M in J_X, Z,Y in J_Z and Z<Y. The actual cyclic order is P,M,Z,Y, P=A. Its narrow-right actual triangle P,M,Z has true windings in those roles (0,a,b), a=-b!=0. The reverse geometric triangle M,Z,Y has true windings (0,1,0) (actual positive cyclic order, negative geometric orientation; triangle sum 1). The reverse triangle P,Z,Y has true windings (0,1-b,b). All are retained.

Put v=Z-P and normalize by v/i, so the geometry reads

```
P=0, Z=i, M=u+i(1-u), Y=t+i,
0<u<=1, t>=1.
```

Equivalently M=P+(1-u)v-iu v, Y=Z-it v. Use two complex actual shape residuals in the three actual vertex parameters and u,t (five real variables, four rows), retaining the exact triangle labels above, fixed cells and actual order. At u=1,t>1 this is exactly the odd after-order high entry (square triangle right P, Y beyond its missing corner along ZY). At all u>0,t>=1 the signed determinants of P,M,Z, M,Z,Y, P,Z,Y are respectively +u, -tu, -t times |v|²; all used observer chords miss their observers. Thus their exact labels are locally constant. M,Z wide by the true P,M,Z labels; Y wide by n_Y=b of P,Z,Y, so cell walls clear on positive shape bands. P=A remote from closure J_Z gives |v|>=delta>0, and t|v|=|Y-Z|<=diam(Gamma), hence a finite t bound.

**The potentially adjacent M=Z wall at u=0 is impossible at this fixed support cut, although cyclic order alone no longer excludes it.** If u_j->0, take a compact subsequence. M,Z coalesce at the common support S of the two fixed cell closures. Hence v->S-A!=0 and t->t_*>=1. The limiting Y would be

```
Y_* = S - i t_* (S-A).
```

The hull mouth AS is directed in the positive convex-hull orientation, so H is in its closed LEFT halfplane. This Y_* is strictly in its RIGHT halfplane, contrary to Y_* in H. This only uses the actual fixed P=A and actual shape equation; do not claim the same obstruction for arbitrary free P.

All other collision and label walls clear by positive normalized geometry. Compact mod-two boundary balance leaves only u=1 and t=1 faces; their intersection is the actual square forbidden by the working hypothesis. Thus the **complete t=1 row with 0<u<1, actual reverse order P,M,Z,Y, is odd**. This is not contact at u=1.

## Exact diagonal fiber and free reverse triangle

At t=1, consider every fixed actual reverse true square triangle P,Z,Y (right at Z, actual order P,Z,Y, geometric orientation negative), P=A, Y,Z in J_Z with Z<Y, true labels

```
(n_P,n_Z,n_Y)=(0,1-b,b).
R=P+Y-Z.
```

For M in J_X on strict open ZR, define the same genuine loop states

```
ell1(m)=wind(Z->Y+YZ;m),
ell2(m)=wind(Z->P+PZ;m).
```

The complete split-label fiber is exactly ell1=0, ell2=a. Indeed P,M,Z positive triangle has n_P=0 by support, n_M=ell2=a, giving i1=wind(P->M+MP;Z)=b. The reverse triangle M,Z,Y has n_M=ell1=0. Its Z-label is wind(Y->M+MY;Z)=n_Z(P,Z,Y)+i1=1-b+b=1: split at P, and the geometric triangle YPM misses Z (in normalized coordinates only P has x=0, while Z=(0,1)). The negative-geometric triangle sum is 1, hence its remaining Y-label is 0. Conversely the retained subtriangle labels yield those true base labels by the same splitting and sum rules. These comparisons use only genuine triangles P,M,Z and M,Z,Y, not the triangle P,M,Y (which can become collinear at u=1/2).

On closed D_X intersected with the ray ZR, ell1/ell2 are continuous integer labels. The actual arcs Z->Y and Z->P avoid D_X except possible A/S; straight closure chords YZ and PZ miss the open ray. At any possible mouth hit the observer is supporting and both genuine loop indices are zero, so ell2=a!=0 excludes it (even if R were outside H). Z outside closed D_X, R missing actual by square exclusion. The same compact interval / cylinder degree argument for pocket-sheet parity gives odd exact marker fiber precisely when R is in int D_X and its state is (0,a); all internal interval endpoints outside D_X cancel.

At exterior R in D_X put

```
q_P=wind(Z->Y+YZ;R),
q_Z=wind(Y->P+PY;R),
q_Y=wind(P->Z+ZP;R).
```

Then ell1(R)=q_P and ell2(R)=-q_Y (complementary actual arcs, opposite closing chords, and exterior total winding zero). Also q_P+q_Z+q_Y=0, since the predicted rectangle corner R is outside the true geometric triangle and outside the Jordan interior. Thus the state condition is exactly

```
q=(q_P,q_Z,q_Y)=(0,-b,b)=n-(0,1,0).
```

Full scalar graph localization and iterated mod-two degree project the odd t=1 marked row onto an **odd fixed-P=A FREE reverse true square-triangle row** with precisely these true/predicted labels, actual Y,Z in J_Z with Z<Y, R in exterior pocket D_X. No unweighted bare-n union is asserted. The fixed-A projected positive bands are compact even when b=1: Z cannot approach S, for Y=Z-i(Z-A) would violate the mouth support inequality at S as above; Z cannot approach B while Z<Y in J_Z and |Y-Z|=|Z-A| has a positive floor. Y stays wide by b. Other walls clear.

## Global release: nonzero Z label case and exceptional wall

If b!=1, release P retaining only the actual reverse true square triangle/order, fixed J_Z cells and Z<Y, R in int D_X, and the exact n,q tuple. Y and Z both genuinely wide, so cell walls clear. Prediction labels are clopen on positive bands: R missing actual, all true chords miss it, and q_Y=b!=0 forces R in int H (nonzero winding of a loop in H), so it cannot hit a hull mouth. Whole collapse automatic by equal perpendicular sides; R coalesces, and closed D_X meets closed J_Z only at S. Graph recut using P=A remote J_Z gives globally odd free labeled pair-gap degrees.

If b=1, the new true Z label is zero, and one cannot yet claim this free release is proper: Z may approach support S at positive side size for free P. The fixed-A mouth obstruction used P=A, not arbitrary P. Retain the original marked class or explicitly handle this support wall; no unsupported cell-protection claim. This is the remaining potential escape for the marker-free exceptional case (the fixed-P=A projection itself is valid).

This yields a finite transition to another exact free labeled triangle family, not a contradiction or a completed square. The negative geometric orientation and +1 triangle sum cannot be replaced by the original positive-order labels. In particular returning to an odd class is not an assertion that its configurations coincide with those of any other class.
