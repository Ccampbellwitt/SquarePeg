# Two landing parameters suffice

This paper argument uses the notation, access lemma and strip separation facts of [Endpoint restrictions](crossing-ends.md), §§1–4. A sign specifies whether the missing corner is inside or outside. An order specifies whether the three genuine contacts $X,Y,Z$ occur in that cyclic order or the reverse. They are separate data.

**Theorem.** Suppose the Jordan curve has no inscribed square. Fix either sign. Choose a global crossing of $XY$ and a global crossing of $YZ$ of this sign. On each crossing choose one limiting parameter at each end. Among the resulting four entries there is a set $S$ of at most **two** parameters such that every global crossing of either leg of the other sign has one entire landing set contained in $S$. No support or tangent assumption is used.

Here the two chosen crossings may coincide. The chosen ends can be arbitrary, even if there are multiple limits on one rim. The conclusion concerns full crossings of the gap cylinder. It gives no lower bound on the side length as the gap tends to a rim.

## The comparison paths

For each pair of chosen ends pass to lifted limiting triples as in [§2](crossing-ends.md#2-lifts-and-choices-of-ends). Call the pair a choice. We write $AB$ for a direct choice, $AC$ for an indirect choice on $XY$, and $BC$ for an indirect choice on $YZ$. We use the letters of the long gaps in the crossing's own order. The letter $C$ uses the lift $c$ in an $AC$ choice and $d$ in a $BC$ choice.

The [access lemma](crossing-ends.md#3-access-to-specified-limiting-triples) gives a comparison path between the two limiting triples in open neighborhoods of the genuine configurations. We compare its four images in the side and diagonal cylinders. In a fixed chart, the two roles $XY,YZ$ or $XZ,ZX$ occupy disjoint open neighborhoods of distinct rays of the corresponding test. Opposite signs also give distinct rays. The neighborhoods can be chosen separately for each finite comparison.

We need two more observations for equal signs.

1. In each role an ordered pair of distinct marks determines the remaining genuine mark uniquely, by the triangle equation and injectivity. This reconstruction is continuous on the relative closure of the image in the open cylinder. Indeed the predicted point is affine in the pair, the curve is closed, and its inverse parametrization is continuous. The reconstructed marks are still distinct and the fourth point stays off the curve by square exclusion. Thus different cyclic orders give disjoint relative closures in the same role. The same holds for two crossing families whose relative closures in the open triple space are disjoint. We can use disjoint open neighborhoods for these comparisons too.
2. If two same-sign families of the same order have intersecting relative closures in the open triple space, an access path from either family can be joined to one from the other. Work in the common open set imposing the four chart neighborhoods of their sign and order, in the space of distinct triples of that order. This open set contains their connected relative closures, which meet, so both families lie in one path component. Join the interior ends of the two access paths there. Lifting the concatenation may shift a chosen real endpoint by an integer, with no effect on its parameter on the circle. In particular one can join the $A$ end of an $AC$ choice to the $B$ end of a $BC$ choice for a direct comparison with every opposite-sign choice. This construction only requires a path in the open set. It makes no assertion about a path of exact roots.

### Orientation check

In the following table $r\to s$ gives the lower and upper first coordinates of a spanning path in the lifted strip. The symbols $L[r,s]$ and $U[r,s]$ give the two endpoints of a return on the lower and upper rim respectively. All coordinates are real before reduction modulo one. The signs in the first column refer solely to **cyclic order relative to the comparison direction**. Put $\alpha=-a$, $\beta=-b$, $\kappa=-c$, $\delta=-d$.

| Choice | Side $XY$ | Side $YZ$ | Diagonal $XZ$ | Diagonal $ZX$ |
|---|---|---|---|---|
| $AB+$ | $b\to a$ | $a+1\to b$ | $U[a,b]$ | $L[a+1,b+1]$ |
| $AC+$ | $c\to a$ | $L[c,a+1]$ | $c\to a$ | $a+1\to c$ |
| $BC+$ | $L[b,d]$ | $d\to b$ | $d\to b$ | $b+1\to d$ |
| $AB-$ | $\alpha\to\beta$ | $\beta\to\alpha-1$ | $L[\beta,\alpha]$ | $U[\beta-1,\alpha-1]$ |
| $AC-$ | $\alpha\to\kappa$ | $U[\alpha-1,\kappa]$ | $\alpha\to\kappa$ | $\kappa\to\alpha-1$ |
| $BC-$ | $U[\delta,\beta]$ | $\beta\to\delta$ | $\beta\to\delta$ | $\delta\to\beta-1$ |

The first three rows are the table of [§4](crossing-ends.md#4-paths-in-the-two-cylinders). Reversing the common parameter direction sends $(u,h)$ to $(-u,1-h)$, giving the last three rows. The noncrossing inequalities are $0\le b-a\le1$ for $AB$, $0\le c-a\le1$ for $AC$, and $0\le d-b\le1$ for $BC$. They apply also to the concatenated comparison path by separation of its two side roles.

We use the following consequences of strip separation. Two disjoint spanning paths interchanging the two chosen parameters force the ends of any disjoint third spanning path avoiding those parameters to alternate with them on the circle. When the two chosen parameters coincide modulo one, the two lifts can instead be translated to have the same lower coordinate and upper coordinates one apart. A third path starting strictly between consecutive translates of that lower coordinate must end at the common upper parameter modulo one, by weak preservation of order against both lifts. Consequently disjoint endpoint pairs are impossible in this degenerate case. A return blocks spanning paths from strictly between its lifted endpoints on its rim. Two disjoint returns on the same rim cannot have alternating distinct endpoints.

## Which choices can have disjoint endpoint sets?

**Direct comparison.** A direct choice meets every opposite-sign choice at the boundary. This is the first comparison in [§6](crossing-ends.md#6-proof-of-the-finite-set-theorem). To see it also for a concatenated path, suppose the two endpoint sets were disjoint. The direct side interchange and a spanning side path of the other choice force alternation, excluding coincident endpoints. Another direct choice would give alternating diagonal returns on the same rim. An indirect choice would give a side return blocking one of the two direct spans. Both are impossible.

**Indirect comparison.** Suppose the two indirect choices have disjoint chart neighborhoods between them, as is always possible for opposite signs or opposite orders. Disjoint endpoint sets would force alternation by the diagonal interchanges. Thus each choice would have distinct endpoints. Equal orders are impossible because the side returns are then on the same rim and alternate.

Different leg types are impossible even for opposite orders. Use the order of $AC$ as the common direction, so the relevant rows are $AC+$ and $BC-$. The lower return $L[c,a+1]$ blocks the lower endpoint $\beta$ of the second span unless $\beta$ lies in the open circular arc $(a,c)$. Alternation puts $\delta$ in $(c,a)$. But then the upper return $U[\delta,\beta]$ blocks $a$, the upper endpoint of the first span. The strict inclusions use disjointness of the endpoint sets. This rules out the configuration.

In particular, for opposite signs two disjoint choices must be **indirect, of the same leg type, of opposite orders, with four alternating endpoints**.

## Selecting the two parameters

If either initial choice is direct, use its two parameters. Otherwise write $P$ for the initial $AC$ endpoint set and $Q$ for the initial $BC$ endpoint set. If their relative closures as families meet in the open triple space, use the direct concatenation above and take the $A$ and $B$ parameters. In the remaining case the indirect comparison applies even though the signs are equal. Since their leg types differ, $P$ and $Q$ share a parameter $j$.

If $P$ or $Q$ is a singleton, that singleton meets every opposite-sign choice by the degenerate case of the diagonal comparison. If $P=Q$, every opposite-sign choice meets this pair since it cannot miss both different leg types. Otherwise write
$$
 P=\{j,x\},\qquad Q=\{j,y\}
$$
with $j,x,y$ distinct. Choose a circle coordinate for the alternation argument with $j=0<x<y<1$.

Suppose neither pair meets every opposite-sign choice. An opposite-sign choice $E$ missing $P$ must have type $AC$, alternate with $P$, and meet $Q$. Its endpoints are therefore $\{e,y\}$ with $0<e<x$. An opposite-sign choice $F$ missing $Q$ must have type $BC$, alternate with $Q$, and meet $P$. Its endpoints are $\{x,f\}$ with $y<f<1$. The pairs $E,F$ are disjoint and alternate.

If $E,F$ have opposite orders, the different-leg comparison rules this out. If they have the same order, their side returns occupy the same rim. The $AC$ return uses $YZ$ and the $BC$ return uses $XY$. These roles use distinct rays even though $E,F$ have the same sign. The two returns are thus disjoint in the open cylinder and cannot alternate. This argument also covers overlapping families or two choices from one family. No separation of equal-role images is needed here.

Consequently at least one of $P,Q$ meets every opposite-sign choice. Use it for $S$. If an opposite-sign crossing had a point outside $S$ in each of its two landing sets, choosing those points independently would contradict this property. This proves the theorem.

## Scope of the conclusion

The two parameters are chosen once for all opposite-sign crossings, regardless of their cyclic orders. The theorem permits both ends of a crossing to converge to the same parameter. It does not give equality of two distinct marks in the open cylinder. The remaining question is whether the required separation persists at positive side length along the approaches to these parameters.
