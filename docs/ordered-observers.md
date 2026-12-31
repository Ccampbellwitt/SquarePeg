# Why the 243° and 252° tips cannot finish the cancellation

December 29, 2026

**Paper result.** Suppose a Jordan curve has a limiting spiral tip of opening 216°, 243° or 252° at $P$, with one turn per doubling of radius. On the rest of the curve allow any mixture of the following local conditions.

* Another such tip, of either pitch. No finiteness assumption is imposed.
* A single [1-Lipschitz graph in the exterior](side-access.md) starting at the point in some orthonormal coordinates. This includes a straight exterior segment.
* A [two-graph chart](side-cusps.md), even if its two arms have the same limiting direction.

Then there is an inscribed square of positive side. It suffices to impose the conditions on the closed arc about $P$ between two supporting marks. The complementary open arc can be arbitrary. A small phase tolerance and variation of pitch are allowed in §4.

The count $+1-1=0$ is real. The change is to keep two kinds of crossings in their order along a *single* circle of diagonals. Both kinds have the same 405° obstruction to collapse. Their combined effect at two compensating tips is a translation by four. The earlier [ordered calculation](spiral-cancellation.md) used the complete word and regular intervening pieces. Here two letters suffice, and we isolate the relevant part even if extra roots occur at arbitrarily small scales.

**Scope.** One seed lies on positively supported components for all sufficiently small gap cutoffs, and its family in one of the two classes reaches a square. The weight is taken over the retained model ends as specified in §9. We do not establish that an individually prescribed positive component of the first class reaches it. Under square exclusion, connected configurations must reach outside any prescribed finite list of model tips and span from arbitrarily small sides to a fixed positive size for that list. The unrestricted Jordan case is open.

## 1. Two labels on one cylinder

Use a positive period-one Jordan parametrization $\gamma$ of $\Gamma$, closed domain $D$ and interior $\Omega$. Reflect the whole curve and reverse its parametrization if needed to make the chosen tip positive in the convention of §4. Use
$$
 B=\gamma(u),\quad C=\gamma(u+h),\quad
 A=((1-i)B+(1+i)C)/2,\quad Q=B+C-A,\quad
 s=|A-B|=|C-B|/\sqrt2 .
$$
Work on the compact annulus $\ell\le h\le1-\ell$, $0<\ell<1/2$. The **only residual** is the inside-positive signed distance $F$ at $A$. A zero is a triangle with $C-A=i(B-A)$. Take cyclic order $A,B,C$ and $Q\in\Omega$. Close the positive arcs $BC,CA,AB$ with their return chords. Let $n$ be their three windings at the opposite marks $A,B,C$ respectively, and $q$ their three windings at $Q$.

Let $\Theta_Y$ lift the argument on $D\setminus\{Y\}$ for a boundary point $Y$. We use degrees. Write $W_Y=\Theta_Y(A)-\Theta_Y(Q)$. The labels and their observer $M$ are

| Label | $n$ | $q$ | Additional tests | $M$ | Turn about $M$ |
|---|---|---|---|---|---|
| $R$ | $(0,0,0)$ | $(0,0,1)$ | $W_B=90,\ W_C=270$ | $A$ | $Q\to C$ |
| $T$ | $(-1,1,0)$ | $(0,1,0)$ | none | $B$ | $C\to A$ |

$R$ is the [positive-degree selection](side-passage.md) before adding the diagonal observer. On the arc $BC$ the latter has fiber degree one. This proof needs no choice of that extra mark. For $R$ the displayed turn is $315+90=405$ by the [observer identity](side-observers.md). For $T$ it is $45+360=405$ by $n_B=1$. The turn of $BC$ about $A$ for $T$ is $90-360=-270$.

Both 405° paths have their first endpoint at distance $\sqrt2s$ from $M$, their second at distance $s$, and their endpoints at distance $s$ apart. Use the image of a straight segment in a fixed parametrizing disk. Its open part is in $\Omega$ and it stays within $s+\mu(s)$ of $M$, where $\mu(s)\to0$ is the disk-path diameter bound in [§3 of the side proof](side-passage.md). All turn identities persist at positive-side limits, even when $Q$ reaches the boundary.

If working on a specified arc, require $A$ to lie in its interior. Its two supporting ends cannot be reached, since all turns there between points of $D$ have absolute value at most 180°. Use the 405° turn for $R$ and the $-270°$ turn for $T$. Let $K_\ell$ be the closure of the selected zeros on the annulus. It is compact and its two labels have disjoint closures by $n$. Away from contact $Q\in\Gamma$ it is relatively open among $F$ zeros by local constancy of the labels. In particular, any relatively clopen part missing contact is clopen in the full zero set. All six vertex distances are at least the positive minimum of $s$ on this annulus.

## 2. Reading crossings without adding their signs

On a compact clopen part of the zero set take disjoint neighborhoods for the two labels, with no other zeros in their closures. Use a sufficiently narrow band of $F$ about zero in each neighborhood. Traverse a different oriented circle of a bouquet of two circles for each label, going once around as $F$ goes from $-\eta$ to $\eta$. Map the rest to the common base point. This is continuous by the compact separation of the boundaries from zero. If a label is empty it needs no band. The two rows at the ends of the annulus give freely homotopic loops.

In the order of increasing $u$, let a traversal act on integers by
$$
 R(x)=-x,\qquad T(x)=2-x .
$$
Both are involutions, so either crossing sign acts the same way. This defines a right action of the free group of the bouquet. Based homotopy preserves the action, and moving the cut conjugates it. A loop freely homotopic to one acting trivially must act trivially. This construction also works for nonisolated zeros by the [band argument](../research/2026-12-16-c4-diagonal-word.md). For example, a compact cluster of one color with nonzero endpoints contributes its reflection once for opposite endpoint signs and the identity for equal signs. No root matching across folds is assumed.

An odd run of $R$ followed by an odd run of $T$ acts as $T(R(x))=x+2$. Every concatenation of $N>0$ such blocks translates by $2N$. There is no fixed integer, whereas an empty row fixes every integer.

## 3. The model inputs

The [integer interval test](../tests/test_ordered_observers.py) uses the complete [diagonal enumeration](spiral-closure.md), including both choices of which diagonal endpoint comes first. In the exact positive model take an increasing parameter affine in signed radius, negative on arrival and positive on departure. For a small fixed gap the lower row uses the prediction $G$ on the short forward arc, with the right angle outside that arc. On the upper row the short arc runs from $C$ to $B$. Thus the same equation becomes the other prediction on the short arc, with the right angle inside it. These are $GO$ and $HI$ in the earlier notation.

| Opening | All normalized roots | Lower $R$ signs $(+,-)$ | Lower $T$ signs $(+,-)$ | Lower order | Upper retained |
|---|---:|---:|---:|---|---:|
| 216° | 164 | 5, 4 | 10, 11 | $R^9 T^{21}$ | 0 |
| 243° | 154 | 5, 6 | 10, 9 | $R^{11} T^{19}$ | 0 |
| 252° | 148 | 5, 6 | 8, 7 | $R^{11} T^{15}$ | 0 |

Powers here denote unsigned repetitions. The entries are checked **before** free reduction. The test separates adjacent positions by strict interval inequalities in the unit-gap starting coordinate $-\mathrm{start}-1$ of the reversed model. By dilation each nonzero root contributes exactly once. The initial signed counts of $R$ are therefore $+1,-1,-1$. Those of $T$ are their negatives.

The opposite windings use the local parameter reversal in [the model calculation](spiral-cancellation.md). The $Q$ windings use [the angle-reference computation](angle-seed.md) with the corresponding opening $d$ instead of 216. Rotating the phase by $-162°$ for the two wider sectors keeps the argument in the helper's range. At every surviving $R$ root both $B,C$ are incoming, $|A|<|B|<|Q|$, $|C|<|B|$ and $270<\theta_B-\theta_Q<360$ in tip coordinates. Following $A$ to the tip and then the constant-phase spiral to $Q$ gives $W_B=90$ by the same argument as in the seed proof, since $d<360$. The two zero windings on $BC$ give $W_C=270$.

Reflection with parameter reversal interchanges $B,C$ and the last two entries of each winding vector. The test finds **no** eligible reflected pair of vectors on either face. Consequently negative-pitch centers contribute identity for these two letters. They need not be excluded from the curve. The table uses only exact models. Its transfer to limiting phases and the removal of additional crossings are distinct steps.

## 4. Transfer of a whole block through folds

Here is a precise slightly wider model class. Set $Z=0$ by translation. In the positive case, after a rotation use
$$
 T=\theta+\psi(\log_2 r),\qquad
 |\psi(y)-\psi(x)-360(y-x)|\le\epsilon |y-x|
$$
for all sufficiently negative $x,y$. Require the two arms at all sufficiently small radii to have $T$ within $\epsilon$ modulo 360 of $0$ on departure and $d$ on arrival, for $d$ in the table. The negative case is the reflection with traversal reversed of this description. There is an absolute sufficiently small $\epsilon>0$ that works for these three models. No numerical lower bound on the allowed tolerance is claimed. In particular $\psi(x)=360x$ with the indicated limiting phases suffices.

Untwisting by $\psi$ maps the arms into disjoint narrow sectors. This is a homeomorphism fixing the origin, extending the twist continuously in the radial variable outside the small disk. Near zero, the sector counterclockwise from the outgoing cone to the incoming cone is interior and the complementary sector exterior. Indeed one can straighten the two first-exit arcs inside slightly wider sectors as below, fixing points outside, and use positive orientation on the radial ends. Thus on a sufficiently small punctured part of $D$ the phase has a branch in $(-1,d+1)$. Take the widths sufficiently small throughout. The polar angle determined by this branch agrees up to an additive full turn multiple with the disk lift near the puncture. To see uniformity, use a connected relative disk neighborhood of the deleted parameter, still connected after deleting it, and compactness of the complement. This argument works over a compact isotopy with the parameter fixed.

At each center retain the part
$$
 r_M=|M-Z|<200s
$$
called its cap. For all sufficiently small sides the wall $r_M=200s$ is empty among the selected configurations, including limits. In the closed cap the prediction cannot be on the boundary. Here is the uniform margin argument. Divide lengths by $s$ and rotate by $\psi(\log_2 s)$ in the coordinates above. All radii are bounded by 202, and all mutual distances are at least one. If arbitrarily small tolerances failed, pass to a subsequence with errors tending to zero and sides so small that the whole disk of radius $202s$ is in the stated regime. At every nonzero limiting radius $a$ the change of twist tends to $360\log_2 a$. Thus the three marks in the limit are on the exact arms or at the origin. If $Q$ is on the boundary or approaches it within $o(s)$, the same holds for $Q$.

Zero $A$ or $Q$ would give equal-radius marks $B,C$ a quarter turn apart. At zero $B$ the relation is $C=(1-i)A$, and at zero $C$ it is $B=(1+i)A$. These require phase differences $135$ or $225$ modulo 360. All three residues are excluded. The [exact enumeration](spiral-closure.md) and [opening checks](spiral-cancellation.md) exclude a fourth boundary mark. Before any filtering the test gives $r_A<10s$ and $r_B<11s$. Also $r_C<11s$ by the triangle inequality, which covers reflection. This excludes the wall, with room to spare. These arguments only require the phase bounds in the indicated disk, so they apply uniformly to families with a common scale of validity.

To compute the action in the cap, apply the [sector straightening](angle-seed.md) in the untwisted picture. In each slightly wider closed sector match the first-exit crosscut to a crosscut radial near zero, fixing the boundary. Extend on the two Jordan disks by Schoenflies and isotope by the Alexander trick. Move the **whole** curve, including subsequent reentries. Undo the twist, then interpolate the twist to $360\log_2 r$ near zero by ambient rotations on each circle, tapering the change to zero outside. The interpolated functions obey the same increment bound. Choose the starting tolerance smaller than the uniform margin tolerance to allow the wider sectors. Compactness keeps the rest of the curve out of a sufficiently small disk uniformly. Finally interpolate increasing parameter lifts so that the exact tails are affine in signed radius with common slope, keeping the center parameter fixed.

For either end gap $\ell$ or $1-\ell$, sides tend uniformly to zero throughout this deformation as $\ell\downarrow0$, and have a positive minimum for fixed $\ell$. All capped hits tend uniformly to the center in space and in parameter. In a fixed short window of $u$ around that parameter, take just the capped labels, ignoring any support restriction during the deformation. The window ends are clear of these hits. The wall and contact margins, cyclic order and locally constant tests make this a clopen selection of zeros on the window times the deformation interval. For an interior center the initial selection automatically satisfies any support restriction. A supporting mark itself cannot be a model center, since each arm winds through every direction.

The band construction now gives a **based** homotopy on the window. Choices of isolating neighborhoods can be refined to a common smaller one, shrinking the band first, so the action is intrinsic. At the exact end scaling sends each unit-gap root to the required small gap, and every exact root is in the cap. Thus each positive center acts by $x\mapsto x+2$ on the lower row and by the identity on the upper row. A negative center acts trivially on both. No assertion about the literal list or the multiplicities on a folded tail is needed.

## 5. Excluding extra small triangles near a model center

A cap computation alone would allow extra letters just outside it. We remove those by two cuts of the boundary. In positive coordinates take large values $y$ of the lifted $\theta$. The smallest and largest radii of $D$ at $\theta=y$ exist. The lift is bounded away from the tip on compact subsets, diverges to $+\infty$ at the tip, and each arm meets every sufficiently high level. The extrema are boundary marks by local variation of the radius in the interior. They lie on opposite arms since $\psi$ is strictly increasing and the phase ranges are disjoint.

Neither extremum can be $M$ when $r_M\ge200s$ and $y$ is sufficiently large. To verify this, use the open strip in coordinates $(\theta,T)$ with $-30<T<d+30$, extending $\psi$ increasingly with the same slope bounds if needed. The physical map uses $r=2^{\psi^{-1}(T-\theta)}$ and direction $\theta$. Slit the strip at $\theta=y$ from $M$ to the lower edge for the minimum or the upper edge for the maximum, including $M$ in the slit. There are no other preimages of $M$ in the strip, whose width is less than 360. The slit strip is simply connected, so the physical argument about $M$ lifts on it.

The disk path of §1 stays in the small neighborhood of the tip for late extrema, since $s\le r_M/200$. It avoids the tip by interiority of its open part and the endpoint distance bounds. Its lift stays in the narrow strip and misses the slit by extremality. Both endpoints differ from $M$ by at most $\sqrt2 r_M/200$. Their radii differ relatively by less than 1%, their polar angles differ modulo 360 by less than 1°, and their twists differ from that at $M$ by less than 6° by the slope bound. The narrow strip has width at most 254°, so the angle differences from $y$ are actually less than 1° in absolute value.

In the rectangle $|\theta-y|<2$, $|T-T_M|<10$ with the same slit removed, the image avoids the straight radial half-line from $M$ in the slit direction. For the inward slit the continuation beyond the tip is absent by the angle range. This rectangle is connected after slitting, so the strip lift on it differs by a constant from an ordinary branch of width 360°. Both endpoints belong to it. Their difference cannot have magnitude 405°. Reflection preserves the absolute obstruction.

Each extremum has a short straight exterior segment in the slit direction. Indeed nearby domain points have their lift in the same local chart by continuity at the nonzero extremum. In particular these cut marks cannot themselves be model centers. Take $b>0$ small enough for the wall exclusion through side $b$. Choose such a pair of late cuts enclosing an open boundary arc $U_Z$ through $Z$ whose closure lies in $|M-Z|<200b$. Delete from $K_\ell$ exactly
$$
 M\in U_Z,\qquad 200s<|M-Z|.
$$
This is open and closed. Weakening the inequality and closing the arc changes nothing by the wall and cut exclusions, since these conditions imply $s<b$. The entire cap at $Z$ survives this deletion. Other tips can accumulate at $Z$.

## 6. Two other local deletions

At a point $Z$ with the exterior graph of [the access proof](side-access.md), the barriers there and on both sides reach a common positive radius. At each of these observers the lifted cut difference from radius $\sqrt2s$ to $s$ is at most 45°. The two paths in §1 have precisely these endpoint radii. For small $s$ their turns must be strictly below $360+45$ by the cut argument, even at contact. Choose a fixed small $t>0$ through which this holds. At $s=t$ the compact set of possible observers misses $Z$, taking all positive-side limits, independently of $\ell$. Choose the two barrier marks enclosing a small arc $U_Z$ whose closure misses this set. Delete $M\in U_Z,\ s<t$. Again this is clopen. The barrier marks have exterior access, impossible at a model center since the access graph stays in a fixed angular cone while an arm winds unboundedly. More explicitly, the arm's angle minus the graph angle at the same radius would have to pass through an integer multiple of 360.

For a two-graph chart with the domain between the graphs use the vertical exterior segments on both arms and the backward ray at the cusp, as in the same cut proof. For exterior between the graphs use [the argument chart](side-cusps.md). Cut out a small open arc $J$ about $Z$ inside the chart by two marks with exterior tangent disks. They are dense by the [nearest point argument](side-observers.md). Choose $t>0$ so small that for $s\le t$ the observer cannot hit the cuts, and all required points and short paths for observers in $J$ stay in the chart. No model center lies in $\overline J$, since each graph point has a straight exterior segment and the cusp has bounded arm directions.

No sequence of compact connected sets in $K_{\ell_n}$, $\ell_n\downarrow0$, can join a point of either end row with $M\to Z$ to $s\ge t$. Otherwise take the component through that low point in $s\le t$. It reaches $s=t$ by compact clopen separation, since a clopen neighborhood missing that level would disconnect the original set. It stays in $J$ and has one label. For $R$ the [two predecessor inequalities](side-cusps.md) apply unchanged, including at limits by the same chart and turn identities.

For $T$, the turn 405° at $B$ puts $C$ on the right upper graph and $A$ on the right lower graph. At $A$ the point $B$ is strictly left, with angle in $(90,270)$. Subtracting 270 places $C$ in $(-180,0)$, hence in $(-90,0)$ by the chart. Thus $x_B<x_A<x_C$. The quarter turn gives $y_B,y_C<y_A$. With $L$ the lower graph,
$$
 L(x_B)\le y_B<L(x_A),\qquad L(x_C)\le y_C<L(x_A).
$$
At $s=t$ both $x_A,x_C$ are bounded below away from zero, since otherwise $A,B$ would tend to the same cusp. At the low points they tend to zero. The two continuous projections therefore cover a common initial interval $(0,r]$ across the sequence. Each $x$ there has both a strictly smaller earlier value of $L$ (use $x_A=x$) and a strictly larger earlier value (use $x_C=x$). Neither a maximum nor a minimum on $[0,r]$ could occur away from zero, an impossibility.

Consequently there is a smaller open arc $U_Z$ with closure in $J$ such that for all sufficiently small $\ell$ every component meeting either end row with $M\in\overline U_Z$ misses $s\ge t$. Otherwise shrinking the arc and $\ell$ gives the forbidden sequence. These components stay in $J$. By compact clopen separation delete a clopen neighborhood of those closed row subsets contained in $M\in J,\ s<t$. This deletion can be irregular inside the chart, but it meets no sufficiently small cap of any fixed model center.

## 7. A finite cover and a connected fourth contact

Use the entire boundary or the chosen closed arc between supporting marks. Take the open arcs of §§5–6 covering it, always including the model arc for $P$. At every other center choose all closed neighborhoods used in the deletion to miss $P$. Pass to a finite subcover, retaining $P$. Work at a common sufficiently small $\ell$ and remove the union of the corresponding clopen sets. The surviving space is compact and clopen in $K_\ell$.

On both end rows all observers lie in the union of the arcs for small $\ell$, since $s\to0$ uniformly there and $|M-A|\le s$. Hence every survivor belongs to a cap at one of the finitely many chosen model centers. At each such center its whole face selection either survives or is deleted. Indeed all its observers approach the center uniformly, and no cut mark of a model or access arc is itself a model center. If another such open arc contains the center, its deletion removes the whole block, since the distance to the other center stays positive while $s\to0$. If the center is outside the closed arc, the deletion misses the whole block. The graph-chart deletions have closures in charts free of model centers. The cap at $P$ survives. This is why no infinite product or summation is involved.

Let $I$ be the surviving end-row set and $J$ the surviving contact set $Q\in\Gamma$. Both are closed. If no component meets both, compact clopen separation gives a clopen piece containing $I$ and missing $J$. It is clopen in the full zero set by §1. Apply §2 to that piece, with a cut outside disjoint short parameter windows around the finitely many retained centers. By §4 the upper action is trivial while the lower one translates by $2N$ for $N\ge1$, counting positive centers including $P$. This contradicts free homotopy. Thus a compact connected set of a single label joins a retained face to an actual square. Even if the face roots are not isolated, all distances on this set have the fixed positive lower bound from §1.

## 8. What an arbitrary joining arc would still have to do

There is a useful stronger conclusion for **any prescribed finite list** of these model centers including $P$, with no hypothesis on the rest. Under square exclusion there must be a transfer to a point outside the list, failing both local tests of §6. In particular a 216° tip and a 243° or 252° tip cannot exhaust the transfers by pairing with each other.

Choose disjoint model arcs and perform just their deletions. In the surviving space let $I$ be the union of their capped end rows, and $J$ all other end-row hits. These two sets are closed by the wall margins. If no component met both, the same clopen argument gives the impossible translation. Take such a component for each $\ell\downarrow0$. It must reach side at least the minimum of the finitely many wall thresholds $b$ in §5. Indeed leaving its starting cap requires equality on that wall, since the label and hence the observer are continuous along the component. At the other end pass to a subsequence with $M\to Z$. The deletions force $Z$ outside all the chosen open arcs. Its side tends to zero, but its connected set reaches a fixed positive side. Neither local condition in §6 permits this. For exterior access choose the cutting threshold smaller than that fixed side. For a chart use the same restriction to a smaller level. This reasoning also excludes the two sequences of straight exterior segments of common length from [the side proof](side-passage.md), using their limiting weak reach at $Z$ as in that proof.

This does **not** rule out one signed component returning with opposite degree at another model tip. The obstruction is to cancellation of *all* the retained families. With infinitely many tips, §7 handles the stated cover directly. The finite-list conclusion alone does not give a uniform size bound as the list grows. The remaining task is to control an unclassified joining arc, and for the general conjecture to obtain a starting obstruction without assuming a spiral.

## 9. Recovering a positive component even when total degree vanishes

In §7 or §8 let $K$ be the surviving compact space. In §7 let $I$ consist of all surviving model hits on the two end rows, with $J$ the contacts. In §8 use the same $I$ and let $J$ consist of the remaining end-row hits, assuming square exclusion. One can also include both contacts and the remaining end-row hits in $J$ if working without square exclusion.

For a clopen subset $U$ of $K$ define $d(U)$ to be the sum of the signed $F$ crossing degrees of $I\cap U$ on the lower row **minus** the corresponding sum on the upper row. Both use increasing $u$. This is the oriented boundary convention for the annulus with coordinates $(u,h)$. The cap hits are away from contact and isolated as a set among row zeros. Thus each such selection has a well-defined degree, including at nonisolated roots, by finite interval isolation. The weight is finitely additive on clopen subsets. The based homotopies of §4 preserve the signed exponents of the two circles *before* passing to the reflections. The table gives $d(K)=0$ since the two exponents of each block sum to zero. Negative centers have both exponents zero.

**Claim.** Some clopen subset of $K$ has strictly positive weight.

Suppose otherwise. Taking complements shows that every clopen subset has weight zero. The two colors of $K$ are disjoint compacta even at contact. Take disjoint relatively open neighborhoods in the annulus. Each neighborhood is locally path connected, so its path components are open. Finitely many suffice to cover $K$ by compactness. Each cuts out a clopen part of $K$ and thus has total oriented degree zero on the model hits.

On the two boundary rows use only the model hits $I$ to draw the bouquet maps. Work in the indicated open components. The compact selected zeros can be covered by finitely many disjoint small intervals per row with zero-free endpoints, containing no other zeros. For this purpose first separate the selected and unselected compact zero sets, then take a finite union of intervals enclosing the selected set within the separating neighborhoods, with endpoints in the zero-free gaps. The model windows have clear ends. Each interval uses only one circle and has net degree zero or $\pm1$, by the two endpoint signs of $F$. Homotope it relative to its ends to a constant or a single traversal supported on a small subinterval. The homotopies preserve the two row actions.

In each open component pair the positive boundary traversals with the negative ones, using the **boundary** orientations. Join each pair by a simple arc in that component, with interior off the rows. Such arcs exist by pushing paths off the boundary in a collar and using simple polygonal paths in surface charts. A thin closed rectangular strip around each arc meets the rows just in its two short ends, within the prescribed subintervals. Choose distinct feet, shrink the traversal supports to the feet and parametrize the two ends compatibly. On the strip use one full turn of its color across the width, constant along the length, with both long edges at the bouquet vertex. The two ends have opposite boundary orientations, as required. Extend by the vertex outside the strip. Strips of the **same** color may intersect. Multiply their maps in that circle with the vertex as identity. The two colors have disjoint neighborhoods, so the two resulting maps combine continuously into a bouquet map of the annulus. This extends the homotoped row maps, contradicting §§2–4. The claim follows.

By [positive localization](side-passage.md) applied on this positive clopen piece, there is a component such that every open neighborhood of it contains a clopen subset of positive weight. It meets $I$ since a piece missing $I$ has zero weight. It also meets $J$. Indeed a clopen piece missing $J$ is clopen in the full zero set, and its only end-row hits belong to $I$. Its signed degree on the two rows agrees by the band homotopy with both colors sent to the same oriented circle. Its weight is therefore zero. The component cannot have an open neighborhood missing $J$.

Consequently **one positively supported component** reaches the square in §7, or reaches an unaccounted end in §8. Negating the weights gives negative support as well. For finite model slices the signed sum on the positive component itself is positive and the two components are distinct. For infinite slices use the neighborhood statement only. These are statements at each fixed sufficiently small gap cutoff, using all retained model ends. They do not identify a preassigned $R$ component at $P$. For example, if $R$ has strictly positive total degree over the retained ends, localization restricted to $R$ suffices. When its total vanishes the tube argument may select $T$ instead.

## 10. One seed for all sufficiently small gap cutoffs

Fix the finite list in §8, or the finitely many surviving centers of §7. Choose $a>0$ small enough that the same list works throughout $0<\ell\le a$. In §7 define survival by the strict containments and separations of the finite cover, independently of whether any individual slice is empty. Write $I_\ell$ for the chosen model hits at gaps $\ell,1-\ell$. Work in the **full** $K_\ell$ of §1, before any deletion, with $d_\ell$ still counting only $I_\ell$. The positive clopen pieces from §9 are clopen here as well. Every active component meets $I_\ell$, hence avoids all the deletions since they are clopen and disjoint from $I_\ell$. In particular the graph-chart deletions need not be nested. Thus every such component reaches the stated target, by applying the zero-weight argument of §9 inside the surviving space.

For $0<e<\ell\le a$ the spaces are nested, $K_\ell\subset K_e$, and for every clopen $U$ in $K_e$,
$$
 d_e(U)=d_\ell(U\cap K_\ell).
$$
Indeed take the two collars $[e,\ell]$ and $[1-\ell,1-e]$. On each, select the chosen caps intersected with $U$. The sides are uniformly small if $a$ is small, and the finitely many caps are disjoint. There is no cap wall hit and no contact in the closed caps. In particular at either end of a collar every selected hit is an actual interior-prediction zero, so closing the selected sets in different annuli causes no discrepancy there. This selection is clopen among the full residual zeros of the collar. Its signed degree is constant between the two rows by §2. Subtraction proves compatibility, including when one or both rows have folds.

In particular every active component meets $I_a$ by compatibility and the zero weight of any clopen piece missing $I_a$. For each $\ell$ take in the fixed compact seed $I_a$ the points whose component in $K_\ell$ is positively supported for $d_\ell$. This is a closed subset by [closedness of the active locus](../SquarePeg/SidePassage.lean). For any finite collection of cutoffs include $a$ and start with an active component at the smallest cutoff. By compatibility and the [positive transfer lemma](side-passage.md), it contains an active component at the next larger cutoff. Continue up to $a$ and take a point of $I_a$ in that last component. It belongs to every required closed set. Compactness now gives **one seed for all cutoffs**. The Lean theorem `common_positive_seed` proves this selection for arbitrary linearly ordered levels (index here by $-\ell$) given compatible weights, active components and the common compact seed meeting them. Its components increase as the cutoff decreases and keep one label. Their union is connected. Under square exclusion in §8 the transfers to arbitrarily small sides away from the list therefore occur in a single family. In §7 a fourth contact already occurs on the compact component at $a$, with a positive separation bound there.

The finite list and the seed are fixed in this order. Enlarging the list can change the weight, the label and the seed. This argument gives no identification with the initial marked diagonal component of the 216° construction.

## Verification and review

[OrderedObservers.lean](../SquarePeg/OrderedObservers.lean) proves the reflection identities, arbitrary finite block obstruction, change of cut for fixed points, clopen removal from wall and endpoint estimates, connected extraction and positive localization given the row extension and conservation implications, phase residues and the second height comparison. The cylinder map, planar estimates, two-graph projections, cover, compatibility across collars and transfer from model roots to actual rows are paper arguments. [The Python check](../tests/test_ordered_observers.py) verifies the finite interval assertions using the earlier tail exclusions. Neither the program nor the Lean module alone proves the planar theorem.

Review was split across three parallel investigations and integration, without separate runs of all ten named roles. The topology investigation independently checked the band and finite-cover argument with a larger alphabet. The geometry investigation checked the graph obstruction. The alternative investigation examined which deformations preserve a whole row. Integration reduced to two labels, checked the reflected filters and distinguished contact on some component from contact on a prescribed positive component. The topology and geometry reviewers independently checked the signed extension in §9. The topology review also checked the fixed-list argument in §10. A full independent formalization of the planar steps remains outstanding.
