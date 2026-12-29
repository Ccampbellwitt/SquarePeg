# A fourth contact on a component of positive signed degree

December 29, 2026

**Result.** For the prescribed 216° spiral tip, a compact connected family of three-contact squares reaches the fourth boundary contact if neither arm reverses by more than 45° in lifted angle. This includes exact spirals near the tip and limiting phases. The radii may increase and decrease without any growth bound. A second test below permits larger angular reversals. The unrestricted square peg conjecture remains open.

## 1. What changes at the pivot

Let a positive Jordan curve $\Gamma$ run from $P=0$ back to $P$. Write $D$ for the closed Jordan domain. Use degrees and a continuous lifted polar angle $\theta$ on $D\setminus\{P\}$. The hypotheses at the two ends are
$$
 T_Z=\theta_Z+360\log_2|Z|
 \longrightarrow 0\quad\text{on departure},\qquad
 T_Z\longrightarrow216\quad\text{on arrival}.
$$
As in [the pivot proof](pivot-passage.md), the lift exists by the closed disk parametrization, goes to infinity throughout the domain near $P$, and takes its minimum $m$ on the punctured boundary. Write $V$ for the outgoing part up to the last minimum $M$ and $W$ for the incoming part from $M$ back to the tip. For every ordered pair $S,T$ on one part assume
$$
 \theta_T-\theta_S\le L\quad\text{on }V,\qquad
 \theta_S-\theta_T\le L\quad\text{on }W. \tag{1}
$$
One may take $L=45$. This tests the entire excursion between two marks of the same arm. There is no restriction on how many such excursions occur.

Keep $A,B,C$ on the boundary with $C-A=i(B-A)$ and predict $Q=B+C-A$. The old constraints stopped the continuation at $u=\theta_B-\theta_Q\in\{135,495\}$ or $v=\theta_C-\theta_Q=225$. We let the two free parameters $B,C$ range over the entire boundary torus. Neither of those equations defines an exit here. Instead carry a boundary mark $X$ on the open diagonal segment from $A$ to $Q$ while $Q$ is interior. It is selected by the [observer angle](angle-observer.md)
$$
 W_X=\Theta_X(A)-\Theta_X(Q)=180,
$$
where $\Theta_X$ lifts the argument about $X$ on $D\setminus\{X\}$. The new cutoffs are
$$
 w=\theta_A-\theta_Q\ge-180,\qquad
 x=\theta_X-\theta_Q\ge180. \tag{2}
$$
A mark at $P$ in a numerator has reading $+\infty$. In particular $X=P$ is allowed. The negative lower cutoff permits passage through $w=0$.

The conclusion concerns one component in this enlarged, marked space. Its continuous projection gives one connected family of genuine triples. This does not show that the previous angular equations never occur, or that any component chosen in advance reaches a square. The [component with cancelling starting signs](pivot-detour.md) explains why those stronger statements would require different arguments.

## 2. Starting degree and compactness

Take $B,C$ in positive boundary parameters and put
$$
 A=((1-i)B+(1+i)C)/2,\qquad Q=B+C-A.
$$
Use the third parameter for $X$ increasing along the positive arc $B\to C$. Set $F$ equal to signed distance of $A$ from the curve, positive inside, and set $H=\det(Q-A,X-A)$. Require positive boundary order $B,X,C,A$, the two observer readings $W_B=90$, $W_C=270$, and the winding labels from [the signed initial calculation](angle-seed.md). In particular the positive arcs $B\to C,C\to A$ closed by their return chords both wind zero times about $Q$.

Fix a sufficiently small $\rho>0$. For $Q$ interior and $|Q|\ge\rho$, impose $F=H=0$, (2), the order and labels above, $X\in(A,Q)$ and $W_X=180$. Denote the closure of this selected set in the compact parameter space by $K$. To avoid a coordinate issue at $B=C$ one can take the closure in the product of the torus and the closed third parameter interval, retaining the actual point $X$ as well.

No sequence in this set can collapse. A collision among $A,B,C,Q$ forces all four to converge to the same point along a subsequence. Since $X$ lies between $A$ and $Q$, it has the same limit. The common limit has radius at least $\rho$, so the single continuous lift gives $x\to0$, contrary to (2). Thus $B\ne C$ on the closure and the arc parameter remains continuous. The square side has a strictly positive minimum on $K$, which bounds all six pairwise distances among $A,B,C,Q$ from below.

Let $I$ be the slice $|Q|=\rho$. By [the marked seed calculation, §5](angle-seed.md), all selected limits there have $Q$ interior and strict inequalities in (2). The isolated degree of $(F,|Q|-\rho,H)$ on $I$ is $+1$. On the exact model nine base roots contribute five positive and four negative signs. At each, the total observer degree is one. For a limiting tip the same total follows by an ambient isotopy with the selected zeros isolated throughout. The observer $X$ is a boundary point on the diagonal. Only $Q\in\Gamma$ completes the square.

## 3. Conservation on one component

Let $J$ be the union in $K$ of $Q\in\Gamma$, $w=-180$ and $x=180$. These are closed conditions by divergence at the tip and the radius cutoff. Away from $J$ all the restrictions other than the residual equations and $|Q|\ge\rho$ are relatively open among solutions. Indeed $X=A$ is excluded by the order of the distinct marks, $X=Q$ by interiority, and $X=B,C$ by the square geometry. The winding labels are locally constant, and the observer readings are continuous with residues fixed by the square or the open diagonal. Thus every limit with $Q$ interior retains the prescribed labels, including on the angular boundaries.

For a clopen subset $U$ of $K$ let $d(U)$ be the initial degree on $U\cap I$. It is finitely additive. If $U$ misses $J$, the corresponding degree for $(F,|Q|-r,H)$ on the slices of $U$ is locally constant for $r\ge\rho$. To see this, isolate the compact slice by an open neighborhood in the three parameter variables. Near that slice the relative openness just proved and the clopen partition keep every other zero out of its closure. The boundary remains zero-free for nearby $r$ by compactness. The same argument with an empty neighborhood applies at an empty slice, since the projection of $U$ is compact. Homotopy invariance and excision give local constancy, including one-sided constancy at $\rho$. For $r$ above the radius of $D$ the slice is empty. Hence $d(U)=0$. A clopen set missing $I$ also has degree zero.

Since $d(K)=1$, there is a component $S$ such that every open neighborhood of $S$ contains a clopen piece with strictly positive degree. Otherwise clopen separation gives a finite cover by clopen neighborhoods all of whose clopen subpieces have nonpositive degree. Disjoint refinement contradicts additivity. This same $S$ meets both $I$ and $J$, since the complement of either missed set would be a neighborhood with no positive piece. For a finite initial slice, separating the other starting points shows that the signed sum on $S$ itself is positive. In the infinite case we use the neighborhood property and assign no degree to a component that may fail to be open.

## 4. Why this component reaches a square

At $w=-180$ the mark $A$ is on the negative ray of $Q$. At $x=180$ the intermediate mark $X$ is on that ray, so $A$ lies farther along the same ray. Write $A=-tQ$ with $t>0$. The two other marks satisfy
$$
 2B/Q=1-t-i(1+t),\qquad 2C/Q=1-t+i(1+t).
$$
Put $\beta=45+\arctan t$ in degrees. At both exits the side directions have angular clearance
$$
 \delta(t)=\min(\beta,180-\beta)=45+\arctan\big(\min(t,1/t)\big)>45.
$$
The [signed-ray proof](angle-rays.md) applies whenever $L<\delta(t)$ at the proposed exit. At the lower cutoff it contradicts $W_C=270$. At the observer cutoff it contradicts the zero loop windings or the order for every possible lift of $A$. Thus $S$ meets $J$ at an actual $Q\in\Gamma$. Its square has the positive side bound from §2.

**A larger permitted reversal.** Let $\Delta=\sup_{\Gamma\setminus\{P\}}T-\inf_{\Gamma\setminus\{P\}}T$, finite by the two limits. In (1) one can use
$$
 L=45+\arctan\big(2^{-(\Delta+180)/360}\big). \tag{3}
$$
Indeed the phase at an interior $Q$ lies strictly between the boundary extrema. Move radially inward and outward to first boundary contacts. The angle is constant along each segment, and the inward one cannot reach $P$ by divergence of the lift. Set $R=2^{(\Delta+180)/360}$. Since $w\ge-180$,
$$
 t=2^{(T_A-T_Q-w)/360}<R.
$$
At $w=-180$ the same formula gives $t>1/R$. At $x=180$ we have $t>|X|/|Q|=2^{(T_X-T_Q-180)/360}>1/R$. Thus $\delta(t)>L$ even at equality in (1). For example a phase range of 540° gives $L=45+\arctan(1/4)$, approximately 59.04°. The original 45° result needs no estimate of $\Delta$.

## 5. Scope and review

[AnglePassage.lean](../SquarePeg/AnglePassage.lean) proves positive localization, the finite-slice consequence, the exceptional phase calculations, the opposite-ray frame, radius margins, the integer case split and the component-to-square implication under the given inputs. The lifted domain, ray intersection counts, compactification and construction and invariance of the degree are paper arguments. [Integer intervals](../tests/test_angle_lifts.py) check the model roots and labels. This is a special-case result for a specified tip. The next question is how to control the signed intersections when a reversal exceeds the available clearance.

The lead integrated the degree, radius and formal arguments. Three parallel reviews covered the initial degree and topology, the outward-ray proof, and counterexamples and observer selection. Two independent rereadings checked the ray proof and the enlarged seed, including the two possible lost marks. The full ten-role review did not run.
