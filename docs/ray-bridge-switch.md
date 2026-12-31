# Fixed-polygon bridge switching at two tangencies

**Exact local obstruction; not a square-free example or realization of the global caps.** This supplements [ray-color continuation](ray-bridge-continuation.md).

Use the fixed rational polygon in positive cyclic order:
$$
(1.01,-.01),(.99,.01),(.01,-.01),(-.01,.01),
(-4,-4),(6,-4),(6,2),(2.7,2.7),(6,3),(6,5),
(-4,5),(-.01,1.01),(.01,.99),(2,4),(3.5,3.5),
(2.5,3),(2,2).
$$
For every t in [−.005,.005], the translated unit triangle
$$A=(t,-t),\quad B=(1+t,-t),\quad C=(t,1-t),
\quad Q=(1+t,1-t)$$
has A,B,C on the three displayed short segments, in reverse positive order B,A,C. The polygon is simple and positive (exact integer scale 1000, doubled area 126550000 in scaled units, no nonadjacent edge intersections). The whole larger Q segment for |t|≤.01 misses all edges by exact segment tests. At t=0, the opposite arcs closed by their chords C→B, A→C, B→A have winding (0,1,0) about the corresponding true observers A,B,C, and (−1,1,0) about Q, summing to zero. These exact winding evaluations were independently checked by Euclid and Lead. They persist by distinctness and Q clearance along the band. Every base thus has the same E refined labels, side one, Q strictly exterior.

The outward ray is x−y=2t, x+y>2. The first short hit Y is near (2,2); the far long hit F is on the top edge y=5. Call T_P=(2.7,2.7), T_N=(3.5,3.5). The long notch (6,2)→T_P→(6,3) has x−y values 4,0,3, meeting this ray twice for t>0, once at a tangency for t=0, not for t<0. The short notch (2,4)→T_N→(2.5,3) has x−y values −2,0,−.5, giving the reverse regime. Y edges (2.5,3)→(2,2)→(1.01,−.01) have values −.5,0,1.02, giving exactly one Y. The only other edge with a ray hit x+y>2 is the top edge (6,5)→(−4,5); all remaining intersections with x−y=2t have x+y≤2 by linear interpolation. This proves the hit profiles on the whole band. Short hits all have W_l=1, long hits W_s=0. Start N; at Y short enter j=0, N notch leaves/enters j=0 through short boundary, P notch leaves/enters j=0 through long boundary, F exits j=0 to P.

| t | G gaps in increasing ray order, endpoint colors | N-to-P bridge |
|---|---|---|
| negative | Y to first N notch (N,N); second N notch to F (N,P) | second N notch to F |
| zero | Y to T_P (N,P); T_P to T_N (P,N); T_N to F (N,P) | Y to T_P or T_N to F |
| positive | Y to first P notch (N,P); second P notch to F (P,P) | Y to first P notch |

For t<0 the unique closed-domain wide-to-narrow bridge is the high pair near (T_N,F); for t>0 it is the low pair near (Y,T_P). At zero a third closed bridge Y to F is available through the tangencies, but these two limits and the additional pair are distinct. The closed-pair relation has no connected subfamily projecting onto the entire band. The open bridge relation is not closed.

The set of strictly interior witnesses in opposite-full-color gaps also has three separated relative clopen pieces: the high transitions on t≤0, the middle interval only at zero, and the low transitions on t≥0. At zero the separating tangencies are excluded. For negative t no low transition exists; for positive t no high one exists. Thus no connected witness continuum spans both sides. The interior level continuation cannot be interpreted as selecting transition-gap witnesses or bridge endpoint pairs; same-color gaps matter.

Euclid constructed the polygon; Lead independently ran exact integer noncrossing, Q-segment clearance and winding computations via JavaScript and checked the ray-edge inequalities. These are exact local geometry checks and a paper argument on the band, not a full Python/Lean CI claim.

The [rational Python regression](../tests/test_bridge_switch.py) also records the affine cut formulas and exact winding/color table. It is submitted source, not rerun locally after the executor disconnect.
