# Late-seed isolation forces a shared physical shrinking limit

**Conditional paper result for the finite negative-pitch 180-degree
chart.** Under square exclusion, every remote physical shrinking
limit of an active exterior continuation is also a shrinking limit
of the interior seed-admitted cap collection. This is not equality of actual
positive-size configurations, not a proof of fourth contact, and
not a model-free degree theorem.

Use the finite-all-gap fixed-side root isolators at side d, with
$n=(0,1,0)$, reverse order, interior $q=(0,1,0)$ and exterior
$q=(-1,1,0)$. I carries its original open AQ mark; E may carry
the selected protected beyond-Q mark, or use only its base.
Both retain the original cap: small-side configurations with
B inside the central cell are deleted below d, there is a
uniform empty small-side wall, and no cyclic gap wall. Apply
the standard compact cap degree/continuation argument on every
positive side truncation. In particular, a block of nonzero
fixed-side degree whose components contain no other fixed-side
seeds must meet arbitrarily small outside-cell sides. This is
the same degree input as finite-all-gap; its geometric Lean
instantiation is not asserted here.

## 1. Three additional forbidden comparisons

Take a boundary cut avoided by the true wide observer B and
lift parameters as $c'<b<a<c'+1$, $0<b<1$. Use the strip of
ordered pairs $(u,v)$ with $0<v-u<1$; its lower and upper
edges have gap 0 and 1. Deck translation adds the same integer
to both parameters. The base equation is
$C=A+i(B-A)$.

Already known square-complementary forbidden pairs are
I_BA/E_AC, I_AC/E_BA, I_CB/E_BC. In addition, the *same-label*
comparisons

$$I_{BA}/E_{BA},\qquad I_{CB}/E_{CB},\qquad I_{CA}/E_{CA}$$

are disjoint at positive side, including all deck translations:
a common physical pair with the same vertex labels uniquely
determines the third vertex of the oriented right-isosceles
triangle, hence Q, which cannot be both strictly inside and
strictly outside. This is different from a complementary
intersection, which gives a square. All comparisons match
pairs of the same physical length type (side versus side or
diagonal versus diagonal).

## 2. Strict starting orders

In the exact negative-pitch model all nine E seeds are middle-B.
Of the 13 I seeds, eleven are middle-B and two middle-A.
There is one distinguished late middle-B I root, with A and B
both outgoing, physical base index -1. The ten other middle-B
roots have net base index zero, and the two minority roots
also have net index zero. The late marked block has odd degree
by the original open-AQ fiber degree.

For local signed-radius model coordinates u<v of a lower pair,
the initial foot at a common tiny positive gap has normalized
offset $u/(v-u)$. Direct outward intervals give:

| Block | CB | BA | CA |
|---|---:|---:|---:|
| late I root | > -.6 | > 20 | < -.58 |
| other ten majority I roots | < -3.5 | not needed | not needed |
| every E root | (-2,-2/3) | < 2 | > -.58 |

Thus late I starts **later** than E in CB and BA, **earlier**
than E in CA. Other majority I CB starts earlier than E.
The two minority I roots have local order B,A,C, so their
CB and CA starts are on the upper edge near p-1, where p is
the initial chart center in the chosen cut interval. E starts
CB,BA,CA on the lower edge near p and BC,AC on the upper
edge near p. These statements are strict orders, not
assumptions about how actual configurations below d persist.

### Artificial attachments in a finite chart

Choose the boundary parametrization affine in the given
signed-radius chart coordinates (extend monotonically outside the
chart). Near p the exact scaling rays for a base root are
similarity scaling in physical space and linear scaling of
the signed-radius parameters. In pair coordinates they are
rays toward the lower or upper edge, with the appropriate
integer deck lift. For the upper-edge version use the
complementary tiny gap $1-(v-u)$.

For each compared pair type, connect any actual fixed-side
seed in a sufficiently small isolator to the corresponding
exact-model pair ray near d. This is an artificial arc in
the pair strip, not a claim of actual configurations during
the attachment. The following compact separation makes
these arcs clear of the entire opposite positive cap.

First fix a small positive comparison band of model scales
from $\eta d$ to d, with $0<\eta<1$. Exact I and E rays of
the forbidden same-label or complementary comparisons do not
intersect at any positive comparable scales. Same-label
equality fixes both the triangle and its sign; complementary
equality completes a local model square. The complete exact
root enumeration excludes Q on the trace at every scale.
This reasoning also excludes an interfering opposite actual
projection in the limit of ever closer parametrized chart
approximations: the pair determines the corresponding
physical side from its length, and reconstructs the entire
opposite triangle geometrically. Its B therefore lies
strictly inside the central local cell, and the two pair
vertices, third vertex and predicted Q all limit to the
same relevant local model configuration. The model labels
are stable there by the finite-chart transfer. In the
complementary case the limit would already be a forbidden
model square, independently of label transfer. Thus there
is compact positive separation near these rays, uniformly
for every opposite actual cap root. This justifies the
short connections from approximate seed pair to exact
ray at scale d by small separating neighborhoods.

Continue the exact pair ray below a fixed sub-band
strictly below d. For sufficiently close approximations,
a supposed opposite hit has side strictly below d, since
the compared physical pair lengths determine the same
side and the exact ray has that smaller scale. Its
reconstructed B is in the central cell, hence was deleted
from the cap. Choose the final common tiny gap sufficiently
small that both endpoints of every terminal edge-closure
lie near p physically and every pair there has physical
length strictly below the d threshold. The same deletion
argument makes these short closures disjoint from the
opposite actual cap. Clip all lower (respectively upper)
rays at a common tiny gap and close vertically to their
edge. Strict distinct slopes ensure these compared
closures are disjoint from one another; the final vertical
pieces lie at or below the clipping gap, while the
remaining rays lie at or above it. Opposite-edge rays
are separated near their different edges. The same
argument applies after integer deck translations. Choose
the chart tolerance small after the positive comparison
band and tiny gap have been fixed. There are only finitely
many root boxes and required comparisons.

This establishes attachment separation for the same-label
comparisons as well as the earlier complementary ones.
It uses the all-gap cap's deletion of *all* smaller-side
configurations inside the cell; an arbitrary untrimmed
family would not suffice. It also uses the complete
model root isolation and sign convergence, not mere
closeness of vertex positions.

## 3. Endpoint bookkeeping

Write L(w), U(w) for lower and upper strip points with
first parameter w. At a physical shrinking limit, choose a
subsequence on which the mode (middle true mark) is fixed.
The lifted pair ends are:

| mode | BA | CB | CA | AC | BC |
|---|---|---|---|---|---|
| B | L(w) | L(w) | L(w) | U(w) | U(w) |
| A | L(w) | U(w-1) | U(w-1) | L(w) | L(w) |
| C | U(w) | L(w) | U(w) | L(w+1) | L(w) |

Always take the same lift of protected b, including its
one-sided limit if the physical point is the cut. These
formulas follow directly from $c'<b<a<c'+1$: exactly one
of the three cyclic true-vertex gaps approaches one.
An upper edge is traversed in decreasing first coordinate
when reading the strip boundary.

## 4. Isolate the late block using the actual E continuation

Fix an exterior active seed and a remote shrinking sequence
from its actual nested cap continuations. Let the remote
physical point have parameter v and fixed mode. It lies
outside the initial central cell. For each positive truncation, retain every component of the
original I cap that meets any fixed-side seed block. Call the
union of these components over all truncations the seed-admitted
collection. This includes zero-charge blocks and inactive
components; it is not a selected single carrier. Suppose, for
contradiction, that **no sequence in this seed-admitted
collection** shrinks at the physical point v.

Every forbidden I pair projection has an empty neighborhood
of the corresponding strip edge near the E remote feet:
otherwise a sequence of seed-admitted actual I pairs approaching that
edge foot has physical pair distance tending to zero.
Its side tends to zero (the relevant length equals side
or diagonal), so all its base vertices converge to the
physical point v, contrary to the assumption. For I its
segment marker also converges to v. Thus choose a sufficiently
late E outer visit and use the compact connected E continuation
from its fixed seed to that visit, in every needed projection.
Close its remote feet by short strip segments to the indicated
edges, disjoint from the whole seed-admitted I collection. Initial attachment
clearance was proved in 2; the remote closures are away from
the initial attachments because the physical limit is outside
the initial cell. Use finitely many projections, so one E
visit suffices. These are compact connected barriers, not
necessarily arcs or paths.

Consider any positive truncated I cap component meeting
the late fixed-side block and another fixed-side block.
Project the component and attach the two indicated actual
seeds to their starting feet. In each of the following
cases the two compact connected projected sets have
strictly alternating boundary feet:

- If the other block is any of the ten majority I roots,
  use I_CB/E_CB. The I start feet straddle the E lower
  start foot. If E remote CB is upper, alternation is
  immediate; if lower, its remote foot is separated from
  both I starts, and alternation holds on either side.
- If the other block is minority and v>p, use
  I_CB/E_CB. The I late foot is later than E lower start,
  the minority foot is upper near p-1. For E remote mode
  B or C the E lower remote lies later than the late
  foot; for mode A its upper remote v-1 precedes the
  minority upper foot in descending order.
- If the other block is minority and v<p, and E mode is
  B or A, use I_CA/E_CA. The I late foot is earlier
  than E lower start; minority upper is near p-1.
  The E remote CA is respectively lower v (earlier than
  the late foot) or upper v-1 (later than the minority
  foot in descending order).
- If the other block is minority, v<p and E mode C, use
  the square-complementary I_CB/E_BC. E starts upper
  near p and ends lower v; I late starts lower near p
  after v and minority upper near p-1 after E's upper
  start in descending order. The order is E,I,E,I.

By planar strip separation, each alternation forces
intersection. Actual pieces are disjoint by square exclusion
or the same-label uniqueness argument, and the artificial
pieces are disjoint by 2 and the remote clearance assumption.
Contradiction. Therefore **no compact I cap component meeting
the late block meets another fixed-side seed block**, at
any positive truncation.

The late block has nonzero degree. On a fixed positive
truncation, if every component meeting it missed the
outer lower side wall, compact component/quasicomponent
separation gives a clopen neighborhood of that block
missing both the lower wall and all other fixed-side
blocks. Use the original cap conservation (there is no
gap wall, the small-side cap wall is empty, and a large
side bound can be chosen outside the whole image).
It forces the late block degree zero, a contradiction.
Thus arbitrarily small outer-side visits occur in actual
components meeting the late block. One may use the original
nested active-block extraction to keep a fixed seed within
it; alternatively the contradiction below needs only the
uniform late-block starting orders.

## 5. Every remote mode now forces matching physical limits

Take I outer visits with side tending to zero from those
components and pass to a fixed mode and physical limit w.
It lies outside the central cell, and by our assumption
it is not v. Use the already fixed E compact connector.
For the late I and any E seed, the three same-label and
three complementary comparisons in 1 give the following
exact alternation table (Y means at least one comparison
with a deck translate has alternating endpoints):

| I,E remote modes | w<v<p | v<w<p | p<w<v | p<v<w | w<p<v | v<p<w |
|---|---|---|---|---|---|---|
| B,B | Y | Y | Y | Y | Y | Y |
| B,A | Y | Y | Y | Y | Y | Y |
| B,C | Y | Y | Y | Y | Y | Y |
| A,B | Y | Y | Y | Y | Y | Y |
| A,A | Y | Y | Y | Y | Y | Y |
| A,C | Y | Y | Y | Y | Y | Y |
| C,B | Y | Y | Y | Y | Y | Y |
| C,A | Y | Y | Y | Y | Y | Y |
| C,C | Y | Y | Y | Y | Y | Y |

The companion exact finite test checks these 54 cases, the
four seed-isolation cases, and the outward slope inequalities.
This is an order calculation: only the integer parts and
strict relative order of p,w,v are used. It includes deck
shifts in [-2,2], sufficient to witness the displayed Y
entries; no claim about absent shifts is needed.
If one limit is at the cut, pass to a one-sided b-lift 0
or 1. For distinct physical points all relevant comparisons
between w,v,p (including their translated feet) remain
strict and have the same table; two cut lifts of the same
physical point count as matched, not distinct. If physical
feet coincide no strict alternation assertion is made.

Close the late I remote projected foot near w avoiding
the fixed E compact connector: its actual configurations
have a positive minimum side, hence remain away from the
strip edges; artificial portions meet the edges only near
p and v. Since w is physically distinct, a sufficiently
late I closure has positive clearance from this compact
set. Initial clearances are already established, and the
strict table remains valid for all sufficiently late
closures. The alternating compact sets now force a forbidden
actual intersection. Contradiction.

Consequently each such E remote physical point must already
admit a sequence of shrinking I configurations at that
point, each connected at positive size to some original
fixed-side seed in its own cap truncation. The result does not prove those I configurations belong
to a particular fixed-seed component when the no-I-limit
assumption fails. In particular we do not silently infer
that the late block is active in the actual common-limit case.
Nor do we obtain common base, common observer at positive size,
or a square. Persistent common-limit nesting remains open.

The outward Python profile and order regression passed
locally by direct invocation of its test functions. Erdős
independently audited the compact barriers, all-seed scope,
clopen degree separation and cut-endpoint lifts. The conclusion
needs the seed-admitted union, not an arbitrary single I carrier;
no fixed interior seed or positive-size meeting is proved in the
common-limit case. Full geometric Lean verification remains open.
