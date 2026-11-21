# Square Peg Conjecture — Rounds 382–384: From the radial gap law to an oriented global contact index

Date: 2026-10-20. Scope: a rigorous general ray-crossing/contact-transport theorem plus exploratory high-precision testing on the explicit logarithmic double spiral. **This is not a proof of the unrestricted Square Peg Conjecture.**

## 1. Global two-point map

Orient a Jordan parametrization gamma:S^1→R^2 counterclockwise. Let J be a positive 90-degree rotation and f a signed boundary defining function, negative inside and positive outside. For 0<delta<1 set

    a(t)=gamma(t), b(t)=gamma(t+delta),
    c(t)=a(t)+J(b(t)-a(t)),
    d(t)=b(t)+J(b(t)-a(t)),
    G_delta(t)=(X(t),Y(t))=(f(c(t)),f(d(t))).

If G_delta avoids zero and X has only transverse zeros (X'(t_i)≠0), then the exact oriented ray-crossing identity is

    W(delta)=wind(G_delta,0)
           =-1/2 sum_{X(t_i)=0} sgn(Y(t_i))*sgn(X'(t_i)).       (1)

Even though each displayed contribution is a half integer, the total is an integer. This follows by counting signed crossings of the two vertical rays in target space. In general there may be nontransverse contacts; a generic perturbation or a direct winding integral is then needed. Equation (1) assumes X is differentiable at the contacts (e.g. an ordinary smooth part of the Jordan curve and a smooth local defining function).

### Exact tangent formulation

If c(t_i)=gamma(s_i) at a smooth point, T_c=gamma'(s_i) oriented counterclockwise, then an outward normal is proportional to -J T_c. Therefore

    X'(t_i) has sign -sgn det(T_c, c'(t_i)),
    c'=(I-J)gamma'(t)+J gamma'(t+delta).

Consequently the contact contributes

    chi(t_i)=(1/2) sgn(f(d(t_i)))
                 *sgn det(T_c,(I-J)gamma'(t_i)+J gamma'(t_i+delta)).   (2)

This is a local, three-contact-tangent law (no four-corner square search). It requires consistently using the direction of **the actual boundary parameter**.

An overall sign reversal of (X,Y) does not reverse its winding: X' and Y both reverse. A source parameter orientation reversal DOES reverse the contact contribution. Thus two adjacent ribbons with opposite signed-distance polarity cannot be declared canceling before checking traversal direction and the separation slice.

## 2. Transport in a two-point parameter cylinder

Set F(delta,t)=G_delta(t) on [delta_0,delta_1]×S^1. Under the standard genericity assumptions, a segment of the three-point-contact set X(delta,t)=0 can be written as t=t(delta). Define the fourth-corner signed defect along it:

    y(delta)=Y(delta,t(delta)).

Implicit differentiation gives

    t'(delta)=-X_delta/X_t,
    y'(delta)=Y_delta - Y_t*X_delta/X_t.

At a transverse polarity change y(delta_*)=0, y'(delta_*)≠0, the contribution of that contact jumps by

    Delta W=-sgn(X_t)*sgn(y')
           =sgn det(F_delta,F_t).                              (3)

Equation (3) connects local fourth-corner polarity transport to the **global change in winding**. The equality is exact (with cylinder orientation ddelta∧dt). A crossing where X_t=0 but Y≠0 can create/annihilate a pair of contacts; their opposite orientations cancel. More generally, if F stays zero-free on the complete cylinder, W(delta_0)=W(delta_1). On a strip with transverse F zeros, degree theory gives

    W(delta_1)-W(delta_0) = degree(F, (delta_0,delta_1)×S^1, 0).

The strategy allows us to use three-point contacts and their fourth-corner *sign*, or direct boundary winding integrals, without locating/counting isolated square configurations. It does NOT make the degree vanish automatically.

As a diagnostic test, F(delta,t)=(cos t, sin t-delta) has W=0 for delta<-1, W=1 for -1<delta<1, and W=0 for delta>1. Equation (3) gives +1 at delta=-1 and -1 at delta=+1, correctly. The accompanying script tests this.

## 3. The double-spiral orientation is different on adjacent ribbons

Let

    r(t)=1/log(e+t), q(t)=(r(t)+r(t+2pi))/2,
    A(t)=r(t)e^{it}, B(t)=q(t)e^{it}.

The full Jordan traversal follows A inward (increasing t), then B outward (decreasing t), then a radial connector at the outer end. For explicit proper boundary parameters compatible with this traversal, choose

    alpha_A(t) = (t/[3(1+t)]),
    alpha_B(t) = 1/3 + 1/[3(1+t)],

and traverse the outer connector during the remaining third of the parameter circle.

Near a given radius, there are two geometrically adjacent ribbon pairs:

1. **A→B interior ribbon:** first endpoint A(t), next B(t+eps); they occur in positive cyclic order with small parameter separation

        delta_AB = [1/(1+t)+1/(1+t+eps)]/3 → 0.

2. **B→next A exterior ribbon:** first endpoint B(t), next A(t+2pi+eps), which occurs next only after wrapping the parameter circle; its positive cyclic separation is

        delta_BA = 1-[1/(1+t)+1/(1+t+2pi+eps)]/3 → 1.

For each ribbon we solve just the first three-point contact |c|=U(t+arg(c e^-it)), with U=r or q. The earlier formal pitch-derivative expansion and direct 65-digit calculations predict a positive fourth radial excess on both ribbons. It is negative signed distance (inside) on A→B and positive signed distance (outside) on B→A. Full global parameter orientation reverses between the two strands.

At fixed **global** parameter separation, the actual second angular parameter u must vary with t according to

    du/dt = -[(1+u+k)/(1+t)]^2,

where k=0 for A→B and k=2pi for B→next A. This is why differentiating at fixed angular difference eps=u-t would be incorrect for computing a winding contribution.

Numerical checks at t=30,100,300,1000,3000,10000 all give:

    ribbon            sign X_t along positive traversal    sign Y   half index
    A→B interior                   +                         -         +1/2
    B→next A exterior              +                         +         -1/2

See the accompanying CSV for the actual delta, eps, fourth radial residual, fixed-delta derivative, and signs at each t. These numerical observations are not rigorous interval certificates for every t and do not evaluate either complete W(delta).

**Key limitation:** The two signs refer to *different* separation slices—delta near 0 versus delta near 1. They cannot be added as if they were members of the same fixed-delta winding loop. The comparison is an asymptotic local-end diagnostic, not a global cancellation theorem.

## 4. What can actually be claimed globally

The exact global contact index (1), intrinsic tangent version (2), and contact-transport law (3) rigorously show how **many different local sign laws can assemble into a single integer winding**, as long as boundary orientations, end-point charts, and contact-creation/collision terms are included.

To turn the opposite pair of ribbon signs into a theorem for the singularity, we would need an explicit, zero-free or degree-controlled bridge in the (delta,t) cylinder that matches complete contact sets near the two ends, rather than a comparison of two selected contacts. Such a bridge is not yet constructed. The spiral has known inscribed squares and can certainly have F=0 within the parameter cylinder, so a globally zero-free bridge cannot simply be assumed.

A productive next test: choose symmetric truncation parameters epsilon and 1-epsilon, compute or certify W(epsilon) and W(1-epsilon), and isolate what degree passes across the intervening parameter cylinder. Use exact signed-distance geometry on polygon caps or interval-enclosed radial comparisons on the analytic spiral. The goal is a relative index including the two end boundaries, not an unsupported pairing of isolated contacts.

### Prior literature and scope

Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340, defines the square-completion two-point map and proves that a square-free Jordan curve would have odd bad wrapping number. Our ray-crossing and degree expressions are applications of standard topological degree theory in that framework. No claim of originality over the general literature is made.