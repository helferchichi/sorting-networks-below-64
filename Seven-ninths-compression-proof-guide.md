# Sorting networks: seven-ninths compression and a depth coefficient below 65.24

This is the first-stage companion guide. Later stages retain this construction and sharpen the sparse estimate. For the final result see `Sorting-networks-four-compression-bounds.md`.

Let \(D(n)\) be the minimum number of parallel layers of disjoint two-wire min/max comparators needed to sort \(n\) keys, and put \(L=\log_2 n\). The new compression potential lowers the asymptotic upper bound from about \(65.798092\) to **\(65.238715\)**, rounded up to six places. It also lowers the sufficient exponent for the zero-intercept bound \(66L\) from \(5{,}605{,}322{,}444\) to \(383{,}165{,}098\). This is an improvement by a factor of \(14.629\) in the exponent, not in the number of wires.

## Statements and scope

Define
\[
 a=\frac{\ln 2}{-\ln(0.9344)},\qquad b=\frac{\ln 2}{-\ln(0.8285)},\qquad
 C=\frac{38}{9}a+6b.
\]
All terminating decimals in formulas and tables denote rationals. The numerical enclosure and the asymptotic theorem are
\[
 65.2387145370114<C<65.2387145370115,\qquad
 \limsup_{n\to\infty}\frac{D(n)}{\log_2 n}\le C.
\]
The enclosure is for the particular expression \(C\), not for the true limsup. For every \(n\ge1\) the same proof family gives
\[
 D(n)\le C L + 15{,}200\sqrt{L\left(1+\frac{\log_2(1+L)}{225}\right)}.
\]
At **every** \(c>C\) there is a finite constant \(B_c\) for all positive widths and a finite cutoff after which no additive term is needed. Neither conclusion is proved at \(c=C\). For example, the exact rational \(65.238714537012\) lies strictly above \(C\), even though the two numbers look very close.

### Fourteen pairs of explicit bounds

Each row contains two different guarantees. The first is \(D(n)\le cL+B\) for **every \(n\ge1\)**. The second is \(D(n)\le cL\) for **every \(n\ge2^K\)**, including widths that are not powers of two. The listed \(h\)'s select the schedules used for each guarantee; the two \(h\)'s in the first half of the 66 row switch according to \(L\). The intercepts and cutoffs are sufficient, not claimed minimal.

| \(c\) | All-width \(h\) | All-width \(B\) | Tail \(h\) | Tail exponent \(K\) |
|---:|---:|---:|---:|---:|
| 70 | 36 | 13,245,941 | 72 | 10,175,887 |
| 68 | 61 | 21,575,596 | 126 | 29,620,016 |
| 67 | 94 | 32,529,519 | 189 | 71,991,940 |
| 66 | 207, 217 | 73,306,363 | 432 | 383,165,098 |
| 65.79809197 | 297 | 100,031,998 | 585 | 710,681,876 |
| 65.75 | 324 | 109,000,645 | 639 | 850,247,041 |
| 65.5 | 639 | 213,727,466 | 1,260 | 3,270,206,107 |
| 65.3 | 2,754 | 917,060,692 | 5,454 | 60,213,969,514 |
| 65.25 | 15,237 | 5,070,049,685 | 30,474 | 1,806,343,041,622 |
| 65.24 | 136,746 | 45,474,369,206 | 273,303 | 142,366,304,814,543 |
| 65.239 | 625,032 | 207,852,327,467 | 1,256,310 | 2,932,680,423,354,257 |
| 65.23872 | 34,016,112 | 11,311,950,627,654 | 68,774,076 | 8,336,432,978,377,222,854 |
| 65.23871454 | 66,864,688,722 | 22,235,641,321,044,486 | 133,595,253,828 | 29,939,449,980,733,758,939,753,813 |
| 65.238714537012 | 401,900,922,350,343 | 133,650,883,999,519,243,213 | 802,454,578,023,330 | 1,001,549,423,058,436,042,595,652,933,506,347 |

The previous analytic coefficient \(C_{\rm old}=\frac{17}{4}\ln(2)/(-\ln(0.9348))+6b\) exceeds \(65.79809197\). In particular the row at \(65.79809197\) also gives both results at **exactly the previous coefficient**, which used to have only a sublinear remainder. See `Grouped.at_previous`.

### Small widths and the gap

Two separate prefix statements use the column construction:
\[
\begin{aligned}
 1\le n\le 2^{128} &\implies D(n)\le 65L \le C L,\\
 1<n\le 2^{130} &\implies D(n)\le (8483/129)L<66L.
\end{aligned}
\]
At \(n=1\) all the bounds give or permit depth zero. The second prefix does not imply the \(C L\) estimate up to \(2^{130}\). At 66 the prefix and tail still leave \(2^{130}<n<2^{383{,}165{,}098}\) without a uniform zero-intercept conclusion at that coefficient. The earlier all-width \(194.45L\) and \(66L+15{,}500\sqrt L\) estimates and the earlier tails at 99 and 85 remain available. One can take the minimum of applicable estimates.

## Why the potential changes the coefficient

At a compression step on a binary word, write \(p\) for its fraction of ones and \(d\) for the number of mixed pairs divided by the number of wires. The child densities are \(p-d,p+d\), with \(0\le d\le\min(p,1-p)\). Write \(h_0(t)=-t\ln t\) with \(h_0(0)=0\), \(H(p)=h_0(p)+h_0(1-p)\), and \(X(p)=p(1-p)\). In the rest of this section \(X,H\) without an argument are evaluated at \(p\).

| Quantity | Earlier compression | New compression |
|---|---|---|
| \(A(p)\) | \(X^{3/4}\) | \(X^{7/9}-3X/8\) |
| \(Y(p)\) | \((13H-20X)/25\) | \((15H-11X+4X^2)/50\) |
| \(W(p,c)\) | \(\sqrt{A(p)(Y(p)+c)}\) | Same formula, with the new factors |
| Certified contraction \(\theta\) | \(0.9348\) | \(0.9344\) |
| Short-tree bits before the square-root loss | \(9h+15\) | \(8h+\lceil8h/9\rceil+15\) |

The ordering potential \(P(p)=X^{11/16}(1-X/8)\) and its contraction \(\phi=0.8285\) are unchanged. Define \(F(q)=\ln2/(-\ln q)\). Changing the contraction first, then changing the sparse exponent, decomposes the saving exactly:
\[
 C_{\rm old}-C
 =\frac{17}{4}\big(F(0.9348)-F(0.9344)\big)
   +\frac{1}{36}F(0.9344).
\]
The two terms lie in \((0.27560,0.27561)\) and \((0.28377,0.28378)\). The total is strictly between \(0.559377437513\) and \(0.559377437514\), about \(0.85\%\) of the old upper bound. This decomposition compares formulas. It is not a claim that either intermediate formula is optimal.

### Why search for a different exponent?

Minimizing \(\theta\) by itself misses half the opportunity. For the design calculation suppose \(A(p)\le r^\alpha\), where \(r=\min(p,1-p)\), \(0<\alpha<1\), and the other packet estimates below continue to hold. Put \(r_0=2^{-8h}\). Then
\[
 A(p)\le (r+r_0)^\alpha
      \le (r+r_0)r_0^{\alpha-1}
      =(r+r_0)2^{8h(1-\alpha)} .
\]
Since the potential takes a square root, this costs \(\lceil4h(1-\alpha)\rceil\) extra bits on the short arrival. The clock charges two short compressions, one full compression and three ordering trees per radix level. Ignoring only terms sublinear in \(h\), the corresponding target is
\[
 \frac{2(8+4(1-\alpha))+16}{8}F(\theta)+\frac{3\cdot16}{8}F(\phi)
   =(5-\alpha)F(\theta)+6F(\phi).
\]
This explains the tradeoff in the search: a higher exponent is useful even at the same contraction. It also explains why the correction to \(A\) is subtracted: it can change the difficult interior splits while retaining the upper bound \(A\le X^\alpha\) needed at low density. This calculation does not assert that every such exponent is feasible. The proof checks the selected exponent \(7/9\), including all the terms omitted here.

### The scalar test

Write \(A_\pm=A(p\pm d)\), with the same convention for other functions, and put
\[
 B_0=h_0(p-d)+h_0(2d)+h_0(1-p-d).
\]
The central certificate proves the following inequality on the entire closed split domain:
\[
 \boxed{(A_-+A_+)(Y_-+Y_++B_0)
 \le 4\theta^2 A(p)\big(Y(p)+H(p)-d\ln2\big).}
 \tag{1}
\]
The Lean definition of \(B_0\) uses \(2h_0(d)-2d\ln2=h_0(2d)\). Set \(I=H(p)-(B_0+2d\ln2)/2\). Suppose \(u,v,\eta\ge0\), \(c=I+(u+v)/2\) and \(c+d\ln2\le H(p)+\eta\). The consequence needed by the compression tree is
\[
 W(p-d,u)+W(p+d,v)\le 2\big(\theta W(p,c)+\sqrt\eta\big).
 \tag{2}
\]
Cauchy-Schwarz bounds the square of the left side by \((A_-+A_+)(Y_-+Y_++u+v)\). Here \(u+v\le B_0+2\eta\). To compare to \(4\theta^2 A(p)(Y(p)+c)\), first treat \(u+v\) as a variable. The difference of the two sides is affine in it. At zero use \(Y_-+Y_+\le 2Y(p)\), \(I\ge0\) in the case of nonpositive slope; otherwise use (1) at \(B_0\). The extra \(2\eta\) costs at most \(4\eta\), since \(A_-+A_+\le2\). This yields (2), including degenerate splits.

### A certificate on the continuum, not just a grid

Reflection reduces (1) to \(p\le1/2\). The zero endpoint is exact. For \(p>0\) use \(t=d/p\). On \(2^{-44}\le p\le1/2,\ 0\le t\le1\), a tree of horizontal and vertical cuts produces **3,209 closed cells in 43 bands**. In \((p,d)\) coordinates each is a quadrilateral. The verifier checks four corners per cell, or 12,836 tests with multiplicity.

Put \(R(z)=z^{7/9}\), \(F_1=A_-+A_+\), \(F_2=50(Y_-+Y_++B_0)\) and \(K=50(Y+H-d\ln2)\). On each cell the certificate supplies \(g>0\) and rational data for an affine function \(T(p,d)\) such that \(gF_1+F_2\le T\). The following facts explain the choice of corrections to \(A,Y\) and why the finite verification works.

1. **Upper supports.** The child terms involving \(X\) can be written as \(gR(X)-(15+3g/8)X+4(X+X^2)\). For nonnegative \(c,e\), the condition \(4\cdot7^7g^9\le 9^9 c^7e^2\) implies \(gR(X)\le cX+e\) by weighted AM-GM. Choose \(c\) so the remaining coefficient of \(X\) is nonnegative. Use tangent upper bounds for \(X\), \(X+X^2\) and \(h_0\). Using \(X+X^2\), rather than treating \(X^2\) itself as concave, is important.
2. **Corner arithmetic.** The rational scales are \(M=2^{52}\) and \(Q=M^2=2^{104}\). Bounds for \(-\ln z\) reduce the argument to \([1/2,1]\) and use eight odd terms of the atanh series with a proved remainder. Subtractions in lower bounds are guarded. When comparing against \(X^{7/9}-3X/8\), move the subtracted term to the other side before raising nonnegative quantities to the ninth power. The corner inequality entails \(uT\le u^2 A+4g\theta^2K\) for every real \(u\ge0\).
3. **Interpolation.** Both \(A\) and \(K\) are concave in the relevant coordinates. For \(A\), the map \(z\mapsto z^{7/9}-3z/8\) is increasing and concave on \([0,1]\); for \(K\), use concavity of \(Y,H\) and linearity in \(d\). For each fixed \(u\), the inequality from the previous step therefore extends to convex combinations of corners. Interpolate first on a fixed \(p\) slice and then between slices at fixed \(t\).
4. **Recover the product.** Substitute \(u=gF_1/A(p)\), legitimate here since \(A(p)>0\). The terms containing \(gF_1\) cancel and give \(F_1 F_2\le4\theta^2 A(p)K\). This is precisely (1).

### The sparse end of the interval

For \(0<p\le2^{-44}\) put \(w=-\ln p\ge30\) and \(D_0=0.999999\). The proof uses
\[
\begin{aligned}
 E(t)&=R(1-t)+R(1+t),\\
 U(t,w)&=(80+50t)w+65h_0(1-t)+15h_0(1+t)+50h_0(2t)\\
       &\qquad+58+50t+0.0000006,\\
 V(t,w)&=65w+54(0.99999999)-50t(0.693147181).
\end{aligned}
\]
The estimates are \(D_0F_1\le A(p)E(t)\), \(F_2\le pU(t,w)\) and \(pV(t,w)\le K\). The first retains the cancellation of the negative linear correction \(-3X/8\) between parent and children. Dropping that correction only in the numerator would lose precision at this endpoint.

For \(E(t)U(t,w)\le4\theta^2D_0V(t,w)\), both sides are affine in \(w\). Two rational support calculations suffice: one at \(w=30\) and one comparing slopes. These hold for all \(0\le t\le1\), not only a sampled maximizer. Multiplying the bounds gives (1) when \(F_2\ge0\); a nonpositive \(F_2\) is immediate. `CertEdge.lean` and `CertCover.lean` join this argument to the closed-cell proof.

### How close is the test to its limit?

The following obstructions are about (1) with the specified factors, not the true contraction of every possible compression algorithm. For any nonnegative \(\theta<1\) that passes the corresponding scalar test, one admissible split already forces the indicated bounds.

| Test | Exact \((p,d)\) | Necessary \(\theta\) | Necessary price with the stated weights and fixed ordering |
|---|---|---:|---:|
| Earlier factors | \((665,442)/16384\) | \(>0.93461\) | \((17/4)F(\theta)+6b>65.666752\) |
| New factors | \((973,639)/16384\) | \(>0.93437777\) | \((38/9)F(\theta)+6b>65.223589\) |

To check a witness, bound the two left factors of (1) from below and the two right factors other than \(4\theta^2\) from above. Use integer fourth or ninth powers to enclose the roots, and the logarithm bounds above for entropy. At the indicated rational \(\theta\), the lower product is strictly larger than the upper product. These are the statements `Limits.old_obstruction` and `Limits.new_obstruction` in `CompressionLimits.lean`.

Thus the old test with its original weights misses \(C\) by **more than \(0.428037\)**, even if we find a better contraction for it. With the new factors and the same ordering cost, improving the contraction number alone can save **less than \(0.015126\)**, since \(65.2387145370115-65.223589<0.015126\). The comparisons are `Grouped.old_test_gap` and `Grouped.new_test_gap`. They leave open improvements to the factors themselves, the use of Cauchy-Schwarz, the sparse estimate, the ordering potential or the physical clock.

## From a scalar contraction to physical layers

### The two arrivals

The network is organized by intervals of target ranks. An active node receives a small packet from its parent and a potentially larger collection returning from its children. A compression tree prepares each input separately. A shared ordering tree then processes the two inputs together. The comparison pattern and the start times do not depend on the keys. Densities, word families, entropy and approximation errors are analysis devices, not extra gates.

The proof works first on binary inputs. Compression tracks a finite set of reference words, with each actual output close to one reference word. Inequality (2) pays for a round of this construction. The ordering tree contracts \(P\) under the density maps \(p^2,2p-p^2\); its certificate uses 338 closed intervals. A concentration argument supplies a single wiring that works for all required reference words. The compiler turns the local operations into physical disjoint comparisons. The error and scheduling invariants then propagate through the rank tree. At termination the outstanding rank errors vanish and the last packets are sorted exactly. No approximate sorting error remains in the theorem.

### Why the compression wiring can be fixed in advance

Here is the induction that connects (2) to a whole packet. For a binary word \(x\) on \(N\) wires, let \(p_x\) be its density. A nonnegative auxiliary cost \(c(x)\) is attached to each input, not stored by the circuit. Fix a total size bound \(R\) and a noise parameter \(\eta\ge0\). Require
\[
 \mathcal M_N(c)=\sum_{x\in\{0,1\}^N} e^{N(c(x)-H(p_x))}
 \le \exp\big(N\eta-4\ln(R+1)\big).
\]
At a leaf of size \(w\), take \(c=0\), the identity circuit and the two constant reference words. The hypothesis \(5\ln(R+1)\le w\eta\) suffices for the mass bound. At a node on \(2N\) wires, compare corresponding wires of the halves, shuffle the lower and upper outputs by two fixed permutations and put copies of the child circuit in parallel. The parent cost is \(c'=I+(u+v)/2\), where \(u,v\) are the two child costs evaluated on the shuffled halves.

For uniform independent permutations, `Law.mass_expect` bounds the expected parent mass by \((N+1)^4\mathcal M_N(c)^2\). This follows by first conditioning on the pair counts, then averaging each permuted half over its weight class. Since \(N\le R\), some pair of permutations preserves the displayed mass bound at size \(2N\). The sum was taken over **all** words before the permutations were chosen.

For a particular input, the \(2Nd\) mixed pairs admit \(2^{2Nd}\) orientations giving the same compared halves and parent cost. Retaining just these words in the sum gives \(c'+d\ln2\le H(p)+\eta\), the last hypothesis of (2). This is where the common image of many binary inputs helps.

After \(j\) layers on a divisible packet of size \(M=2^j w\le R\), `Law.Packed` gives at most \(2^{2^j}\) reference words. Every output is within Hamming distance
\[
 M\left[8\theta^j W(p,c(x))+128(1-\theta^j)\sqrt\eta\right]
\]
of one of them. That word has at most twice the input count of each binary symbol. At the leaf, choose the nearer constant word and use \(\min(p,1-p)\le8W(p,0)\). At a branch, concatenate the two child reference words. The set size at most squares, the two distances add, and (2) absorbs the noise because \(128(1-\theta)\ge8\). The output never has to identify its reference word.

### How the new exponent saves bits

For the short arrival, let \(h\ge8\) be an integer, \(r_0=2^{-8h}\), \(r=\min(p,1-p)\), \(m=\lceil8h/9\rceil\), \(V=2^m\). The crucial inequalities in `Pulse/Sparse.lean` are
\[
 H(p)\le8hr+r_0,\qquad A(p)\le V^2(r+r_0).
\]
For the first, take entropy tangents at \(r_0\) and 1. For the second, \(V^9r_0\ge1\) and \(X\le r\) imply
\[
 A(p)^9\le X^7\le(r+r_0)^7
 \le \big(V^9(r+r_0)\big)^2(r+r_0)^7
 =\big(V^2(r+r_0)\big)^9 .
\]
If \(M\) denotes the packet mass and \(c\) its capacity parameter, the short-arrival bounds are \(M\le2r_0c\) and \(Mr\le r_0^2c/16\). Multiplying the preceding estimates by \(M\) before taking the square root yields
\[
 M W(p,H(p))\le V\sqrt{3(h+5)}\,r_0^2c.
\]
Hence a height \(f\) satisfying \(\theta^f\sqrt{3(h+5)}\le 2^{-(8h+m+15)}\) gives \(8M\theta^f W(p,H(p))\le r_0^3c/4096\), as required. This is the step at which \(m\), rather than \(h\), pays for sparsity. The square-root loss is still present.

### From reference words to an exact sorting network

At packet capacity \(c=2^\ell\), let \(t\) be the minority count. The local allowance is
\[
 T(t)=
 \begin{cases}
 r_0^3c/4096,& t\le r_0^2c/16,\\
 r_0^2c/32768,&t>r_0^2c/16 .
 \end{cases}
\]
The sparse calculation above is the first branch for the short arrival. For the other cases, `Pulse.prep_main` uses \(W(p,H(p))\le2\sqrt{\min(p,1-p)}\) and the appropriate height and volume bounds. The term \(136M\sqrt\eta\) fits into the smaller allowance by `Pulse.noise_room`. Thus each prepared packet has a reference word within \(2T(t)\). For a size not divisible by \(2^j\), split off the remainder, use identity wires there and allow every pattern on the remainder as part of the reference word. `Pulse.prepare` proves there is room for this enlarged set, including the case of a packet smaller than \(2^j\).

Take the product of the two reference families. One shuffle and one output ordering are selected for that whole family, using the concentration estimate in `LawConcentration` and the ordering test. A comparator does not increase Hamming distance, so the estimate transfers to the true binary inputs. `Pulse.joint_order` bounds the number of zeros after the correct zero prefix by \(8T(t)\) for the joined packet. The reserve comparisons then give both a uniform wrong-side bound and a relative bound for rare low and high keys in the middle portion. The latter is stronger than a small absolute error when very few keys are on one side of a cut.

For large packets both arrivals use compression; for intermediate packets the returning arrival uses sorted columns; for small packets the receiver sorts exactly. The first round has a separate full-height allowance. In `Pulse.staggered`, if the two arrivals are at times \(s_1,s_2\), their preparation heights are \(j_1,j_2\) and the common ordering height is \(p_o\), the conditions for deadline \(T_0\) are \(s_i+j_i+p_o\le T_0\) for **each** \(i\). Charging \(j_1+j_2+p_o\) serially would lose the point of the construction. `Pulse.times` proves the required inequalities for the clock below. The final ledger induction controls all rank cuts at once; the last packets use the exact receiver. The layers are fixed in advance and no gate evaluates a density, a logarithm or a rank test.

### Choosing and checking the heights

Set \(x=8h-4\) and use radix \(2^x\). Let \(f,u,p_o\) be the short, full and common ordering heights. The clock accepts only schedules satisfying
\[
\begin{aligned}
 90h\le f\le93h+196,\qquad &\theta^f\sqrt{3(h+5)}\le 2^{-s_h},\\
 163h\le u\le165h+207,\qquad &\theta^u\le2^{-(16h+20)},\\
 58h\le p_o\le59h+67,\qquad &\phi^{p_o}\le2^{-(16h+18)},
\end{aligned}
\qquad s_h=8h+\lceil8h/9\rceil+15.
\tag{3}
\]
The lower bounds on the first two heights have changed; the proof checks that the clock and packet estimates still work. The initializer keeps its previous upper-endpoint heights at \(2h\).

For the finite table take \(P_0=10^{15}\), \(J=10215775498537319\), \(J_o=3684240034975649\). In `BitPrices.lean`, finite sums for \(2\,\operatorname{atanh} z=\ln((1+z)/(1-z))\), with a rigorous remainder, give
\[
 (J-1)/P_0<a\le J/P_0,\qquad
 (J_o-1)/P_0<b\le J_o/P_0.
\]
These imply \(\theta^J\le2^{-P_0}\) and \(\phi^{J_o}\le2^{-P_0}\) without expanding powers with quadrillions of digits. With \(v=128\) choose \(j\) least such that \((3(h+5))^v\le 2^j\). The table uses
\[
 f=\left\lceil\frac{J(2v\,s_h+j)}{2vP_0}\right\rceil,\quad
 u=\left\lceil\frac{J(16h+20)}{P_0}\right\rceil,\quad
 p_o=\left\lceil\frac{J_o(16h+18)}{P_0}\right\rceil.
\]
Raising the first test in (3) to \(2v\) absorbs the square root with the integer inequality for \(j\). Lean verifies each actual tuple \((h,f,u,p_o,v,j)\); it does not trust how the tuple was selected or require \(j\) to be minimal.

### The per-level charge and the fixed cost

In this section \(A\) denotes the charge per radix level, not the scalar factor \(A(p)\). Define
\[
 D_\downarrow=f+p_o,\qquad
 \beta=\left\lceil\frac{u-f}{2}\right\rceil,\qquad
 D_\uparrow=D_\downarrow+2\beta=u+p_o+((u-f)\bmod 2).
\]
Set \(w=48h+60+\lfloor h/64\rfloor\), \(H_f=f+w\), \(H_u=u+w\). Two transitions account for exact sorting on small packets and the use of sorted columns on intermediate ones. The surcharges are recomputed, not copied from the earlier construction:
\[
\begin{aligned}
 \sigma&=\left\lceil(197H_f-D_\uparrow)/x\right\rceil,&
 \lambda&=\left\lceil(196w+p_o-D_\uparrow)/x\right\rceil,\\
 \gamma&=\left\lceil(\sigma+14)/(x-1)\right\rceil,&
 \tau&=\left\lceil(\sigma+\gamma)/14\right\rceil .
\end{aligned}
\]
In particular \(\sigma+\gamma\le14\tau\le\gamma x\). The proof charges two downward journeys, one upward journey and the 14-step-cycle surcharge:
\[
 A=2D_\downarrow+D_\uparrow+\tau
   =2f+u+3p_o+((u-f)\bmod 2)+\tau.
\tag{4}
\]

For a direct reconstruction of the intercept let \(\ell=2x+3\), \(z=H_f+x-1\), \(z'=H_u+x-1\), \(m=z-\ell\) and \(R_m=\sum_{i=1}^{17}\min(m,ix)\). The fee and the constant in the power theorem are
\[
\begin{aligned}
 W_{\rm fee}&=(\sigma-17\cdot197)m+197R_m+\lambda(z'-z),\\
 F_{\rm pow}&=\big(448h+275+W_{\rm fee}+\gamma(z'-\ell)+784(4h)+12\tau\\
 &\hspace{6em}{}-8D_\downarrow-4\beta\big)_+ .
\end{aligned}
\tag{5}
\]
Here \(t_+=\max(t,0)\). `Pulse.network_power` gives a comparator network on \((2^x)^d\) wires of depth at most \(Ad+F_{\rm pow}\) whenever the integer \(d\ge64\). This is a statement about a sorting network, not just a recurrence for a numerical estimate.

### Restricting to arbitrary widths

If \(L>63x\), choose \(d=\lceil L/x\rceil\), then restrict the power network to its first \(n\) wires. Conceptually the deleted wires hold largest sentinels. Since each physical comparator sends the minimum to the smaller index, this restriction does not disturb the retained outputs and does not increase depth. It gives
\[
 D(n)\le(A/x)L+B,\qquad B=F_{\rm pow}+A.
\tag{6}
\]
The extra \(A\) pays for the rounded level count. For smaller widths the earlier \((584/3)L\) construction suffices because \(B\ge196\cdot63x\) on these schedules. This proves the all-width estimates when \(A/x\le c\).

For a tail choose \(c=r/s\) with \(\Delta=rx-sA>0\), and set
\[
 d=\left\lceil\frac{sB}{\Delta}\right\rceil,\qquad
 K=\left\lceil\frac{s(Ad+F_{\rm pow})}{r}\right\rceil .
\]
Lean checks \(d\ge64\), \(s(Ad+F_{\rm pow})\le rK\) and that the padded bound (6) is at most \(cL\) at and beyond \(L=xd\). On \(K\le L\le xd\), restrict the single \(d\)-level power network instead, paying no extra level. The two cases meet at \(xd\). This is `Grouped.last_cell`, and is why the reported \(K\)'s cover the first partial block as well as all subsequent widths.

## Worked example at 66

The all-width and the no-intercept conclusions use different parameter choices. The following numbers come directly from (3) through (6).

| Quantity | Earlier part of all-width bound | Later part of all-width bound | Tail |
|---|---:|---:|---:|
| \(h\) | 207 | 217 | 432 |
| \(x\) | 1,652 | 1,732 | 3,452 |
| \(f,u,p_o\) | 18,998; 34,039; 12,269 | 19,908; 35,674; 12,858 | 39,435; 70,816; 25,532 |
| \(D_\downarrow,D_\uparrow\) | 31,267; 46,309 | 32,766; 48,532 | 64,967; 96,349 |
| \(\tau\) | 246 | 246 | 244 |
| \(A\) | 109,089 | 114,310 | 226,527 |
| \(66x-A\) | \(-57\) | 2 | 1,305 |
| \(F_{\rm pow}\) | 69,991,029 | 73,299,356 | 144,625,976 |
| \(B\) | 70,100,118 | 73,413,666 | 144,852,503 |

### Fixed overhead for all positive widths

After subtracting \(66L\) from the first two affine bounds, the remainders are
\[
 70{,}100{,}118+\frac{57}{1652}L,\qquad
 73{,}413{,}666-\frac{2}{1732}L.
\]
Choose the first through \(L=2370233901168/25507\) and the second after that. The common value at their intersection bounds the smaller remainder everywhere. Consequently,
\[
 \boxed{D(n)\le 66L+\frac{1{,}869{,}825{,}388{,}014}{25{,}507}
 <66L+73{,}306{,}363\quad(n\ge1).}
\]
This improves the previous integer overhead \(281{,}640{,}184\). If one prefers a single large-width schedule rather than the switch, \(h=217\) gives \(66L+73{,}413{,}666\) with the same small-width fallback.

### Zero overhead for all sufficiently large widths

At \(h=432\), `Grouped.power_66` states that for every \(d\ge64\) there is a sorting network on \((2^{3452})^d\) wires of depth at most \(226527d+144625976\). With \(d=110999\),
\[
\begin{aligned}
 x(d-1)&=383{,}165{,}096,\qquad xd=383{,}168{,}548,\\
 Ad+F_{\rm pow}&=25{,}288{,}896{,}449=66\cdot383{,}165{,}098-19,\\
 66xd-(Ad+B)&=1{,}192 .
\end{aligned}
\]
The first cost inequality starts the bound inside the partial block. The second sustains it when the affine estimate takes over. In particular
\[
 \boxed{D(n)\le66\log_2 n\qquad(n\ge2^{383{,}165{,}098}).}
\]
Neither the network nor its proof is obtained by dividing the all-width intercept by \(66-C\). The parameters differ, and the argument accounts for both sides of a rounding boundary.

## What the exact coefficient means

### Infimum of the stated schedule costs

Taking logarithms in (3), even discarding the square-root loss, forces \(f\ge a(80h/9+15)\), \(u\ge a(16h+20)\), \(p_o\ge b(16h+18)\). Equation (4) and \(x=8h-4\) give \(A/x>C\) at every admissible finite schedule, since
\[
 \frac{2(80/9)a+16a+3(16)b}{8}=\frac{38}{9}a+6b.
\]
To approach the coefficient, set \(h=t^2\) for an integer \(t\ge64\). Round \(a(s_h+t)\), \(a(16h+20)\) and \(b(16h+18)\) up to get the three heights. The extra \(t\) bits cover the square-root loss. The upper bound is \(A\le Cx+21t+1371\), so \(A/x\le C+6/t\). Thus \(C\) is the infimum of the **charged ratios in this family**, not a lower bound for sorting.

For any \(\varepsilon>0\), choose \(t=\lceil12/\varepsilon\rceil+64\) and compute that schedule's \(x,B\) as above. The following two constructive bounds on costs use the same choice of \(t\):
\[
\begin{aligned}
 D(n)&\le (C+\varepsilon)L+\max(B,196\cdot63x) &&(n\ge1),\\
 D(n)&\le (C+\varepsilon)L &&
 \left(L\ge\max\{63x+1,2B/\varepsilon\}\right).
\end{aligned}
\]
The second statement is an eventual **pointwise** bound with explicit cutoff. It gives a mathematical meaning to the asymptotic result independent of any convention for a limsup of an unbounded sequence.

### The sublinear remainder for every width

Put \(k=\log_2(1+L)\) and \(s=\sqrt{L(1+k/225)}\). For \(s\ge5900\) choose \(h=\lceil s/46+1/2\rceil\) and \(r=\lceil4k/15\rceil\). The short tree takes the smaller of the standard height and \(\lceil a(s_h+r)\rceil\). This works because \(3(h+5)\le s\) and
\[
 \log_2((1+L)(1+k/225))\le k+2k/225\le4r.
\]
Thus \(\sqrt{3(h+5)}\le2^r\). Round the full and ordering heights as before. For \(h\ge128\) the proof gives \(\tau\le252\), \(B\le45000x\), and at the chosen parameters \(A\le Cx+21r+1248\le Cx+1270(1+k/225)\). Since \(8s/46\le x\le8s/46+8\),
\[
 (A/x)L\le CL+7303s,\qquad B\le7897s.
\]
Together they give the stated \(15200s\) remainder.

For \(s\le5900\), split using \(t=\sqrt L\le s\). The auxiliary bounds in this table are only used on the indicated intervals. The threshold of each applicable affine estimate is checked before using it.

| Interval for \(t\) | Actual estimate used |
|---|---|
| \([0,100]\) | \((584/3)L\) |
| \([100,130]\) | \(66L+15500t\) |
| \([130,490]\) | Relay \(h=5\): \((3606/40)L+1555985\) |
| \([490,1550]\) | Relay \(h=17\): \((9905/136)L+5601142\) |
| \([1550,2110]\) | Relay \(h=27\): \((15182/216)L+10751101\) |
| \([2110,3360]\) | New heights \(h=58\): \((31325/460)L+20570819\) |
| \([3360,5900]\) | New heights \(h=99\): \((52718/788)L+34191634\) |

For instance \(k\ge13\) when \(t\ge100\), giving \(15200s\ge15610t\). The next two comparisons use \(k\ge17,21\) giving \(15200s\ge15750t,15850t\), respectively. Subtract \(65.23t^2\), a lower estimate for \(CL\), and compare the remaining convex quadratic to the appropriate linear allowance on each interval. These are inequalities for all intermediate real \(t\), not just integer endpoints.

### Which improvements are ruled out by the accounting?

Write \(P_Q(L)=(A/x)L+B\) for a schedule \(Q\). Even if all padding is given away, the expression \(T_Q(L)=(A/x)L+F_{\rm pow}\) satisfies
\[
 CL+13700s\le T_Q(L)\le \min\{P_Q(L),Ad+F_{\rm pow}\}
 \qquad (L\ge0,\ L\le xd).
\]
Here \(T_Q\) is **not** asserted to be a depth upper bound. The two terms to its right are charges, not necessarily actual depths. These inequalities do not prove a lower bound on \(D(n)\).

The fixed-cost floor is \(F_{\rm pow}\ge41000x\), using \(m\ge16x\), \(R_m\ge152x\), \(\lambda\ge1150\) and the lower bound on \(\sigma x\) in (5). Retaining the square root in (3) gives
\[
 2f\ge a\big(2s_h+\log_2(3(h+5))\big).
\]
Together with \(\tau\ge240\), the other two heights and \(x\le4\cdot3(h+5)\), this implies \(A\ge Cx+1190+(51/5)\log_2 x\). With \(y=L/x,\ v=\log_2 x\), use
\[
 kL\le(6+2v)L+y^2/32,\qquad
 T_Q(L)-CL\ge(1190+51v/5)y+41000x .
\]
The first follows from \(1+L\le64x^2(1+L/(64x^2))\) and \(\log_2(1+t)\le2t\) for \(t\ge0\). Square the last right side and subtract \(((1178+51v/5)y-41000x)^2\). The difference is
\[
 (28416+244.8v)y^2+(194176000+1672800v)L\ge13700^2s^2.
\]
This proves the cost floor uniformly over the schedules, including choices made separately for each width. In this accounting, rounding the number of levels more carefully cannot alone turn the \(CL\) asymptotic statement into \(CL+O(1)\).

There are two useful numerical consequences at 66:

- **Zero overhead:** If \(L>0\) and \(T_Q(L)\le66L\), then \(13700^2(1+k/225)\le(0.7612854629886)^2 L\). First \(k\ge0\), then \(k\ge28\), give \(L>364{,}153{,}143\). The sufficient exponent \(383{,}165{,}098\) is less than 5.3% above that obstruction for the cost formula.
- **Fixed overhead:** At \(L=91{,}000{,}000\) we have \(k\ge26\) and \(s\ge10075\), so \(T_Q(L)>66L+68{,}750{,}522\). The integer intercept \(73{,}306{,}363\) is less than 6.7% above this value for the cost formula.

A different clock or a different analysis need not satisfy these constraints. In particular the estimates do not preclude the small-width column bounds.

## Lean proof map and reproducibility

The project directory is `AKS-Compression`. The namespace `AKS701` is a historical name, not the new coefficient. Start with `AKS701/GroupedAudit.lean`. Its `same_wiring` theorem chooses, for each width, a single list of layers **before** quantifying over linearly ordered types and input values. Every layer consists of pairs of increasing indices and no two pairs share a wire. Applying the min/max comparisons produces a nondecreasing permutation of the original input, including repeated keys.

| Question | Files or theorems under `AKS701` |
|---|---|
| What are the new factors and the scalar test? | `LawEntropy.lean`: `Y`, `Y_concave`; `LawPotential.lean`: `A₀`, `W`, `CompressionTest`, `contract`; `LawRates.lean`: `θ₀`, `φ₀` |
| Why do the rational checks suffice? | `CertDefs`, `CertLog`, `CertTools`, `CertInterp`, `CertPlane`, `CertCorner`, `CertEdge`, `CertData`, `CertCover`; conclusion `Law.Cert.compression_test` |
| How can one rule out the old test at the new rate? | `CompressionLimits.lean`: `old_obstruction`, `new_obstruction`, `old_price_floor`, `new_price_floor`; `GroupedAudit.lean`: `old_test_gap` and `new_test_gap` |
| How are binary packets processed? | `LawCompress`, `LawConcentration`, `LawPolar`, `LawTwo`, `LawPacket`, `LawPhysical`; unchanged ordering certificate in `PolarCheck` and `PolarData` |
| Where does the shorter tree enter? | `Pulse/Heights.lean`: `liftBits`, `shortBits`, `Box`, `Heights`; `Pulse/Rates.lean` and `Pulse/Sparse.lean`: `power_line`, `fast_potential`, `fast_cost` |
| How do the constants become integral heights? | `BitPrices.lean`: `comp_price`, `ord_price`, `coefficient_interval`, `gains`; `Pulse/Grouped.lean`: `exchange`, `short_test`, `Checks`, `schedule` |
| Why is the price achievable with disjoint comparisons? | `Pulse/Parameters.lean`, `Pulse/Tariff.lean`, `Pulse/Clock.lean`, `Pulse/Receiver.lean` (including Physical), `Pulse/Finish.lean` (including Ledger, Induction and Start) and `Pulse.network_power` in `Pulse/Bound.lean` |
| How are nonpowers, first partial blocks and schedule switches handled? | `Pulse/Bound.lean`: `Pulse.arbitrary`, `Pulse.at_log` and the Payment section; `GroupedBounds.lean`: `last_cell`, `switched_66`, `tail_price`, `power_66`, `at_previous` |
| Where are the asymptotic statements and remainder? | `GroupedRate.lean`: `strict_price`, `price_infimum`, `affine_above`, `epsilon_bound`, `limsup_bound`, `eventual_networks`; `GroupedEnvelope.lean`: `Envelope.bound` |
| What limits the cost formula? | `GroupedFloor.lean`: `fixed_floor`, `level_floor`, `relaxed_floor`, `power_floor`; `GroupedEnvelope.lean`: `no_fixed_relaxed`, `power_zero_66`, `power_offset_66` |
| Is every row covered? | `GroupedBounds.lean`: `affine_…` and `depth_…`; `GroupedAudit.lean`: `Row`, `Table`, `all_rows`, `same_wiring`, six `verified_…` raw statements, plus `RangeAudit.lean` for previous results |

The joint theorem can select a minimum-depth witness after the separate existence bounds have been proved. This is what allows simultaneous guarantees at a width. The separate raw statements at 66, 65.24 and 65.238714537012 obtain their comparators through the individual constructions. The proof uses nonconstructive choices. It does not provide an efficient wiring generator or claim to have simulated these widths.

For the build, axiom audit, specification comparison, fresh replay and independent integer checks, see `README.md` in the archive. The comparison uses the [pinned comparator-network specification](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/contributions/UpperBoundContrib/Spec.lean). The separate [upstream manifest](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/TRUSTED.sha256) has one mismatch at the pin, [`scripts/tickets`](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/scripts/tickets). This script is not imported by the proof. The archived comparison records both hashes; a successful local proof check is not an upstream CI pass.

The common-image compression and ordering ideas build on [Anton Totomanov's sorting-network size construction](https://hexagonmath.org/pdf/2612.03792v1); see also [An improved upper bound on the size of sorting networks](https://hexagonmath.org/pdf/2612.05442v1). A bound on the number of gates alone is not a bound on every dependency path. The scheduling and physical-depth arguments above address that separate question. This is AI-assisted mathematical work, not a claim of priority, optimality, peer review or external acceptance.
