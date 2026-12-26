# Sorting networks below 64: two-step compression with separate endpoint bounds

The new asymptotic upper coefficient is **63.8680721302**, compared with 64.9735074888 in the four-term proof. Two changes account for the improvement. First, the compression potential remembers the spread at the next layer and the proof charges for both child spreads together. Second, the proof uses different supporting inequalities at the two ends of the right child's allowed spread. Both changes are in the analysis: neither asks a comparator to look ahead.

## What is proved

Let \(D(n)\) be minimum parallel depth on \(n\) wires, \(L=\log_2 n\), and \(F(t)=\ln(2)/(-\ln t)\) for \(0<t<1\). All logarithms in the entropy calculation are natural; the sorting bound uses binary logarithms. In the model of the [pinned comparator-network project](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/best/README.md), a comparator on \(i<j\) puts the smaller value on \(i\) and the larger on \(j\). Comparators in a layer have disjoint endpoints.

Define
\[
 \theta=\frac{29144819}{31250000}=0.932634208,\quad \phi=\frac{8285}{10000},\quad
 a=F(\theta),\quad b=F(\phi),\quad
 C=\frac{416}{99}a+6b .
\]
The exact bounds on the coefficient and the two gains proved in `FacePrice.lean` and `FaceRate.lean` are
\[
\begin{aligned}
 63.868072130218711 &< C < 63.868072130218723,\\
 1.105435358544 &< \frac{449}{107}F(0.9344)+6b-C < 1.105435358545,\\
 0.042284193296 &< \frac{416}{99}F(0.9327)+6b-C < 0.042284193297.
\end{aligned}
\]
The last line isolates the improvement over the first two-step proof, whose coefficient was about \(63.9103563235\). All these comparisons are between upper bounds, not between achieved depths and the unknown true asymptotic minimum.

- **At the exact \(C\):** For every \(n\ge1\),
  \[
    D(n)\le C L+16050\sqrt{L\left(1+\frac{\log_2(1+L)}{128}\right)}.
    \tag{1}
  \]
  The remainder is \(o(L)\) as \(n\to\infty\), not a constant. This proof does not give \(CL+O(1)\) at exactly \(C\).
- **With any positive slack:** For every fixed \(\varepsilon>0\), there is an explicit \(B_\varepsilon\) independent of \(n\) such that \(D(n)\le (C+\varepsilon)L+B_\varepsilon\) for all \(n\ge1\). Also \(D(n)\le(C+\varepsilon)L\) for every sufficiently large integer \(n\). The proof constructs both witnesses directly, not by extrapolating a limsup.
- **At 64:** The all-width bound is \(64L+575{,}445{,}264\). A different choice of parameters gives \(64L\) for all \(n\ge 2^{17{,}524{,}535{,}651}\).
- **At the small end:** A separate column construction gives \(D(n)\le(7970/125)L=63.76L\) for \(1\le n\le 2^{126}\). This includes widths in the thousands. It does not bridge the gap between the small-width result and the large-width theorem at 64.
- **Uniformly without an additive term:** The inherited \(194.45L\) estimate still holds at every positive width. The new coefficient is not a replacement for that estimate on the whole range.

For each width the proof supplies one list of disjoint comparator layers meeting all applicable clauses of the formal table. It chooses the list before the ordered type and the input. The output is nondecreasing and a permutation of the input, including for repeated keys. See `AKS701.Separated.same_wiring` and, for a computable but impractical choice, `AKS701.Separated.Exhaustive.computed_wiring`.

### Sixteen explicit pairs

Read one row as two theorems: \(D(n)\le cL+B\) for **all** \(n\ge1\), and \(D(n)\le cL\) for **all** \(n\ge 2^K\). The two \(h\)'s are scales for different networks. The entries in the last column are exponents, not widths. Decimal coefficients in this table are exact rationals.

| \(c\) | All-width \(h\) | All-width \(B\) | Tail \(h\) | Tail exponent \(K\) |
|---:|---:|---:|---:|---:|
| 66 | 98 | 33,011,750 | 221 | 66,421,681 |
| 65 | 205 | 67,492,567 | 416 | 234,677,748 |
| 64.5 | 369 | 120,003,699 | 741 | 753,959,340 |
| 64.1 | 1,012 | 325,876,818 | 2,004 | 5,628,809,210 |
| 64 | 1,791 | 575,445,264 | 3,689 | 17,524,535,651 |
| 63.99 | 1,937 | 622,125,950 | 3,898 | 20,514,257,416 |
| 63.95 | 2,903 | 931,754,879 | 5,817 | 45,728,438,918 |
| 63.92 | 4,614 | 1,479,552,676 | 9,305 | 114,573,900,985 |
| 63.91 | 5,718 | 1,832,896,458 | 11,358 | 176,125,022,930 |
| 63.9 | 7,526 | 2,411,566,171 | 15,172 | 304,080,432,569 |
| 63.88 | 20,458 | 6,553,193,951 | 41,380 | 2,213,153,757,383 |
| 63.87 | 129,169 | 41,360,882,482 | 257,277 | 86,490,907,096,415 |
| 63.869 | 271,754 | 87,017,970,688 | 547,002 | 378,242,181,336,368 |
| 63.8681 | 9,484,522 | 3,037,035,501,590 | 18,898,830 | 437,958,152,721,155,173 |
| 63.868073 | 316,739,245 | 101,422,974,489,260 | 633,668,462 | 468,818,336,269,414,375,877 |
| 63.868072131 | 381,387,972,510 | 122,124,123,729,492,189 | 768,867,005,491 | 628,409,828,521,444,853,245,510,439 |

The last row uses \(63.868072131=63868072131/10^9\), strictly larger than \(C\). Its tiny positive slack is essential. Rounding the analytic coefficient down to \(63.868\) would not give a proved upper bound. The listed exponents are sufficient, not claimed minimal.

At 65, the four-term proof had intercept \(2{,}842{,}408{,}699\) and sufficient exponent \(454{,}068{,}575{,}416\). The new intercept is smaller by a factor of about 42.11 and the sufficient exponent by about 1,934.86. This compares **exponents**, not widths. At 66, the previous exponent was \(258{,}653{,}853\), now \(66{,}421{,}681\). The bound \(66L\) also holds for \(n\le2^{130}\); the intervening range is not covered by these two zero-intercept results.

### Limitations of the Lean proofs

- **Exact coefficient:** At \(C\), the proofs give neither \(D(n)\le CL+O(1)\) nor \(D(n)\le CL\) for all sufficiently large \(n\). Those guarantees use \(C+\varepsilon\) with \(\varepsilon>0\).
- **Uniform coverage:** The small-width and tail bounds do not establish \(D(n)\le64L\) throughout the gap \(2^{126}<n<2^{17{,}524{,}535{,}651}\).
- **Optimality:** The conditional lower bounds constrain specific proof methods, not all sorting networks. The proofs do not show that \(C\), the overheads or the cutoffs are optimal.
- **Practical construction:** Fixed wiring exists, but the verified generator searches exhaustively. The proofs establish neither efficient generation of large networks nor a hardware speedup.
- **Scope of verification:** Lean checks the formal statements and witnesses, not the prose or the Python search code. Verification does not establish novelty or replace peer review.

### How to read the proof

The key estimates are (2), which limits the costs of the two children together, and (4), which turns that limit into decay per layer. The argument for (5) explains precisely why using two supporting inequalities helps. Equations (8) and (9) then price the physical wiring on power and nonpower widths. The sections on the two worked examples and conditional limits can be read independently of the detailed counting argument.

## The new information in the compression step

### Which quantities the proof sees

Consider a Boolean word on \(2N\) wires. Compare corresponding wires of its two halves, then permute the lower and upper outputs separately and run a copy of the child compressor on each. If \(p\) is the parent's fraction of ones and \(2Nd\) of the \(N\) pairs are mixed, the two child densities are \(p-d\) and \(p+d\). Thus \(0\le d\le\min(p,1-p)\); this condition is called `Split`. The spread \(d\) is half the fraction of pairs that differ.

Write
\[
\begin{aligned}
 h_0(t)&=-t\ln t,\quad h_0(0)=0,\qquad
 H(p)=h_0(p)+h_0(1-p),\\
 X(p)&=p(1-p),\qquad \rho(p)=\min(p,1-p),\\
 J(p,d)&=h_0(p-d)+2h_0(d)+h_0(1-p-d),\\
 I(p,d)&=H(p)-J(p,d)/2,\qquad B_0(p,d)=J(p,d)-2d\ln 2.
\end{aligned}
\]
In this section \(c\) denotes a nonnegative proof cost, not the coefficient in the table. Let \(u,v\) be child costs and \(\ell,r\) the spreads at the children's own first comparisons. A leaf has cost and spread zero. Set
\[
 c=I(p,d)+(u+v)/2,\qquad
 Q(p,d,\ell,r)=\frac{2d\ell}{2(1-p)+d}+\frac{2dr}{2p+d}.
\]
Use zero for a term with a zero denominator. The new inequality, valid for the selected fixed permutations and every input, is
\[
 \boxed{\quad c+d\ln 2+\tfrac12 Q(p,d,\ell,r)\le H(p)+\eta .\quad}
 \tag{2}
\]
Here \(\eta\ge0\) is the slack in the counting estimate. The child caps \(u\le H(p-d)+\eta\) and \(v\le H(p+d)+\eta\) are preserved separately. Equivalently, (2) says \(u+v\le B_0-Q+2\eta\). The earlier argument only subtracted the orientation cost \(d\ln2\) from the parent entropy. The extra \(Q\) rules out cases where a high pair of costs and large future spreads were previously allowed at the same time.

### Why the two child charges can be added

The important obstacle is that the lower and upper words are related coordinate by coordinate. The two charges cannot be justified by assuming that neighboring layers or their bad orientations are independent. The new counting argument uses a simultaneous minimum.

1. **Repair a single child.** Mark the \(1,0\) comparisons of a child word. Turning such a pair into \(0,1\) does not affect its compared halves, hence does not change its number of ones, cost or spread. It strictly decreases the inversion count. Here an inversion means a reversed pair in that one layer, not an arbitrary inverted pair of positions.
2. **Choose one representative.** Fix the two parent shuffles. Among compatible pairs of words \(x\le y\) having the same respective counts, shuffled child costs and shuffled child spreads as the original pair, minimize the sum of the two inversion counts. A zero in the lower word that would turn into a one during a repair must be blocked by a zero in the upper word. Otherwise the repair preserves compatibility and improves the minimum. A one in the upper word that would turn into a zero must likewise be blocked by a one in the lower word. This gives both constraints on the same representative. It does not require two proposed repairs to commute.
3. **Pay for the blocked positions.** Among the lower zeros, the fraction protected by upper zeros is \((1-p-d)/(1-p+d)\). Among upper ones, the fraction protected by lower ones is \((p-d)/(p+d)\). If \(s\) is such a protected fraction, averaging over the permutations that preserve the child word bounds the blocking probability for \(k\) marked positions by \((N+1)s^k\). The finite uniform subset is not replaced by independent bits without a bound. The polynomial factor comes from the proved comparison with a Bernoulli law.
4. **Recover a charge from orientations.** A mixed pair has one clean orientation of weight 1 and one reversed orientation of weight \(s\). The factor \(2/(1+s)\) cancels their mean. For a word \(z\) of length \(N\), with child cost \(c_z\), spread \(e_z\) and \(k_z\) inversions, write \(w(z)=\exp(N(c_z-H(p_z)))\). The exact identity is
   \[
       \sum_z w(z)\left(\frac{2}{1+s}\right)^{Ne_z}s^{k_z}
       =\sum_z w(z).
   \]
   It holds also for leaves. For \(s=(t-d)/(t+d)\), the log reward \(\ln(2/(1+s))\) is at least \(2d/(2t+d)\), by the first term of the series for \(\ln((1+z)/(1-z))\) at \(z=d/(2t+d)\). Applying this to \(t=1-p\) and \(t=p\) gives the coefficients of \(\ell\) and \(r\) in \(Q\). The empty-color cases are checked separately in Lean.

The representative is used only to lower-bound a sum. The actual word is not replaced inside the network. This is what lets the proof remember one more split without asking the circuit to inspect that split in advance.

### Selecting the permutations before seeing any input

Let \(\mathcal M_N=\sum_z w(z)\). For the parent, form a second sum \(\widetilde{\mathcal M}_{2N}\) using just blocked representatives and replacing the cost by \(c+Q/2\). Each parent word has a representative with the same density, spread and lifted cost. All \(2^{2Nd}\) orientations of its mixed positions have these same values and satisfy both blocking tests. Consequently, for every parent word,
\[
 \exp\!\left(2N(c+Q/2+d\ln2-H(p))\right)
 \le \widetilde{\mathcal M}_{2N}.
 \tag{3}
\]
The ordinary first moment is bounded by \((N+1)^4\mathcal M_N^2\). Conditioning and the orientation identity bound each blocked child factor by \((N+1)^2\mathcal M_N\); summing the remaining pair weights costs at most another \((N+1)^2\). Thus the second first moment is at most \((N+1)^6\mathcal M_N^2\), and their sum is at most \((N+1)^7\mathcal M_N^2\) for \(N\ge1\).

Fix an upper bound \(R\) on the sizes used and maintain
\[
 \mathcal M_N\le\exp\!\big(N\eta-7\ln(R+1)\big).
\]
The leaf estimate follows from \(8\ln(R+1)\le w\eta\) at leaf width \(w\). At a branch, the first moment of the sum of the two masses is at most \(\exp(2N\eta-7\ln(R+1))\). Choose one pair of permutations with sum no larger than its mean. The ordinary term preserves the induction, and (3) applied to the other term gives (2). There was a sum over all words before minimization over permutations, so this is one choice for every word. The formal handoffs are `Swaps.representative`, `Swaps.multiplicity`, `Swaps.piece_bound`, `Swaps.tilted_expect` and `Swaps.choose` in `AKS701.Law.Two`.

## The potential and its contraction

Define the bounded memory \(m(p,d)=\min\{d,16X(p)/25\}\) and the following functions:
\[
\begin{aligned}
 A(p)&=X(p)^{3/4}-0.096 X(p),\\
 Y(p)&=0.406H(p)-0.612X(p)+0.096X(p)^2,\\
 Z(p,d)&=Y(p)+0.036m(p,d),\\
 W(p,c,d)&=\sqrt{A(p)(Z(p,d)+c)},\\
 T(p,c)&=2^{23}(\rho(p)+c)^{89/99},\\
 V(p,c,d)&=\min\{W(p,c,d),T(p,c)\}.
\end{aligned}
\]
The cap keeps the value sensitive to the next spread when that spread is small. Above \(16X(p)/25\), larger spread still costs entropy in (2) but no longer increases \(W\). The sparse term \(T\) controls the short packets when one of the two symbols is very rare.

For any split satisfying (2), with nonnegative costs and child spreads and both child caps, `Law.Two.Sharp.contract_two` gives
\[
 \frac{V(p-d,u,\ell)+V(p+d,v,r)}2
 \le 0.932634208\,V(p,c,d)+\sqrt{\eta}.
 \tag{4}
\]
The factor is per comparison layer of the compression tree. The name “two-step” describes the information used in the proof, not a contraction that has to be applied once every two layers.

### The interior estimate

Use subscripts \(-,+\) for the arguments \(p-d,p+d\), and put \(\alpha=A_-+A_+\), \(b_*=4\theta^2A(p)\). Cauchy–Schwarz bounds the squared sum of the two child \(W\)'s by \(\alpha(Z_-+Z_++u+v)\), where the children use their own spreads. After substituting \(c=I+(u+v)/2\), the comparison with \(4\theta^2 W(p,c,d)^2\) is affine in \(u+v\).

- **If \(\alpha\le b_*/2\):** The comparison is most demanding at zero total child cost. Concavity of \(Y\), the memory caps, and the tangent estimate \(I(p,d)\ge X(p)/2-d\ln2\) give \(Z_-+Z_+\le2(Z(p,d)+I)\). The tangent calculation uses \(p^2,X(p)/2,(1-p)^2\) for the three distinct arguments of \(J\).
- **If \(\alpha>b_*/2\):** Set \(s=m(p-d,\ell)\) and \(t=m(p+d,r)\). The verified test chooses \(q\le Q(p,d,s,t)\) for which
  \[
    \alpha\big(Y_-+Y_++0.036(s+t)+B_0-q\big)
     \le b_*\big(Z(p,d)+H(p)-d\ln2-q/2\big).
     \tag{5}
  \]
  This allows the relaxed endpoint \(u+v=B_0-q\). A further \(2\eta\) in the total costs contributes at most \(4\eta\) in the squared comparison, since \(\alpha\le2\). Taking square roots gives the required \(W\) estimate.

### Why the two endpoints need different bounds

The test in (5) is proved on a continuum, not assumed on the basis of numerical sampling. Complementation and exchange of the two children reduce to \(0<p\le1/2\), with \(d=px\), \(0\le x\le1\). The case \(p=0\) is dealt with directly. For \(0<p\le2^{-32}\), the edge argument divides the entropy estimates by \(p\), retains the negative correction in \(A\), and checks a starting value and slope for \(-\ln p\ge22\).

For the remaining region use the coordinates \((p,x)\) with \(d=px\). The clipped child memories \(s,t\) belong to the rectangle
\[
 0\le s\le 16X(p-d)/25,\qquad 0\le t\le16X(p+d)/25.
\]
The proof encloses each upper side by an affine tangent bound for \(16X/25\). It checks (5) on the lower face \(t=0\) and on an upper face \(t=T_+\) with \(T_+\ge16X(p+d)/25\). The two proofs need not use the same tangent points or lower bounds for the charge.

1. **Prove one face at a time.** On a face choose a positive multiplier \(g\). Write \(K_*=500(Z(p,d)+H(p)-d\ln 2)\). Bound \(g\alpha+500(Y_-+Y_++0.036(s+t)+B_0-q)\) above by \(U\). The inequality checked for all \(z\ge0\) is
   \[
      zU\le z^2 A(p)+4g\theta^2(K_*-250q).
   \]
   At fixed relative left memory, the upper support and the chosen charge bound \(q\) are affine in the relevant coordinates. The right side is concave in \((p,d)\) and the left side is affine. The two endpoints for the left memory and the four corners in \((p,x)\) suffice by successive interpolation: first vary \(x\) at fixed \(p\), then vary \(p\) at fixed \(x\). In each step \((p,px)\) is affine in the variable being varied.
2. **Eliminate the multiplier.** Substitute \(z=g\alpha/A(p)\), valid in the interior. The terms quadratic in \(g\alpha\) cancel, giving (5) for the specific face. The resulting proposition `Paid` says that some \(q\le Q(p,d,s,t)\) satisfies (5). It no longer mentions \(g\). This elimination is performed separately for the two faces.
3. **Interpolate the scores, not the multipliers.** For fixed \(p,d,s\), both the difference between the two sides of (5) and the charge constraint are affine in \((t,q)\). If \(t=\lambda T_+\) with \(0\le\lambda\le1\), take \(q=(1-\lambda)q_0+\lambda q_1\) from the two proofs. This gives (5) at the actual memory. The degenerate case \(T_+=0\) is included. This step is `Paid.interpolate` in `FaceCover.lean`.

The integer cover in `FaceData.lean` has **3,293 closed boxes in 31 bands**. Of these, 2,047 use one witness on both faces and 1,246 use different witnesses. Lean checks the 31 band equalities with `decide +kernel`. The integer tests include sign checks before using a natural subtraction as a lower bound. The lemmas `rim_bound`, `side_bound`, `box_sound`, `cover_sound` and `compression_test` turn these finite equalities into (5) on the full real domain. The program that found the witnesses is not a trusted step.

There is a concrete reason not to demand a common multiplier. Fix \(p=230/4096,\ d=152/4096\), take the true left memory at its cap, and allow the proof to use any \(q\le Q\) separately at each memory. At any nonnegative factor at most \(0.9326945\), the lower face requires \(g>1128.015529\), while the upper face requires \(g<1128.011881\). The contradiction holds even for this one \((p,d)\), before any subdivision or rounding. In `review/Shared.lean` the inequalities follow by testing \(z=1.902006g\) and \(z=1.84956g\), respectively, and bounding the logarithms and powers by rationals.

The old certificate really does impose the common-multiplier condition here (`Shared.shared_before`). Its price with the same formula must exceed \(63.9068182\), whereas the separated test succeeds at \(\theta=0.932634208\). The statements `Diagnostic.separation` and `Diagnostic.common_gap` in `review/FaceTight.lean` prove that distinction, including a price difference greater than \(0.038746\). This is a limitation of the old proof, not of the potential or of sorting networks.

### Very small densities

For \(\rho(p)\ge2^{-720}\) the inequality \(W\le T\) holds for all nonnegative costs. It uses \(79/99-3/4=19/396<1/20\), \(H(p)\le721\rho(p)\) in that region, and \(2^{36}\cdot1024=2^{46}\). Thus, if the sparse term is strictly smaller at the parent, a complement if necessary puts the parent in \(p\le2^{-720}\).

Set \(x=\rho(p-d)+u\), \(y=\rho(p+d)+v\), \(z=\rho(p)+c+\eta\). The earlier one-child entropy estimate gives
\[
 0.975x+0.5y\le1.000008z.
\]
For \(\beta=89/99\), two exact supporting lines for \(t^\beta\) have slope/intercept pairs \((1.635075,0.000493)\) and \((0.8385,0.187762)\). The check for a pair \((a_0,b_0)\) is \(89^{89}10^{10}\le99^{99}a_0^{89}b_0^{10}\). Applying the lines at \(x/z,y/z\) when \(z>0\) gives \(x^\beta+y^\beta\le2\theta z^\beta\); the zero case is immediate. For \(\eta\le2^{-92}\), \(2^{23}\eta^\beta\le\sqrt\eta\). For larger noise the coarse square-root estimate on each child suffices. The proof uses the parent minimum to select the estimate, and upper-bounds each child minimum by that estimate's corresponding term.

The slopes are \(1.677\cdot0.975\) and \(1.677/2\). Thus the exact budget in the supporting-line calculation is
\[
 1.677\cdot1.000008+0.000493+0.187762
   =1.865268416=2\theta.
\]
This is why the interior proof was required to reach that particular factor. A better interior certificate on its own would not lower the factor used by this pair of sparse estimates.

### From one split to a finite compressor

For \(j\ge0\), \(w\ge1\), \(M=2^jw\le R\) and \(8\ln(R+1)\le w\eta\), `Law.Two.packed` produces a depth-\(j\) compressor and at most \(2^{2^j}\) reference words. Every output on a Boolean input of density \(p\), cost \(c\) and first spread \(d\) is within Hamming distance
\[
 M\Big(8\theta^j V(p,c,d)+128(1-\theta^j)\sqrt\eta\Big)
 \tag{6}
\]
of one reference word. Each symbol count in that reference is at most twice its count in the input. At a leaf the two references are the constant words, and \(\rho(p)\le8V(p,0,0)\). Distances add under parallel composition, family sizes multiply and \(128(1-\theta)\ge8\) absorbs the noise in (4). The additional cap \(c+0.036m(p,d)\le H(p)+\eta\) gives \(V(p,c,d)\le V(p,H(p),0)+\sqrt\eta\). Neither the reference word nor the potential is computed at runtime.

## From the compressor to a sorting network

### Choosing the packet depths

Let \(h\ge8\) be an integer scale, \(x_h=8h-4\) the radix exponent and \(\delta=2^{-8h}\). If a packet of length \(M\) and capacity \(P\) satisfies \(M\le2\delta P\) and \(M\rho(p)\le\delta^2P/16\), the desired main term in (6) is at most \(\delta^3P/4096\). Put
\[
\begin{aligned}
 k_h&=\lceil\log_2(8h+1)\rceil,\\
 m_h&=\min\!\left\{h,\ 23+\left\lceil\frac{160h+79k_h}{198}\right\rceil\right\},\\
 s_h&=8h+m_h+15 .
\end{aligned}
\]
The two options in \(m_h\) use different bounds on \(V(p,H(p),0)\). The first uses \(A\le X^{3/4}\). For the second write \(T(p,H(p))\) as the square root of \(2^{46}(\rho+H)^{79/99}(\rho+H)\). The entropy tangent \(H\le8h\rho+\delta\) gives \(\rho+H\le2^{k_h}(\rho+\delta)\). Taking the 99th power and using \((\rho+\delta)^{20}\ge2^{-160h}\) gives the second option. In each case
\[
 M V(p,H(p),0)\le2^{m_h}\sqrt{3(h+5)}\,\delta^2P.
\]
The short, full and ordering heights \(f,u,o\) are integers. From here on \(u\) denotes a height, not a child cost. The checked conditions include
\[
\begin{aligned}
 174h\le2f,\quad f\le93h+196,&\qquad \theta^f\sqrt{3(h+5)}\le2^{-s_h},\\
 159h\le u\le165h+207,&\qquad\theta^u\le2^{-(16h+20)},\\
 58h\le o\le59h+67,&\qquad\phi^o\le2^{-(16h+18)} .
\end{aligned}
\tag{7}
\]
The first line proves \(8M\theta^f V(p,H(p),0)\le\delta^3P/4096\). This is a bound on a part of the packet error, not a claim that the compressor by itself sorts.

### The physical construction

1. **Prepare arrivals.** A node receives data from its parent and from its children. The short and full preparations use disjoint wires and can start at their respective arrival times. For a segment whose length is not a multiple of \(2^j\), the unused part passes unchanged and all its Boolean patterns are allowed in the reference set. The size and leaf slack checks account for this part.
2. **Order jointly.** One fixed shuffle and ordered output arrangement work for the full product of the reference sets. Compare-exchanges do not increase Hamming distance, so the reference bounds transfer to the actual inputs. The tolerances distinguish rare and ordinary rank cuts. At intermediate sizes the receiver uses sorted columns for one arrival; at small sizes it sorts exactly. No comparison outcome chooses a schedule.
3. **Transport ranks and keep time.** A radix-\(2^{x_h}\) tree tracks the multiset of keys and availability of each packet. The two arrival deadlines each include their own preparation plus the shared ordering height, rather than the sum of both preparations. The proof controls errors on both sides of every sibling cut and charges the remaining errors at the next level. The root starts at twice the scale. At the last window all remaining packets get an exact sort. The rank tests and final cleanup remove all approximation.
4. **Realize ordinary comparators.** The symbolic construction is translated to physical wires with disjoint simultaneous comparisons. In `Shuttle.network_power`, the compression test and the unchanged ordering test are proved hypotheses, not assumptions left for the reader. For a schedule with per-level cost \(A_h\) and power intercept \(F_h\), this yields
   \[
       D((2^{x_h})^j)\le A_h j+F_h\qquad(j\in\mathbb N,\ j\ge64).
       \tag{8}
   \]
   For \(L>63x_h\), choose \(j=\lceil L/x_h\rceil\) and restrict to the first \(n\) wires. On Boolean inputs one can pad the discarded suffix with ones, so the smaller-index orientation makes restriction valid without extra layers. The zero-one principle then yields arbitrary ordered inputs. The result is
   \[
       D(n)\le (A_h/x_h)L+F_h+A_h .
       \tag{9}
   \]
   For smaller \(L\), an earlier proof gives \(D(n)\le(584/3)L\le196L\).

### Where the coefficient comes from

Put \(D_\downarrow=f+o\), \(D_\uparrow=u+o+((u-f)\bmod 2)\). The integer clock charges \(A_h=2D_\downarrow+D_\uparrow+\tau\), where \(\tau\le365\) covers transitions between receiver sizes. Thus \(A_h=2f+u+3o\) plus parity and a bounded surcharge. Since \(s_h=(1744/198)h+O(\log h)\), the price per binary logarithm tends to
\[
 \frac{(2\cdot1744/198+16)a+48b}{8}
 =\frac{416}{99}a+6b .
\]
At the old multiplier, changing the factor from \(0.9344\) to \(0.932634208\) saves about \(1.16266758\). Increasing the multiplier from \(449/107\) to \(416/99\) costs about \(0.05723222\) at the new rate. The net gain is about \(1.10543536\), or 1.70% of the old upper coefficient. The ordering term \(6b\) contributes about \(22.10544021\) in both analyses.

Lean proves more precisely that \(C<A_h/x_h\) for every allowed schedule. For \(h=t^2,\ t\ge64\), choosing the three heights by rounding the whole costs up once, with \(t\) extra short bits, gives \(A_h\le Cx_h+30t+1850\) and \(A_h/x_h\le C+8/t\). Hence \(C\) is exactly the infimum of the specified **schedule prices**. This does not show that \(C\) is an optimum for the networks themselves.

For \(\varepsilon>0\), set \(t=\lceil16/\varepsilon\rceil+64\) in that construction and let \(B_0'=F_h+A_h\). One may take
\[
 B_\varepsilon=\max\{B_0',196\cdot63x_h\},\qquad
 L_\varepsilon=\max\{63x_h+1,\,2B_0'/\varepsilon\}.
\]
The first number pays a fixed intercept at \(C+\varepsilon\) everywhere; the second gives zero intercept for \(L\ge L_\varepsilon\). For (1) instead use \(s=\sqrt{L(1+\log_2(1+L)/128)}\). The earlier \(66L+15500\sqrt L\) estimate handles \(s\le730\). Fourteen closed intervals, with both endpoints checked by integer arithmetic and the intervening points by convexity, cover \(730\le s\le210000\). Above that range take \(h=\lceil s/41+1/2\rceil\) and the extra short bits \(\lceil65\log_2(1+L)/256-7/4\rceil\). All choices depend only on \(n\).

## Checking the numbers and endpoints

### Reconstructing a schedule

The table uses rational upper bounds \(a\le9938703269509899/10^{15}\) and \(b\le3684240034975649/10^{15}\), written \(\bar a,\bar b\). Lean bounds the real logarithms by finite sums with a proved remainder. With \(v=128\) take the least \(k\) for which \((3(h+5))^v\le2^k\), and set
\[
 f=\left\lceil\bar a(s_h+k/(2v))\right\rceil,\qquad
 u=\left\lceil\bar a(16h+20)\right\rceil,\qquad
 o=\left\lceil\bar b(16h+18)\right\rceil .
\]
The first inequality in (7) is certified by raising the decay requirement to \(2v\). All 32 table choices are literal witnesses, checked independently of the search.

Here are the clock details for reproducing the intercept. Use \(x=x_h\), \(w=48h+60+\lfloor h/64\rfloor\), \(q=f+w-x-4\), and
\[
\begin{aligned}
 s_1&=\lceil(197(f+w)-D_\uparrow)/x\rceil,&
 s_2&=\lceil(196w+o-D_\uparrow)/x\rceil,\\
 g&=\lceil(s_1+14)/(x-1)\rceil,&
 \tau&=\lceil(s_1+g)/14\rceil,\\
 E&=(s_1-16\cdot197)q+197\sum_{i=1}^{16}\min(q,ix)+s_2(u-f).
\end{aligned}
\]
With \([z]_+=\max(0,z)\), the intercept of the power theorem is
\[
 F_h=\big[448h+275+E+g(q+u-f)+784(4h)+12\tau-6D_\downarrow-2D_\uparrow\big]_+ .
\]
The ramp has 16 terms. For every all-width schedule in the table, \(A_h\le cx\) and \(B=F_h+A_h\ge196\cdot63x\), so (9) and the earlier small-width estimate suffice.

### Why the tails include nonpowers

For a tail choice with \(A_h<cx\), define
\[
 j=\left\lceil\frac{F_h+A_h}{cx-A_h}\right\rceil,\qquad
 K=\left\lceil\frac{A_h j+F_h}{c}\right\rceil .
\]
The witnesses have \(j\ge64\) and \((j-1)x<K\le jx\). On \(K\le L\le jx\), use the network on \(2^{jx}\) wires and restrict it; the payment is \(A_hj+F_h\le cK\). At \(L=jx\), the stronger payment \(A_hj+F_h+A_h\le cjx\) begins. Equation (9) carries it to all larger real \(L\), since its slope is smaller than \(c\). This is the content of `Separated.last_cell`. The estimates are not restricted to integral logarithms.

### Worked check at 64

The all-width schedule has \(h=1791\), \(x=14324\), \((f,u,o)=(157282,285003,105642)\), \(A_h=916732\) and \(F_h=574528532\). Its slope margin is \(64x-A_h=4\) and \(F_h+A_h=575445264\).

The tail uses \(h=3689\), \(x=29508\), \((f,u,o)=(323443,586821,217525)\) and \(\tau=237\). The network theorem `Separated.power_64` says
\[
 D((2^{29508})^j)\le 1886519j+1181739657\quad\text{for every integer }j\ge64 .
\]
Here \(64x-A_h=1993\). The first partial interval uses \(j=593892\), \(K=17524535651\) and \(jx=17524565136\). The exact margins certified by `Separated.tail_price_64` are
\[
\begin{aligned}
 64K-(1886519j+1181739657)&=59,\\
 64jx-(1886519j+1181739657+1886519)&=580.
\end{aligned}
\]
The first pays for a single power; the second includes the additional level for rounding up all later widths. They explain why neither simply discarding the all-width intercept nor testing isolated powers would be valid.

### Worked check at 63.9

Here \(c=639/10\). The all-width scale \(7526\) has \(x=60204,\ A_h=3847031,\ F_h=2407719140\), giving the intercept \(2411566171\). The tail instead uses \(h=15172\) and \(x=121372\); `Separated.power_63_9` supplies
\[
 D((2^{121372})^j)\le 7753731j+4852142955\quad\text{for every integer }j\ge64 .
\]
At \(j=2505360\), \(K=304080432569\) and \(jx=304080553920\), `Separated.tail_price_63_9` verifies
\[
\begin{aligned}
 639K-10(7753731j+4852142955)&=441,\\
 639jx-10(7753731j+4852142955+7753731)&=6420.
\end{aligned}
\]
These are the two margins after multiplication by 10. No equality between \(K\) and \(jx\) has been assumed.

## How much can this argument still improve?

The following results are separate Lean proofs under `review/`. None is an assumption of the sorting theorem. They constrain different scalar inequalities; their numerical limits should not be combined into a general lower bound.

### Keeping the rates fixed, allowing arbitrary potentials

Fix \(\theta,\phi\), the radix and the short, full and ordering packet tests. Allow any \(V(p,c,d)\) with the seed bound \(\rho(p)\le8V(p,0,0)\), top domination \(V(p,c,d)\le V(p,H(p),0)\) for valid \(c\ge0,\ c+d\ln2\le H(p)\), and the noiseless split contraction for (2) with both child orientation costs enforced. The additional short-packet test requires \(8M\theta^fV(p,H(p),0)\le\delta^3P/4096\) under both short-packet size conditions for all real nonnegative \(M,P\). These are exactly the interfaces `Separated.Limit.Admissible` and `Separated.Limit.Short` in `review/FaceLimit.lean`. The actual potential and schedule are proved to satisfy them.

Put \(\gamma=4401/4895\), \(\xi=449/500\), \(\lambda=1/485\), \(\sigma=968/485\), and \(q_0=1999/2000\). Rational powers give
\[
 \lambda^\gamma+\sigma^\gamma\ge2\theta,\qquad
 \lambda^\xi+\sigma^\xi\le2\theta q_0.
\]
For \(0<m\le p\le1/16\) the truncated descent keeps costs below \(-m\ln p-m+p/4-4p^2\). At densities below \(1/32\) take \(d=p-\lambda m\) and pass resources \(\lambda m,\sigma m\) to the children. The subtraction of \(m\) in the cost cap leaves room for the two orientation costs and the joint charge. Induction to truncation \(j\) gives a value at least \((m^\gamma-q_0^jm^\xi)/256\) at some admissible cost and spread. Top domination at \(m=p\), followed by \(j\to\infty\), forces \(V(p,H(p),0)\ge p^\gamma/256\). No continuity of \(V\) is assumed.

Testing the short packet at \(p=\delta/32,\ M=2\delta,\ P=1\) and adding the other two requirements of (7) yields, for \(h\ge1\),
\[
 \frac{2f+u+3o}{8h-4}>(6-2\gamma)a+6b>63.8662673492368 .
\]
The difference between \(C\) and this price floor is strictly between \(0.0018047809818\) and \(0.0018047809819\). So varying the potential under these particular assumptions, without changing either rate, can save less than **0.001805** even before parity and the receiver surcharge.

### Keeping this potential fixed, allowing the rate to change

In `TwoTight.lean`, `Compatible q θ` requires (4) at zero noise for every valid scalar tuple with that joint fee, both child splits and both orientation payments \(u+\ell\ln2\le H(p-d)\), \(v+r\ln2\le H(p+d)\). It keeps the displayed \(V\) fixed. The next two explicit tuples have \(c=I+(u+v)/2\).

| Joint fee | \(p,d\) | \(\ell,r\) | \(u,v\) | Necessary factor |
|---|---|---|---|---|
| Exact \(Q\) in (2) | \(320/4096,203/4096\) | \(16X(p-d)/25,16X(p+d)/25\) | \(0.1066,0.3079748\) | \(\theta'>0.932627\) |
| Any fee with \(q(p,d,0,0)=0\) | \(128/4096,89/4096\) | \(0,0\) | \(0.05181,0.18033509\) | \(\theta'>0.9322569\) |

For the first row the two child values are at least \(0.09664900\) and \(0.26943754\), while the parent value is at most \(0.19626632\). Their ratio to twice the parent forces the stated strict inequality. For the second, the corresponding bounds are \(0.04464273,0.15387777,0.10647306\). Both examples use proved entropy enclosures and exact power inequalities.

With the price formula \((416/99)F(\theta')+6b\) unchanged and \(\theta'<1\), the first test gives a price above \(63.8634445\), hence a possible saving below **0.004628**. The second gives a price above \(63.6271635\), hence a possible saving below \(0.240909\). These are necessary conditions, not claims that better rates are achievable. In particular, for this exact potential and joint charge, only \(0.000007208\) separates the proved factor \(0.932634208\) from the excluded endpoint \(0.932627\).

### Why the extra fee is not cosmetic

For \(p=1/2,\ d=5/32,\ \ell=r=17/128,\ u=v=27/50\), the zero-noise uncharged parent cap and both child orientation caps hold. Yet the average of the child potentials exceeds \(0.9335\) times the parent potential. The joint charge in (2) excludes this tuple by a margin greater than \(0.027\). This is `Example.separation`.

These scalar examples need not arise from actual words in any chosen network. The exclusions are conditional on the stated potential, feasible states and packet tests. In particular, the second example has two zero child spreads, so it is unaffected by increasing charges on nonzero spreads.

## Fixed wiring and executable examples

The main proof uses averaging to prove existence of suitable fixed permutations. It does not implement a fast procedure for finding them. The statement `Separated.same_wiring` selects a minimum-depth sorting witness for the given \(n\), so the entire old and new table holds for the same list. It does not claim that all the separately constructed schedules give identical lists.

The supplement `review/TwoGenerate.lean` makes a different choice executable. It enumerates legal layers, then networks by depth, testing all Boolean inputs. Existence of a bitonic sorter proves termination independently of the new bound. The zero-one principle proves soundness; a parallel decomposition of any sorter proves completeness. Thus the length of its answer is exactly \(D(n)\) and `review/FaceGenerate.lean` transfers the new table to that answer. This is an exhaustive search, not efficient synthesis of the large packet networks.

The following are the actual printed examples. Indices start at zero; each bracketed sublist is one parallel layer.

```text
n = 1  []
n = 2  [[(0, 1)]]
n = 3  [[(0, 1)], [(0, 2)], [(1, 2)]]
n = 4  [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
```

The four-wire network has depth three. Its last \((0,3)\) is redundant; exhaustive search here minimizes depth, not comparator count. A separate script runs the printed lists on all Boolean inputs and all permutations at these four widths. None of those evaluations is used to prove the general theorem.

## Lean proof map and reproducibility

The package root imports `AKS701.FaceAudit`. All local module names below are relative to `AKS701/` unless marked as supplements. The machine-checkable proofs, rather than the prose and scripts, determine the precise scope.

| Question | Files and principal declarations |
|---|---|
| What object is sorted? | `AKS/Sort/Defs.lean`, `AKS/Sort/Depth.lean`, `AKS/Bounds/Minimum.lean` and `FaceAudit.lean`: `Separated.Table`, `all_rows`, `same_wiring` |
| Why does the extra charge hold? | `TwoSwaps`, `TwoOrbit`, `TwoShare`, `TwoCanonical`, `TwoMass`: `branch_swaps`, `Swaps.piece_bound`, `representative`, `multiplicity`, `choose` |
| What is the potential? | `TwoLaw`, `TwoCharge`, `TwoPotential`, `FaceLaw`: `base_sum`, `best_noise`, `Sharp.contract`, `Sharp.two_powers`, `Sharp.contract_two`, `Packed.next`, `packed` |
| How do different face witnesses combine? | `FaceDefs`, `FaceTools`, `FaceInterp`, `FaceCorner`, `FaceCover`: `Bound.box`, `finish`, `rim_bound`, `Paid.interpolate`, `box_sound` |
| Are all real splits covered? | `FaceData`, `FaceEdge` and `FaceCover`: `Law.Two.Sharp.Cert.checked`, `edge`, `cover_sound` and `compression_test` |
| Why do the packets become a sorter? | `FaceClock`, `FacePacket`, `FaceLayers`: `Shuttle.fast_cost`, `prepare`, `joint_order`, `staggered`, `Play.sharp`, `evolve`, `done_tree`, `tests_valid`, `network_power`, `arbitrary` |
| What does the coefficient mean? | `FacePrice`, `FaceRate`: `Separated.coefficient_interval`, `improvement`, `support_gain`, `price_infimum`, `affine_above`, `epsilon_bound`, `eventual_networks`, `eventual` |
| Are the ranges proved? | `FaceBounds`: `affine_…` and `depth_…` for all sixteen rows, `last_cell`. `FaceEnvelope`: `Envelope.bound`. `TwoAudit`: `prefix_126`. `FaceAudit`: `prefix_coefficient`, `power_64`, `power_63_9`, `verified_envelope`, `same_wiring` |
| Which limits are conditional? | Under `review/`: `Shared`, `FaceLimit`, `FaceTight`, `TwoTight`, `TwoExample`: `shared_rate`, `common_price`, `price_floor`, `remaining`, `charged_rate`, `zero_rate` and both `separation` theorems |
| What is executable? | `review/TwoGenerate.lean` and `review/FaceGenerate.lean`: `generate`, `optimal`, `wires`, `computed_table`, `computed_wiring` |

The project uses Lean 4.29.0-rc4 and the pinned [Mathlib](https://github.com/leanprover-community/mathlib4) revision in the archive. `AKS701.FaceAudit` imports all 238 local library modules, including the first two-step proof. The 36 guarded axiom reports in that file cover the handoffs from integer checks to fixed wiring. The full [Lean kernel replay](https://github.com/leanprover/lean4/blob/v4.29.0-rc4/src/LeanChecker.lean) command is `lake env leanchecker --verbose --fresh AKS701.FaceAudit`. This is a replay by Lean, not external peer review or verification by a second proof assistant.

The four inspection files ask for 763 distinct declarations. The expected axiom sets are `propext` alone for four certificate equalities and `propext, Classical.choice, Quot.sound` for the other 759. The separate analyses and the generator ask for 30 and 6 reports, respectively. The scripts reject unexpected dependencies, including `sorryAx`. The README identifies the saved logs and explains how to run each check again.

The local check against the [pinned pointwise and network specifications](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/contributions/UpperBoundContrib/Spec.lean) passed. Twenty foundational files, three upstream review files and the license matched the pinned Git blobs. A separate upstream fingerprint check failed on one file: the [trusted-file manifest](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/TRUSTED.sha256) and the [tickets script](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/scripts/tickets) disagree. That script is not imported or executed by the proofs. This is not an upstream CI pass or an acceptance claim.

For a consistency check run `bash review/check_saved.sh` and `bash review/check_numbers.sh` in the extracted directory. The latter regenerates the four certificate data files and compares the printed and formal tables. Its optional `--search` mode also reproduces the specified parameter searches. Those finite searches found witnesses, not a proof of optimality. Lean checks the chosen parameters independently of the search.

The common-image approach is related to [Anton Totomanov’s sorting-network size construction](https://hexagonmath.org/pdf/2612.03792v1) and [An improved upper bound on the size of sorting networks](https://hexagonmath.org/pdf/2612.05442v1). Size counts comparisons; here the theorem bounds the number of parallel layers. No claim of priority or optimality is made.
