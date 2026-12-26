# Sorting networks below 65: charging each child's entropy

Companion to `Sorting-networks-four-compression-bounds.md`. This guide records the three-term stage, including its 28 certified pairs. The four-term result retains these bounds and improves some of them. Here the notation \(C\) refers only to the three-term coefficient.

The new compression analysis gives an asymptotic depth coefficient of **64.97521239121585…**, down from 65.7980919745246… with grouped precision alone. The improvement comes from the way the proof counts binary inputs, not from changing the comparator model. In particular, the two children of a comparison layer have separate entropy bounds. Retaining both bounds lets us shorten the compression tree for a packet with very few occurrences of one symbol.

## The theorem

Let \(D(n)\) be the minimum depth of a network of disjoint parallel layers of binary min/max comparators that sorts \(n\) keys. Put \(L=\log_2 n\). All results are for positive integer \(n\), not just powers of two. Define
\[
 a=\frac{\ln 2}{-\ln(0.9344)},\qquad
 b=\frac{\ln 2}{-\ln(0.8285)},\qquad
 C=\frac{235}{56}a+6b.
\]
Lean proves the strict inequalities
\[
 64.9752123912158509<C<64.9752123912158511.
\]
The displayed decimal in the introduction is not a replacement for \(C\). In particular, truncating the digits and using the result as an upper bound could round in the wrong direction.

- **Asymptotic statement.** For every \(\varepsilon>0\), there is an explicit threshold beyond which \(D(n)\le(C+\varepsilon)L\). There is also a fixed \(B_\varepsilon\) for which \(D(n)\le(C+\varepsilon)L+B_\varepsilon\) for every positive width.
- **At the exact coefficient.** For all \(n\ge1\), the construction proves
\[
 \boxed{D(n)\le CL+16{,}000\sqrt{L\left(1+\frac{\log_2(1+L)}{128}\right)}.}
\]
The excess is \(o(L)\). The result does not assert a constant additive term or eventual zero additive term at \(C\) itself.
- **Below 65 with fixed overhead.** One concrete example is \(D(n)\le64.99L+4{,}792{,}436{,}904\) for every \(n\ge1\). Another schedule gives \(D(n)\le64.99L\) for every \(n\ge2^{1{,}308{,}607{,}285{,}569}\).
- **At 66.** The previous grouped-precision results had overhead \(281{,}640{,}184\) and cutoff exponent \(5{,}605{,}322{,}444\). They become \(66{,}436{,}501\) and \(258{,}653{,}853\). The reduction by a factor of about 21.67 concerns the exponent of the sufficient width, not the width itself.

The statements about depth have physical network witnesses. For example, `AKS701.Charged.verified_depth_65` produces a list of disjoint layers, chosen before the ordered type and the input. Its conclusion says that the result is sorted and is a permutation of the input. The proof is an existence construction using noncomputable choices, not a practical algorithm for printing the wire list at the large widths in the table.

### The complete range table

Read each line as **two separate guarantees**. The first is \(D(n)\le cL+B\) for every \(n\ge1\); the second is \(D(n)\le cL\) for every \(n\ge2^K\), including equality. The parameter \(h\) controls the radix and three depths. At 66, the first guarantee chooses between two schedules using only the width. The table lists sufficient thresholds, not the first width at which the inequality is true. Every decimal in the first column is an exact rational number.

| \(c\) | All-width \(h\) | All-width \(B\) | Tail \(h\) | Tail exponent \(K\) |
|---:|---:|---:|---:|---:|
| 70 | 36 | 13,245,941 | 72 | 10,175,887 |
| 68 | 61 | 21,575,596 | 125 | 29,100,153 |
| 67 | 94 | 32,529,519 | 198 | 66,375,803 |
| 66 | 184, 198 | 66,436,501 | 396 | 258,653,853 |
| 65.79809197 | 246 | 82,790,716 | 494 | 400,733,866 |
| 65.75 | 265 | 89,099,301 | 508 | 452,694,076 |
| 65.5 | 392 | 131,064,142 | 776 | 990,251,470 |
| 65.3 | 636 | 211,534,403 | 1,291 | 2,601,214,413 |
| 65.25 | 748 | 248,469,927 | 1,543 | 3,634,672,967 |
| 65.24 | 776 | 257,778,868 | 1,543 | 3,912,976,992 |
| 65.238714537011 | 781 | 259,439,597 | 1,543 | 3,951,872,675 |
| 65.2 | 916 | 304,080,090 | 1,809 | 5,437,566,335 |
| 65.15 | 1,189 | 394,207,507 | 2,441 | 9,051,580,217 |
| 65.12 | 1,436 | 475,767,534 | 2,903 | 13,206,514,322 |
| 65.114 | 1,501 | 497,117,757 | 3,001 | 14,371,218,827 |
| 65.113855058696 | 1,501 | 497,117,757 | 3,001 | 14,401,463,851 |
| 65.1 | 1,669 | 552,780,648 | 3,365 | 17,799,631,567 |
| 65.05 | 2,805 | 927,863,327 | 5,686 | 49,998,969,278 |
| 65 | 8,628 | 2,851,120,188 | 16,272 | 463,068,405,597 |
| 64.99 | 14,508 | 4,792,436,904 | 29,322 | 1,308,607,285,569 |
| 64.98 | 45,657 | 15,079,037,717 | 93,399 | 12,720,239,843,023 |
| 64.976 | 285,632 | 94,299,300,729 | 579,480 | 483,598,089,467,930 |
| 64.9753 | 2,674,846 | 883,082,996,728 | 5,358,423 | 40,322,178,824,323,913 |
| 64.97522 | 31,746,266 | 10,480,826,410,176 | 63,856,654 | 5,520,083,576,581,697,009 |
| 64.975213 | 408,491,967 | 134,861,010,771,125 | 823,619,502 | 893,429,212,834,656,346,417 |
| 64.9752124 | 30,100,234,758 | 9,937,400,053,726,329 | 59,863,443,550 | 4,532,177,251,803,278,562,375,158 |
| 64.975212391216 | 2,109,612,846,554,634 | 696,475,193,104,909,374,900 | 4,242,130,318,246,698 | 19,676,245,860,985,680,198,489,226,519,550,817 |
| 64.97521239121586 | 134,921,287,513,249,320 | 44,543,400,429,240,706,352,900 | 271,762,753,383,629,338 | 76,183,843,079,229,808,833,522,758,324,232,593,021 |

Three rows are deliberately chosen just below earlier analytic prices. The new result therefore gives a fixed overhead and a zero-intercept tail at each of those exact earlier prices as well. See `Charged.at_previous` for the direction 1 coefficient, `Charged.at_grouped` for the seven-ninths coefficient and `Charged.at_fused` for the two-potential coefficient.

### Small widths are a separate construction

Column sorting, with a sharper check of the last two dyadic blocks, gives
\[
\begin{aligned}
 1\le n\le2^{128}&\ \Longrightarrow\ D(n)\le(8224/127)L\le CL,\\
 1\le n\le2^{130}&\ \Longrightarrow\ D(n)\le(8483/129)L\le66L .
\end{aligned}
\]
For instance, \(\lceil L\rceil=128\) gives a column budget of \(128\cdot129/2-32=8224\) and \(L>127\). The proof treats \(n=1\) separately through the smaller-width result. These prefixes do not connect to the large-width tails. In particular, **the uniform zero-intercept claim at 65 does not cover the gap** \(2^{128}<n<2^{463{,}068{,}405{,}597}\).

The earlier estimates \(194.45L\) and \(66L+15{,}500\sqrt L\) still hold at every positive width. One can take the minimum of all applicable upper bounds. No lower bound on sorting depth is inferred from the gaps.

## Where the improvement comes from

A node processes two arrivals. It prepares the smaller one by a short compression tree and can use a longer tree for the other. The two preparations can overlap in time, and a common ordering tree finishes the step. Thus reducing the required precision of the short tree saves layers even if the contraction per layer does not change.

Let \(F(q)=\ln2/(-\ln q)\). The table separates the savings from a better contraction and from handling increasingly sparse packets more accurately. The price is the limiting charge per bit of width in each clock calculation.

| Analysis | Compression factor | Limiting price | Approximate value |
|---|---:|---|---:|
| Direction 1, grouped precision | 0.9348 | \((17/4)F(0.9348)+6b\) | 65.798091974525 |
| New interior estimate \(W\) | 0.9344 | \((38/9)a+6b\) | 65.238714537011 |
| Minimum of \(W,S\) | 0.9344 | \((421/100)a+6b\) | 65.113855058696 |
| Minimum of \(W,S,T\), individual caps | 0.9344 | \((235/56)a+6b\) | 64.975212391216 |

The ordering potential \(X^{11/16}(1-X/8)\) and its factor \(\phi=0.8285\) do not change. The exact gain in the last step is \(19a/1400\), about 0.13864. From the first to the last row the saving is strictly between 0.822879583308 and 0.822879583309. In particular, changing the contraction number alone does not explain the improvement.

### The compression invariant

Use natural logarithms for entropy. For \(0\le p\le1\) write
\[
 h_0(t)=-t\ln t,\quad h_0(0)=0,\quad H(p)=h_0(p)+h_0(1-p),\quad
 X=p(1-p),\quad r(p)=\min(p,1-p).
\]
A binary input with fraction \(p\) of ones is compared in pairs. If \(d\) is the number of mixed pairs divided by the number of wires, the low and high children have densities \(p_-=p-d\) and \(p_+=p+d\), where \(0\le d\le r(p)\). Define
\[
 J=h_0(p-d)+2h_0(d)+h_0(1-p-d),\qquad
 I=H(p)-J/2,\qquad B_0=J-2d\ln 2 .
\]
The mutual information term \(I\) is nonnegative. Let \(u,v\) denote the auxiliary costs at the two children, \(c\) the cost at the parent and \(\eta\) the nonnegative error allowance. The packet construction supplies
\[
 \begin{gathered}
 u,v\ge0,\quad c=I+(u+v)/2,\quad c+d\ln2\le H(p)+\eta,\\
 \boxed{u\le H(p_-)+\eta,\qquad v\le H(p_+)+\eta.}
 \end{gathered} \tag{1}
\]
Using only the parent budget gives \(u+v\le B_0+2\eta\). It discards the information that a nearly empty child cannot consume most of this allowance. Retaining the boxed bounds is the decisive change.

Set \(\theta=0.9344\), abbreviate \(r=r(p)\), and define
\[
\begin{aligned}
 A_0(p)&=X^{7/9}-3X/8,&Y(p)&=(15H(p)-11X+4X^2)/50,\\
 W(p,c)&=\sqrt{A_0(p)(Y(p)+c)},\\
 S(p,c)&=32\sqrt{r^{79/100}(r+c)},\\
 T(p,c)&=1024(r+c)^{101/112},\\
 V(p,c)&=\min\{W(p,c),S(p,c),T(p,c)\}.
\end{aligned} \tag{2}
\]
The induction needs a seed, a noise estimate and a split estimate. The new lemmas prove
\[
\begin{aligned}
 r&\le8V(p,0),\\
 V(p,c)&\le V(p,H(p))+\sqrt\eta &&(0\le c\le H(p)+\eta),\\
 V(p_-,u)+V(p_+,v)&\le2\big(\theta V(p,c)+\sqrt\eta\big) &&\text{under (1)} .
\end{aligned} \tag{3}
\]
We also retain \(V(p,H(p))\le2\sqrt r\) for the full-height calculation. These are bounds on one fixed comparison tree. Neither the minimum nor any of the tests on densities is an instruction to the network.

### Why the first two estimates work

For \(W\), the central inequality on the entire closed split domain is
\[
 (A_{0,-}+A_{0,+})(Y_-+Y_++B_0)
 \le4\theta^2 A_0(p)(Y(p)+H(p)-d\ln2). \tag{4}
\]
Cauchy–Schwarz bounds the squared sum of the two child potentials by a product with \(u+v\) in place of \(B_0\). The difference from the desired bound is affine in that sum. One sign of its slope uses (4); the other uses \(Y_-+Y_+\le2Y(p)\) and \(I\ge0\) at zero. The excess \(2\eta\) in the sum costs at most \(4\eta\) after multiplication. Taking square roots gives the needed noise term.

The certificate is not a test on sampled densities. Reflection reduces the interior to \(2^{-44}\le p\le1/2\) and \(0\le d/p\le1\). On 3,209 closed cells in 43 bands, rational affine upper supports and concave lower bounds reduce the proof to 12,836 corner tests with multiplicity. The interpolation and the remaining sparse edge, including zero, are proved in Lean. The separate ordering estimate uses 338 closed intervals. The companion `Seven-ninths-compression-proof-guide.md` gives the support and interpolation details.

For \(S\), first show \(W(p,c)\le S(p,c)\) when \(r\ge2^{-256}\) and \(c\ge0\). Indeed \(A_0(p)\le16r^{79/100}\) and \(Y(p)+c\le64(r+c)\) there. Thus a new split estimate is needed only on the smaller side of this boundary. After reflection put \(t=d/p\), \(w=-\ln p\ge176\) for \(p>0\) and
\[
 E(t)=(1-t)^{79/100}+(1+t)^{79/100},\qquad
 U(t,w)=(1+t)w+3+t+h_0(1-t)+h_0(2t).
\]
The sparse analogue of (4) follows from
\[
 E(t)(1+t)\le4\theta^2,\qquad
 E(t)U(t,176)\le4\theta^2\cdot177.30684.
\]
These are rational Young and entropy-tangent estimates in `FusionEdge.lean`. Linearity in \(w\) gives \(E(t)U(t,w)\le4\theta^2(w+1.30684)\). The estimates \(2p+B_0\le pU(t,w)\) and \(p+H(p)-d\ln2\ge p(w+1.30684)\) finish the comparison. The zero endpoint is exact.

To prove a bound for a minimum, select a minimizing expression at the parent. Each child minimum is at most that same expression at the child. The child does not need to stay on the same side of the parent's boundary. This observation explains why a local sparse estimate suffices and why no input-dependent wiring is introduced.

## The improvement that crosses 65

### Recovering information lost by averaging

Suppose first that \(p\le2^{-720}\) and set \(q=p-d\). The key estimate is
\[
 \boxed{0.95\big(H(q)+q\big)\le2I+0.000016p.} \tag{5}
\]
Here is the algebra behind `Law.Child.information`. The case \(p=0\) is immediate. Otherwise \(w=-\ln p\ge490\). The tangents to \(h_0\) at \(p\) and 1 and the lower bound \(h_0(1-p)\ge p(1-p)\) give
\[
 2I\ge(2w-1)q-h_0(q)-2p^2.
\]
Use \(H(q)+q\le h_0(q)+2q\) and the tangent at \(p/2^{17}\):
\[
 h_0(q)\le q(w+17\ln2-1)+p/2^{17}.
\]
Writing \(\kappa=0.95\), the resulting lower bound for \(2I-\kappa(H(q)+q)\) is
\[
 \big[(1-\kappa)w-(1+\kappa)17\ln2-\kappa\big]q
 -(1+\kappa)p/2^{17}-2p^2 .
\]
The bracket is nonnegative. The last two terms cost less than \(0.000016p\) in magnitude because \(p\le10^{-7}\). This proof works even when \(q=0\); it never divides by \(q\).

Now put \(x=r(p_-)+u\), \(y=r(p_+)+v\) and \(z=r(p)+c+\eta\). The average satisfies \((x+y)/2\le p+c-I\). The low child's cap in (1) and (5) give \(0.475x\le I+0.000008p+0.475\eta\). Adding cancels \(I\) and gives
\[
 \boxed{0.975x+0.5y\le1.000008z.} \tag{6}
\]
The low child now costs nearly twice as much per unit of its own budget as the high child. If zeros are rare rather than ones, reflection exchanges the children and uses the other cap in (1).

### Turning (6) into a power contraction

Take \(\beta=101/112\). For any \(t\ge0\), the inequality \(t^\beta\le mt+e\) follows from weighted AM-GM if \(m,e\ge0\) and \(101^{101}11^{11}\le112^{112}m^{101}e^{11}\). Both of the following pairs pass that integer test after clearing denominators:
\[
 (m_1,e_1)=(1.64307,0.000398),\qquad
 (m_2,e_2)=(0.8426,0.183178).
\]
For \(z>0\), apply them at \(x/z\) and \(y/z\). Since \((m_1,m_2)=1.6852(0.975,0.5)\),
\[
 \frac{x^\beta+y^\beta}{z^\beta}
 \le 1.6852(1.000008)+0.000398+0.183178
 =1.8687894816<1.8688=2\theta .
\]
For \(z=0\), (6) forces \(x=y=0\). Thus the third potential contracts with the same \(\theta\), using both the parent relation and the individual caps.

### What happens at the boundary and under noise

For \(r\ge2^{-720}\), \(S(p,c)\le T(p,c)\) for every \(c\ge0\). Squaring reduces this to \(r^{79/100}\le1024(r+c)^{45/56}\). The exponent difference is \(45/56-79/100=19/1400\), and \(720(19/1400)<10\). So when \(T\) strictly improves the old minimum, (5) is available on the appropriate side after reflection.

The factor 1024 must not multiply the noise at every step. For \(0\le\eta\le2^{-40}\), subadditivity of the power and \(\beta\ge3/4\) give
\[
 1024(v+\eta)^\beta\le1024v^\beta+\sqrt\eta\qquad(v\ge0).
\]
For larger noise the children of a sparse parent have minority densities at most \(2\cdot2^{-720}\). Using the interior expression \(W\), each child minimum is then at most \(\sqrt\eta\) under its entropy cap. This proves the last case of (3). The third estimate pays its scale factor once in the height calculation, not once per level of the induction.

## From entropy to disjoint comparator layers

### The fixed wiring and the error radius

For a binary word \(z\) on \(N\) wires let \(p_z\) be its density. The attached cost \(c(z)\) is a proof device. With \(R\) a size bound, the induction keeps
\[
 \sum_{z\in\{0,1\}^{N}}\exp\big(N(c(z)-H(p_z))\big)
 \le\exp\big(N\eta-4\ln(R+1)\big).
\]
At a leaf of width \(w\), take cost zero, the identity network and the two constant reference words. The sufficient size condition is \(5\ln(R+1)\le w\eta\). At a branch, compare corresponding wires of the two halves, apply a fixed permutation to each half and run two child networks in parallel. Averaging the parent mass over independent permutations bounds its expectation by \((N+1)^4\) times the square of the child mass. The sum over inputs occurs **before** the permutations are chosen. One pair of permutations therefore works for all inputs.

The orientations of the mixed pairs give \(2^{2Nd}\) inputs with the same compared halves on \(2N\) wires. Their contributions imply the parent inequality in (1). The two inductive upper bounds on child costs give the remaining caps. The strengthening in `Law.Child.Packed.next` is to pass both caps to the contraction lemma instead of throwing them away.

After \(j\) layers on \(M=2^j w\) wires, at most \(2^{2^j}\) reference words suffice. For each input there is a reference word at Hamming distance at most
\[
 M\left(8\theta^j V(p,c)+128(1-\theta^j)\sqrt\eta\right)
\]
from the output, with at most twice the input count of either symbol. At a branch the sizes of the reference families multiply, the distances add, and (3) absorbs the extra noise because \(128(1-\theta)\ge8\). The circuit never computes the reference word or the cost.

### Why the third power buys a shorter tree

Let \(h\ge8\) be the integer scale, \(\delta=2^{-8h}\), and \(J_h=\lceil\log_2(8h+1)\rceil\). At a short arrival with capacity \(P\), the sparse packet test is
\[
 M\le2\delta P,\qquad Mr\le\delta^2P/16.
\]
The entropy tangents give \(H(p)\le8hr+\delta\). At full cost \(H(p)\), write each branch in the form \(\sqrt{A(Y'+H(p))}\), where \(0\le Y'\le H(p)\). For the third branch,
\[
 A=1024^2(r+H(p))^{45/56},\qquad Y'=r,
\]
because \(2\beta=1+45/56\). In particular \(r+H(p)\le 2^{J_h}(r+\delta)\). To get \(A\le 2^{2m}(r+\delta)\), it suffices that
\[
 112m\ge1120+88h+45J_h.
\]
Indeed, after raising to the 56th power, the remaining factor \((r+\delta)^{11}\) is at least \(2^{-88h}\). The first two branches give analogous estimates with different exponents. We may use the least of the three sufficient integers:
\[
 \boxed{m=\min\left\{
 \left\lceil\frac{8h}{9}\right\rceil,\
 5+\left\lceil\frac{21h}{25}\right\rceil,\
 10+\left\lceil\frac{88h+45J_h}{112}\right\rceil
 \right\},\qquad s_h=8h+15+m.} \tag{7}
\]
Unlike the choice of a minimizing potential in (2), the number in (7) is used to select an actual height in advance. It depends only on \(h\).

Multiplying the two factors by \(M\) gives \(MA\le3\cdot2^{2m}\delta^2P\) and \(M(Y'+H(p))\le(h+5)\delta^2P\). Thus
\[
 M V(p,H(p))\le2^m\sqrt{3(h+5)}\,\delta^2P .
\]
If \(\theta^f\sqrt{3(h+5)}\le2^{-s_h}\), the contribution \(8M\theta^fV(p,H(p))\) is at most \(\delta^3P/4096\), exactly the short-packet allowance. For example, at \(h=396\) the three values of \(m\) are 352, 338 and 326. With the same rational rounding rule these correspond to short heights 36,166, 36,023 and 35,900. The final choice saves 266 layers per short preparation relative to \(W\) at this scale.

### Why the network sorts exactly

A node of the rank tree receives a packet from above and a collection from below. The preparations need not be run in series. If they arrive at times \(t_1,t_2\), their preparation heights are \(j_1,j_2\), and the common ordering tree has height \(w_o\), the deadline condition is \(t_i+j_i+w_o\le t_{\rm end}\) for each \(i\). Clock spacing, including the first and last steps, is proved in `ChildClock.lean`.

For a large arrival the Hamming error is charged against a tolerance of \(\delta^3P/4096\) in the rare case or \(\delta^2P/32768\) otherwise. The remaining noise fits into the smaller allowance. The proof includes nondivisible lengths by allowing every pattern on the leftover wires. At intermediate sizes one arrival uses sorted columns, and at small sizes the receiver sorts exactly.

The ordering argument selects one shuffle and output order for the whole product of reference families. Nonexpansion of Hamming distance through comparators transfers the estimate to the actual input. Reserve comparisons give both a uniform error bound and a relative bound when one side of a rank cut is rare. The induction in `ChildLayers.lean` tracks the outstanding errors for all cuts, the multiset of keys and the availability time of every part. The final packets use the exact receiver; no approximation remains. The compiler realizes these operations by disjoint physical comparisons.

## The schedule and the coefficient

For \(x=8h-4\) use radix \(2^x\). Write \(f,u,w_o\) for the short, full and ordering heights; \(u\) here is a height, not a child cost. The widened range of short heights and the other two requirements are
\[
\begin{aligned}
 179h\le2f,\quad f\le93h+196,&\qquad\theta^f\sqrt{3(h+5)}\le2^{-s_h},\\
 163h\le u\le165h+207,&\qquad\theta^u\le2^{-(16h+20)},\\
 58h\le w_o\le59h+67,&\qquad\phi^{w_o}\le2^{-(16h+18)}.
\end{aligned} \tag{8}
\]
Define \(D_\downarrow=f+w_o\) and \(D_\uparrow=u+w_o+((u-f)\bmod 2)\). The small and intermediate receivers require a surcharge \(\tau\) per radix level. The clock proves \(\tau\le365\) generally and \(\tau\le252\) for \(h\ge128\). The level cost \(A\) and power intercept \(F_{\rm pow}\) satisfy
\[
 \begin{aligned}
 A&=2D_\downarrow+D_\uparrow+\tau
   =2f+u+3w_o+((u-f)\bmod2)+\tau,\\
 D((2^x)^d)&\le Ad+F_{\rm pow}\qquad(d\ge64).
 \end{aligned} \tag{9}
\]
The second line is a network theorem, `Weave.network_power`. For the exact intercept see `Weave.Param.fixed` and `research/check_grouped.py`, function `price`, which is called with the new \(m\). It adds initialization, the two receiver transition charges, the final exact work and the clock allowances, then subtracts the overlap already included in the level count.

The leading term in (7) is \(s_h=(123/14)h+O(\log h)\). Consequently the limiting price in (9) is
\[
 \frac{2(123/14)a+16a+3\cdot16b}{8}
 =\frac{235}{56}a+6b.
\]
For a proof without relying on the informal limit calculation, `Charged.strict_price` gives \(A/x>C\) for every admissible schedule. For any integer \(t\ge64\), take \(h=t^2\), round each entire height up once and allow \(t\) extra short bits. Then \(A\le Cx+30t+1567\) and \(A/x\le C+7/t\). Hence \(C\) is exactly the infimum of these **schedule prices**, not necessarily the optimal sorting-network coefficient.

### Explicit thresholds for arbitrary slack

The arbitrary-width estimate from (9) uses the next power and restricts the network to the required wires. For \(L>63x\) this gives \(D(n)\le (A/x)L+F_{\rm pow}+A\). For smaller \(L\) the earlier all-width \(196L\) bound suffices. Put \(B_0'=F_{\rm pow}+A\) for the chosen schedule. For each \(\varepsilon>0\) the previous paragraph with \(t=\lceil14/\varepsilon\rceil+64\) gives valid choices
\[
 B_\varepsilon=\max\{B_0',196\cdot63x\},\qquad
 L_\varepsilon=\max\{63x+1,\,2B_0'/\varepsilon\}.
\]
Then \(D(n)\le(C+\varepsilon)L+B_\varepsilon\) for every positive width and \(D(n)\le(C+\varepsilon)L\) if \(L\ge L_\varepsilon\). The table uses more efficient integer witnesses.

### Reproducing the finite schedules

Set \(P_0=10^{15}\), \(U=10215775498537319\), \(V_0=3684240034975649\). Proved rational logarithm enclosures give \(a\le U/P_0\) and \(b\le V_0/P_0\). Take \(v=128\), and choose the least \(j\) with \((3(h+5))^v\le2^j\). The heights used in the table are
\[
 f=\left\lceil\frac{U(2v\,s_h+j)}{2vP_0}\right\rceil,\quad
 u=\left\lceil\frac{U(16h+20)}{P_0}\right\rceil,\quad
 w_o=\left\lceil\frac{V_0(16h+18)}{P_0}\right\rceil.
\]
Raising the first test of (8) to \(2v\) pays for the square root. Lean checks the integer inequalities for each tuple, not how the tuple was found. The exact \(C\) uses real logarithms, not these slightly larger rational prices.

For a target \(c\) and a tail schedule with \(A<cx\), the table uses
\[
 d=\left\lceil\frac{F_{\rm pow}+A}{cx-A}\right\rceil,\qquad
 K=\left\lceil\frac{Ad+F_{\rm pow}}{c}\right\rceil .
\]
In each row \(d\ge64\), \((d-1)x<K\le dx\), \(Ad+F_{\rm pow}\le cK\), and \(Ad+F_{\rm pow}+A\le cxd\). On \(K\le L\le xd\) restrict the one network at \(2^{xd}\). For \(L\ge xd\) use the padded affine bound, whose slope is now below the target. Both ends are included. This proves the entire tail, not just the chosen powers.

## Worked checks at 66 and 65

For the fixed overhead at 66, \(h=184\) gives the line \((96989/1468)L+62{,}339{,}872\), and \(h=198\) gives \((104266/1580)L+66{,}964{,}097\). The first has slope above 66; the second has slope below 66. Their lower envelope has its maximum excess over \(66L\) at the intersection:
\[
 L=\frac{2681403108500}{45033},\qquad
 B=\frac{2991834912151}{45033}=66{,}436{,}500.1698\ldots .
\]
Thus \(66{,}436{,}501\) is sufficient. The width selects the schedule, not the key values. The single schedule \(h=198\) already gives a fixed intercept if switching is undesirable.

For the zero-overhead claims, the two power theorems in `ChildBounds.lean` give the following network families, for every integer \(d\ge64\):
\[
 \begin{aligned}
 D(2^{3164d})&\le207{,}205d+132{,}145{,}517,\\
 D(2^{130172d})&\le8{,}459{,}669d+5{,}366{,}709{,}597.
 \end{aligned}
\]
Here is the first partial cell in each case. The last two columns are the integer margins \(cK-(Ad+F_{\rm pow})\) and \(cxd-(Ad+F_{\rm pow}+A)\).

| \(c\) | \(h\) | \(d\) | \(K\) | \(xd\) | First margin | Continuation margin |
|---:|---:|---:|---:|---:|---:|---:|
| 66 | 396 | 81,750 | 258,653,853 | 258,657,000 | 31 | 528 |
| 65 | 16,272 | 3,557,359 | 463,068,405,597 | 463,068,535,748 | 37 | 183 |

At 65 the affine schedule instead uses \(h=8{,}628\), \(x=69{,}020\), \(A=4{,}486{,}299\), \(F_{\rm pow}=2{,}846{,}633{,}889\). Its intercept is \(A+F_{\rm pow}=2{,}851{,}120{,}188\), and \(A\le65x\) with one unit to spare.

## What further tuning can and cannot do

### The remainder at the exact price

Write \(k=\log_2(1+L)\) and \(s=\sqrt{L(1+k/128)}\). For \(s\ge5740\), choose
\[
 h=\lceil s/45+1/2\rceil,\qquad j=\lceil65k/256-7/4\rceil.
\]
The inequality \(3(h+5)\le2^{2j}\) covers the square-root loss, and \(J_h\le2j+2\). The schedule in `ChildEnvelope.lean` clips the rounded short height to the already valid upper endpoint if needed. It proves
\[
 8s/45\le x\le8s/45+8,\qquad
 A\le Cx+1409(1+k/128),\qquad
 F_{\rm pow}+A\le45000x.
\]
The excess of \((A/x)L\) is at most \(7926s\); the intercept fits the rest of \(16000s\). For \(s\le3020\) use the seven-ninths envelope. For \(3020\le s\le5740\) use the affine schedule at 67 and check a convex quadratic at both endpoints.

The same accounting has an intrinsic cost. For every schedule in `Weave.Param` the proof gives \(F_{\rm pow}\ge41000x\) and \(A\ge Cx+1156+(459/25)\log_2 x\). Combining them gives
\[
 CL+13390s\ \le\ (A/x)L+F_{\rm pow}\ \le\ Ad+F_{\rm pow}\qquad(L\le xd).
\]
Thus simply optimizing the scale in this formula cannot give \(CL+O(1)\), even if the extra \(A\) for padding is removed. This is a lower bound on the **expression charged by the proof**, not on the actual depth of any network. In particular, to pay at most \(66L\) from \(Ad+F_{\rm pow}\) at positive \(L\) requires \(L>206{,}735{,}544\); to pay \(65L\) requires \(L>378{,}433{,}876{,}124\). These conditional statements do not apply to column sorting or different accounting.

### Why a single product is restrictive

Replace \(A_0,Y\) in (4) by \(U,Z\) with \(0\le Z\le H\), and suppose \(U(p)>0\) for small positive \(p\) and \(U(tp)/U(p)\to t^\alpha\) as \(p\downarrow0\) for \(0\le t\le2\). No limit for \(Z/H\) is assumed. `Law.SparseBarrier.necessary` proves
\[
 \big((1-t)^\alpha+(1+t)^\alpha\big)(1+t)\le4\theta^2
 \qquad(0\le t\le1).
\]
A violation would repeatedly increase a lower bound for \(Z(p)/h_0(p)\) near zero until it exceeded what \(Z\le H\) permits. At \(t=31/32\) the inequality gives an obstruction for high exponents. For \(\alpha\ge0.793\) and any admissible \(0\le\theta<1\), the price \((5-\alpha)F(\theta)+6b\) must exceed 65.31; for \(\alpha\ge0.8\) it must exceed 66.45. At **fixed** \(\theta=0.9344\), `Charged.product_separation` handles all exponents under these assumptions and places the one-product price more than 0.10799 above \(C\). The new proof uses information that (4) alone omits.

### A restriction on arbitrary potentials at fixed rates

The following second obstruction does not assume a product formula, an exponent or differentiability. Keep the seed \(r(p)\le8V(p,0)\), the noiseless version of (3), the upper comparison \(V(p,c)\le V(p,H(p))\) for \(0\le c\le H(p)\), and the same short-packet test for every real density and allowed volume. Keep the full and ordering targets in (8), the radix and the \(2,1,3\) multiplicities in (9).

Set \(d=p\) for \(0<p\le1/2\). All ones go to the high child. The costs \(u=0,v=H(2p)\) exactly saturate the parent budget because \(I(p,p)+H(2p)/2+p\ln2=H(p)\). The other child has nonnegative potential, so
\[
 V(2p,H(2p))\le2\theta V(p,H(p)).
\]
Starting at \(p=\delta/32\), it takes \(8h+4\) such steps to reach \(1/2\), where the seed gives a lower bound of \(1/16\) at full entropy. Now apply the short-packet test at capacity one, \(M=2\delta\), \(p=\delta/32\). Both volume inequalities are equalities. The path and the height requirement force
\[
 \theta^f\le\theta^{8h+4}2^{-(8h+8)},\qquad
 f\ge8h+4+a(8h+8).
\]
Consequently, even before the surcharge,
\[
 \frac{2f+u+3w_o}{8h-4}>4a+2+6b,\qquad
 64.9685422040031<4a+2+6b<64.9685422040032.
\]
The distance from \(C\) to this conditional floor lies strictly between 0.0066701872126 and 0.0066701872128. The floor need not be attainable. It does not rule out lowering the contraction factor, changing the packet targets, changing the number of arrivals charged, or using an entirely different construction. It is **not** a lower bound on sorting depth.

## Lean proof map

The root module is `AKS701.ChildAudit`. The namespace `AKS701` is retained for compatibility with earlier versions. Start with `Charged.Table`, `Charged.all_rows` and `Charged.same_wiring`. The last theorem chooses a minimum-depth witness after the separate constructions have established the bounds; this gives one list of disjoint layers satisfying every applicable clause at a given width. It does not claim that all the schedules have the same wiring.

| Question | Files and entry points under `AKS701` |
|---|---|
| What certifies the first compression and ordering factors? | `LawPotential`, `LawRates`, `CertCover`, `PolarData`: `Law.Cert.compression_test` and `Law.PolarCheck.ordering_test` |
| How is the first sparse branch added? | `FusionEdge`, `FusionPotential`: `Law.Fusion.edge`, `dominates`, `contract_both`; `FusionClock`, `FusionPacket`, `FusionLayers`, `FusionRate` for its own schedule |
| Where is the new inequality? | `ChildCharge`: `Law.Child.information`, `asymmetric`, `two_powers`, `dominates`, `add_noise` and `coarse` |
| Do the caps hold on both children? | `ChildPotential`: `Law.Child.Closure`, `contract_three`, `Packed.next` and `packed` |
| How do the estimates change the heights? | `ChildClock`: `Weave.liftBits`, `shortBits`, `Heights` and `Weave.Grouped.Checks`; `ChildPacket`: `child_eq`, `child_line`, `fast_cost` and `prep_cost` |
| How are the actual layers built? | `ChildLayers`: `Weave.prepare`, `joint_order`, `splitter`, `evolve`, `start`, `power`, `network_power`, `arbitrary` and `at_log` |
| What proves the exact asymptotic statement? | `ChildRate`: `Charged.coefficient_interval`, `improvement`, `strict_price`, `price_infimum`, `affine_above`, `epsilon_bound`, `eventual_networks` and `eventual` |
| How are the printed numbers checked? | `ChildBounds`: `last_cell`, `switched_66`, `power_66`, `power_65` and all `affine_…` and `depth_…` pairs; `ChildAudit`: `Table` and nine `verified_…` raw layer statements |
| Which limits refer to the proof method only? | `SparseBarrier`, `ChildPath`, `ChildFloor`, `ChildEnvelope`: `Charged.product_separation`, `Path.price_floor`, `Path.gap`, `Envelope.relaxed_floor` and `Envelope.power_floor`. The construction's upper estimate is `Envelope.bound`. |

The archive includes a build and replay procedure, local checks against the [pinned comparator-network specification](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/contributions/UpperBoundContrib/Spec.lean), and independent rational checks. The separate [upstream fingerprint list](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/TRUSTED.sha256) disagrees with [the tickets script](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/scripts/tickets) at the pinned revision. That script is not part of the proof. This is a local Lean verification, not an upstream CI pass.

The common-image argument builds on [Anton Totomanov's sorting-network size construction](https://hexagonmath.org/pdf/2612.03792v1); see also [An improved upper bound on the size of sorting networks](https://hexagonmath.org/pdf/2612.05442v1). Size counts comparisons, whereas depth counts layers on a parallel schedule. The clock and the physical network proof address this latter question. No claim of priority, optimality, independent peer review or external acceptance is made.
