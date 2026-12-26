# Sorting networks below 65: four bounds for the compression potential

The asymptotic depth coefficient falls from **65.79809197452468…** to **64.973507488762824…**. The key is what happens when one output of a layer of comparisons contains very few ones. A bound on the sum of the two children's entropy budgets lets that child spend too much. Keeping its separate budget leads to a shallower compression tree that still works for every input. The network does not test which input it has.

## Main result

Let \(D(n)\) be the minimum depth of a sorting network on \(n\) wires with disjoint min/max comparators in each layer. Put \(L=\log_2 n\); throughout \(n\) is a positive integer, not necessarily a power of two. Define
\[
 a=\frac{\ln 2}{-\ln(0.9344)},\qquad b=\frac{\ln 2}{-\ln(0.8285)},\qquad
 C=\frac{449}{107}a+6b.
\]
The exact expression matters. Lean proves
\[
 \boxed{64.9735074887628239<C<64.9735074887628242.}
\]
A rounded decimal need not be an upper bound. The finite schedules in this guide use exact rational coefficients strictly greater than \(C\).

- **At any coefficient above \(C\):** Given \(\varepsilon>0\), the proof gives an explicit constant \(B_\varepsilon\) with \(D(n)\le(C+\varepsilon)L+B_\varepsilon\) at every width. A second bound gives \(D(n)\le(C+\varepsilon)L\) beyond an explicit threshold. This is an eventual pointwise theorem, not just a numerical estimate of a limsup.
- **At \(C\) itself:** With \(s=\sqrt{L(1+\log_2(1+L)/128)}\), one has
\[
 \boxed{D(n)\le CL+16{,}730s \qquad(n\ge1).}
\]
The excess is \(o(L)\). Neither a bounded excess nor an eventual zero excess at the exact \(C\) is claimed.
- **A concrete coefficient below 65:** At every width, \(D(n)\le64.975L+54{,}999{,}991{,}819\). For all \(n\ge2^{148{,}606{,}881{,}120{,}013}\), one has \(D(n)\le64.975L\). These two bounds use different schedules.
- **A limit on the method:** A companion branching argument shows that changing only the potential can save less than **0.0000192** more in the leading price if the contraction rates, packet tests, radix and layer counts specified here are kept. This is not a lower bound on sorting networks.

The depth statements have comparator-network witnesses, not just parameters that pass inequalities. For example, `AKS701.Refined.verified_depth_64_975` produces a fixed list of layers before the ordered type and input are chosen, proves disjointness, and shows that evaluating the comparisons returns a sorted permutation. The construction uses noncomputable choices. It is not a practical wiring generator or a simulation at the indicated widths.

### Fourteen explicit pairs of bounds

Each row gives two bounds: \(D(n)\le cL+B\) for every \(n\ge1\), and \(D(n)\le cL\) for every \(n\ge 2^K\), including the endpoint. For example, at **65** the fixed overhead is **2,842,408,699** and the zero-overhead tail begins at \(2^{454{,}068{,}575{,}416}\). Where two scales \(h\) appear on the left, the width alone selects between two complete networks. Every decimal in the first column is an exact rational number. These thresholds are sufficient, not claimed minimal.

| \(c\) | All-width \(h\) | All-width \(B\) | Tail \(h\) | Tail exponent \(K\) |
|---:|---:|---:|---:|---:|
| 65 | 8,178, 8,768 | 2,842,408,699 | 17,954 | 454,068,575,416 |
| 64.99 | 14,424, 15,370 | 4,784,478,342 | 29,282 | 1,175,594,833,278 |
| 64.98 | 37,374, 38,295 | 12,389,647,378 | 74,742 | 7,703,200,409,180 |
| 64.976 | 98,901 | 32,651,811,348 | 201,083 | 52,864,341,516,363 |
| 64.9753 | 138,409 | 45,695,374,221 | 261,417 | 102,782,028,760,443 |
| 64.97521239121585 | 145,643 | 48,083,680,137 | 297,557 | 113,780,235,300,317 |
| 64.975 | 166,592 | 54,999,991,819 | 330,513 | 148,606,881,120,013 |
| 64.974 | 510,580 | 168,567,641,190 | 1,021,893 | 1,380,877,522,725,485 |
| 64.9736 | 2,786,271 | 919,887,147,990 | 5,605,895 | 40,096,243,871,807,343 |
| 64.97351 | 107,395,868 | 35,456,752,298,796 | 213,805,732 | 56,887,494,579,706,101,117 |
| 64.973508 | 539,061,447 | 177,971,171,022,174 | 1,071,615,762 | 1,399,027,150,248,865,628,648 |
| 64.97350749 | 238,585,771,234 | 78,769,107,759,369,136 | 472,801,321,412 | 256,486,524,578,029,015,445,923,743 |
| 64.973507488763 | 1,921,442,202,762,895 | 634,364,267,160,895,439,010 | 3,875,144,015,243,956 | 15,082,546,280,955,785,795,146,048,840,413,902 |
| 64.97350748876284 | 36,224,878,486,339,177 | 11,959,645,968,500,023,395,474 | 71,919,794,016,091,027 | 5,183,375,741,833,357,138,242,938,587,929,131,471 |

The last row has \(c=1624337687219071/25000000000000\). At the other end of the table, a single scale \(h=8628\) already gives \(65L+2{,}851{,}120{,}188\). The two-scale argument improves the overhead, but is not needed to establish the existence of an affine bound.

The three-branch limit \(C_3=(235/56)a+6b\) lies strictly above the sixth row's \(64.97521239121585\). Consequently the fourth branch also turns \(C_3\) itself into an all-width affine bound with overhead \(48{,}083{,}680{,}137\) and a zero-intercept tail from \(2^{113{,}780{,}235{,}300{,}317}\). See `Refined.at_charged`.

### Previous bounds and finite prefixes

The full `Refined.Table` includes the 28 earlier pairs in `Charged.Table`. In particular, at 66 the overhead falls from the grouped-precision result \(281{,}640{,}184\) to \(66{,}436{,}501\), and the sufficient exponent falls from \(5{,}605{,}322{,}444\) to \(258{,}653{,}853\). That is a factor of about 21.67 in the exponent, not in the width. At this scale the third bound already beats the fourth, so this improvement is not attributed to the fourth branch alone.

Column sorting, with a sharper check of the last two dyadic blocks, gives
\[
\begin{aligned}
 1\le n\le2^{128}&\ \Longrightarrow\ D(n)\le(8224/127)L\le CL,\\
 1\le n\le2^{130}&\ \Longrightarrow\ D(n)\le(8483/129)L\le66L .
\end{aligned}
\]
For instance, \(\lceil L\rceil=128\) gives a column budget of \(128\cdot129/2-32=8224\) and \(L>127\). The proof treats \(n=1\) separately through the smaller-width result. The prefix and the tail do not prove \(D(n)\le65L\) on the whole intervening range \(2^{128}<n<2^{454{,}068{,}575{,}416}\).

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
| Minimum of \(W,S,T,U\), finer sparse bound | 0.9344 | \((449/107)a+6b\) | 64.973507488763 |

The ordering potential \(X^{11/16}(1-X/8)\) and the ordering factor \(\phi=0.8285\) are unchanged. To separate the two effects, change the compression factor first and then change the precision requirement. The improvement in the coefficient is
\[
 \underbrace{\tfrac{17}{4}\big(F(0.9348)-a\big)}_{\text{faster contraction: about }0.275606}
 +\underbrace{\big(\tfrac{17}{4}-\tfrac{449}{107}\big)a}_{\text{fewer precision bits: about }0.548979}.
\]
The total is strictly between 0.824584485761 and 0.824584485762. In particular, the third term takes the coefficient below 65, and the exact gain from the fourth is \(a/5992\), about 0.001705. The last step does not improve every finite schedule.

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
 U(p,c)&=2^{20}(r+c)^{193/214},\\
 V(p,c)&=\min\{W(p,c),S(p,c),T(p,c),U(p,c)\}.
\end{aligned} \tag{2}
\]
In the Lean sources \(W,S,T,U,V\) are respectively `Law.W`, `Law.Fusion.S`, `Law.Child.T`, `Law.Fine.T` and `Law.Fine.best`. The induction needs a seed, a noise estimate and a split estimate:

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
 G(t,w)=(1+t)w+3+t+h_0(1-t)+h_0(2t).
\]
The sparse analogue of (4) follows from
\[
 E(t)(1+t)\le4\theta^2,\qquad
 E(t)G(t,176)\le4\theta^2\cdot177.30684.
\]
These are rational Young and entropy-tangent estimates in `FusionEdge.lean`. Linearity in \(w\) gives \(E(t)G(t,w)\le4\theta^2(w+1.30684)\). The estimates \(2p+B_0\le pG(t,w)\) and \(p+H(p)-d\ln2\ge p(w+1.30684)\) finish the comparison. The zero endpoint is exact.

To prove a bound for a minimum, select a minimizing expression at the parent. Each child minimum is at most that same expression at the child. The child does not need to stay on the same side of the parent's boundary. This observation explains why a local sparse estimate suffices and why no input-dependent wiring is introduced.

## The two child charges

### Why the smaller child can be charged more

Assume ones are rare and put \(q=p-d\). The proof uses two versions of a single inequality:
\[
 \kappa\big(H(q)+q\big)\le 2I+\lambda p. \tag{5}
\]
The following are joint choices, not independently selectable bounds. The logarithms in the proof of (5) are natural.

| Branch | Hypothesis | Lower bound on \(w=-\ln p\), \(p>0\) | Tangency bit \(j\) | \(\kappa\) | \(\lambda\) |
|---|---:|---:|---:|---:|---:|
| \(T\) | \(p\le2^{-720}\) | 490 | 17 | 0.95 | 0.000016 |
| \(U\) | \(p\le2^{-119840}\) | 80,000 | 26 | 0.9995 | 0.00000004 |

The case \(p=0\) is immediate. Otherwise, use the upper tangents for \(h_0\) at \(p\) and 1, and \(h_0(1-p)\ge p(1-p)\), to get
\[
 2I\ge(2w-1)q-h_0(q)-2p^2.
\]
The bounds \(H(q)+q\le h_0(q)+2q\) and
\[
 h_0(q)\le q(w+j\ln2-1)+p/2^j
\]
from tangency at \(p/2^j\) give
\[
 2I-\kappa(H(q)+q)\ \ge\
 [(1-\kappa)w-(1+\kappa)j\ln2-\kappa]q
 -(1+\kappa)p/2^j-2p^2.
\]
In each row the bracket is nonnegative and the two remaining terms cost at most \(\lambda p\). For example, in the last row one can use \(p\le10^{-9}\) and \(\ln2\le0.69315\). The argument does not divide by \(q\), so the empty child is included.

Put \(x=r(p_-)+u,\ y=r(p_+)+v,\ z=r(p)+c+\eta\). The identity defining \(c\) gives \((x+y)/2\le p+c-I\). The low child's own entropy cap and (5) give
\[
 \frac{\kappa}{2}x\le I+\frac{\lambda}{2}p+\frac{\kappa}{2}\eta .
\]
Adding eliminates \(I\). The resulting two inequalities are
\[
 \begin{array}{ll}
 T:&0.975x+0.5y\le1.000008z,\\
 U:&0.99975x+0.5y\le1.00000002z .
 \end{array} \tag{6}
\]
If zeros are rare, reflect \(p\mapsto1-p\) and exchange the children. Both individual caps in (1) are therefore essential to this proof.

### The fractional powers

For \(\beta=i/k\) with \(0<i<k\), weighted AM-GM proves \(t^\beta\le mt+e\) for \(t\ge0\) when \(m,e\ge0\) and
\[
 i^i(k-i)^{k-i}\le k^k m^i e^{k-i}.
\]
Clearing denominators makes this an integer comparison. For \(z>0\) apply one support at \(x/z\) and the other at \(y/z\).

| Branch | \(\beta\) | \((m_1,e_1)\) | \((m_2,e_2)\) | Multiplier in (6) |
|---|---:|---:|---:|---:|
| \(T\) | \(101/112\) | \((1.64307,0.000398)\) | \((0.8426,0.183178)\) | 1.6852 |
| \(U\) | \(193/214\) | \((1.68497865,0.00031409)\) | \((0.84270,0.18308546)\) | 1.6854 |

For \(U\), the slopes are exactly \(1.6854(0.99975,0.5)\). Thus
\[
 \frac{x^\beta+y^\beta}{z^\beta}
 \le1.6854(1.00000002)+0.00031409+0.18308546
 =1.868799583708 < 1.8688=2\theta .
\]
The analogous sum for \(T\) is \(1.8687894816\). If \(z=0\), (6) forces \(x=y=0\). This proves both power inequalities with the same \(\theta\).

### Why the cutoffs and noise are safe

For \(r\ge2^{-720}\), one has \(S(p,c)\le T(p,c)\) for all \(c\ge0\). After squaring, it suffices to use \(45/56-79/100=19/1400\) and \(720(19/1400)<10\). Similarly,
\[
 193/214-101/112=1/11984,\qquad
 2^{10}(r+c)^{1/11984}\ge1 \quad (r\ge2^{-119840}).
\]
Thus \(T\le U\) outside the second sparse region. Only when the new term strictly improves the previous minimum does it need a local proof of (3). The huge cutoff \(2^{-119840}\) is a **density**, not a claimed minimum network width.

For a term \(2^\ell(r+c)^\beta\), with \(\ell=10\) or \(20\), the exponent is at least \(3/4\). For \(0\le\eta\le 2^{-4\ell}\), subadditivity gives
\[
 2^\ell(t+\eta)^\beta\le2^\ell t^\beta+2^\ell\eta^\beta
 \le2^\ell t^\beta+\sqrt\eta \qquad(t\ge0).
\]
For larger noise, the sparse parent and both its children have minority density at most twice the corresponding density cutoff. There \(A_0\le1/2\) and \(Y+c\le2\eta\) under the entropy cap, so \(W\le\sqrt\eta\). This handles both the top comparison and the split. The prefactor \(2^{20}\) is paid once in the height estimate, not once per layer.

## From entropy to disjoint comparator layers

### The fixed wiring and the error radius

For a binary word \(z\) on \(N\) wires let \(p_z\) be its density. The attached cost \(c(z)\) is a proof device. With \(R\) a size bound, the induction keeps
\[
 \sum_{z\in\{0,1\}^{N}}\exp\big(N(c(z)-H(p_z))\big)
 \le\exp\big(N\eta-4\ln(R+1)\big).
\]
At a leaf of width \(w\), take cost zero, the identity network and the two constant reference words. The sufficient size condition is \(5\ln(R+1)\le w\eta\). At a branch on \(2N\) wires, compare corresponding wires of the two halves, apply a fixed permutation to each half and run two copies of the child network in parallel. Averaging the parent mass over independent permutations bounds its expectation by \((N+1)^4\) times the square of the child mass. The sum over inputs occurs **before** the permutations are chosen. One pair of permutations therefore works for all inputs.

The orientations of the mixed pairs give \(2^{2Nd}\) inputs with the same compared halves on \(2N\) wires. Their contributions imply the parent inequality in (1). The two inductive upper bounds on child costs give the remaining caps. The strengthening in `Law.Fine.Packed.next` is to pass both caps to the contraction lemma instead of throwing them away.

After \(j\) layers on \(M=2^j w\) wires, at most \(2^{2^j}\) reference words suffice. For each input there is a reference word at Hamming distance at most
\[
 M\left(8\theta^j V(p,c)+128(1-\theta^j)\sqrt\eta\right)
\]
from the output, with at most twice the input count of either symbol. At a branch the sizes of the reference families multiply, the distances add, and (3) absorbs the extra noise because \(128(1-\theta)\ge8\). The circuit never computes the reference word or the cost.

### What the fourth bound buys

Let \(h\ge8\) be the integer scale, \(\delta=2^{-8h}\) and \(J_h=\lceil\log_2(8h+1)\rceil\). A short packet at capacity \(P\) satisfies
\[
 M\le2\delta P,\qquad Mr\le\delta^2P/16.
\]
Entropy tangents give \(H(p)\le8hr+\delta\), so \(r+H(p)\le2^{J_h}(r+\delta)\). At full cost \(H(p)\), write each term as \(\sqrt{A(Y'+H(p))}\) with \(0\le Y'\le H(p)\). For \(U\) we have
\[
 A=2^{40}(r+H(p))^{86/107},\qquad Y'=r,
\]
since \(2(193/214)=1+86/107\). To get \(A\le 2^{2m}(r+\delta)\), raise to the 107th power and use \((r+\delta)^{21}\ge2^{-168h}\). It suffices that \(214m\ge4280+168h+86J_h\). Together the four estimates allow
\[
\begin{aligned}
 m_1&=\lceil8h/9\rceil,&
 m_2&=5+\lceil21h/25\rceil,\\
 m_3&=10+\left\lceil(88h+45J_h)/112\right\rceil,&
 m_4&=20+\left\lceil(84h+43J_h)/107\right\rceil,\\
 m&=\min(m_1,m_2,m_3,m_4),&
 s_h&=8h+15+m .
\end{aligned}\tag{7}
\]
This minimum is used to choose an actual integer height and depends only on \(h\). It is distinct from the pointwise minimum in (2), which is solely part of the analysis.

Multiplying the two factors by \(M\) gives \(MA\le3\cdot2^{2m}\delta^2P\) and \(M(Y'+H(p))\le(h+5)\delta^2P\). Thus
\[
 M V(p,H(p))\le2^m\sqrt{3(h+5)}\,\delta^2P .
\]
If \(\theta^f\sqrt{3(h+5)}\le2^{-s_h}\), the contribution \(8M\theta^fV(p,H(p))\) is at most \(\delta^3P/4096\), exactly the short-packet allowance.

Two examples illustrate why it pays to retain all four options. The heights below use the same integer rounding rule as the range table.

| \(h\) | \((m_1,m_2,m_3,m_4)\) | Four possible short heights \(f\) | Chosen term |
|---:|---|---|---|
| 396 | 352, 338, 326, 336 | 36,166; 36,023; 35,900; 36,002 | \(T\) |
| 17,954 | 15,960; 15,087; 14,124; 14,122 | 1,630,590; 1,621,672; 1,611,834; 1,611,813 | \(U\) |

### Why the network sorts exactly

A node of the rank tree receives a packet from above and a collection from below. The preparations need not be run in series. If they arrive at times \(t_1,t_2\), their preparation heights are \(j_1,j_2\), and the common ordering tree has height \(w_o\), the deadline condition is \(t_i+j_i+w_o\le t_{\rm end}\) for each \(i\). Clock spacing, including the first and last steps, is proved in `FineClock.lean`.

For a large arrival the Hamming error is charged against a tolerance of \(\delta^3P/4096\) in the rare case or \(\delta^2P/32768\) otherwise. The remaining noise fits into the smaller allowance. The proof includes nondivisible lengths by allowing every pattern on the leftover wires. At intermediate sizes one arrival uses sorted columns, and at small sizes the receiver sorts exactly.

The ordering argument selects one shuffle and output order for the whole product of reference families. Nonexpansion of Hamming distance through comparators transfers the estimate to the actual input. Reserve comparisons give both a uniform error bound and a relative bound when one side of a rank cut is rare. The induction in `FineLayers.lean` tracks the outstanding errors for all cuts, the multiset of keys and the availability time of every part. The final packets use the exact receiver; no approximation remains. The compiler realizes these operations by disjoint physical comparisons.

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
The second line is the network theorem `Loom.network_power`. The leading coefficient comes from the level charge \(A\), but the much larger fixed term determines how soon a particular coefficient becomes useful.

From (7), \(s_h=(940/107)h+O(\log h)\). Thus the leading price in (9) is
\[
 \frac{2(940/107)a+16a+3\cdot16b}{8}=\frac{449}{107}a+6b.
\]
The proof does not rely on this informal limit calculation. For every schedule in `Loom.Param`, `Refined.strict_price` proves \(A/x>C\). Conversely, take \(h=t^2\) with \(t\ge64\), add \(t\) bits to cover the short square-root factor, and round each of the three complete heights up once. Then \(A\le Cx+30t+1772\) and \(A/x\le C+8/t\). This makes \(C\) exactly the infimum of the specified **schedule prices**, not a proved optimum of sorting depth.

### Explicit thresholds for arbitrary slack

When \(L>63x\), take \(d=\lceil L/x\rceil\). Restrict the power network to its first \(n\) wires, thinking of the other wires as carrying a largest sentinel. The minimum always goes to the smaller index, so no retained value moves to a deleted wire. The proof of `Loom.arbitrary` uses binary inputs for this restriction and the zero-one principle for general values. Restriction does not increase depth, and \(d\le L/x+1\) gives \(D(n)\le (A/x)L+F_{\rm pow}+A\).

For \(L\le63x\) the earlier bound \(D(n)\le(584/3)L\le196L\) suffices. Put \(B_0'=F_{\rm pow}+A\) for the chosen schedule. For each \(\varepsilon>0\) take \(t=\lceil16/\varepsilon\rceil+64\) in the square-scale construction above, so that \(8/t\le\varepsilon/2\). Then one can use
\[
 B_\varepsilon=\max\{B_0',196\cdot63x\},\qquad
 L_\varepsilon=\max\{63x+1,\,2B_0'/\varepsilon\}.
\]
This gives \(D(n)\le(C+\varepsilon)L+B_\varepsilon\) for every positive width and \(D(n)\le(C+\varepsilon)L\) if \(L\ge L_\varepsilon\). The table uses more efficient integer witnesses.

### Reproducing the finite schedules

Set \(P_0=10^{15}\), \(Q_c=10215775498537319\), \(Q_o=3684240034975649\). Proved rational logarithm enclosures give \(a\le Q_c/P_0\) and \(b\le Q_o/P_0\). Take \(v=128\), and choose the least \(j\) with \((3(h+5))^v\le2^j\). The heights used in the fourteen-row table are
\[
 f=\left\lceil\frac{Q_c(2v\,s_h+j)}{2vP_0}\right\rceil,\quad
 u=\left\lceil\frac{Q_c(16h+20)}{P_0}\right\rceil,\quad
 w_o=\left\lceil\frac{Q_o(16h+18)}{P_0}\right\rceil.
\]
Raising the first test of (8) to \(2v\) pays for the square root. Lean checks the integer inequalities for each tuple, not how the tuple was found. The exact \(C\) uses real logarithms, not these slightly larger rational prices.

Here is the full cost calculation in `Loom.Param.fixed` and `research/check_grouped.py`, function `price`. Set \(w=48h+60+\lfloor h/64\rfloor\), \(H_f=f+w\), \(H_u=u+w\). Define
\[
\begin{aligned}
 s_1&=\left\lceil(197H_f-D_\uparrow)/x\right\rceil,&
 s_2&=\left\lceil(196w+w_o-D_\uparrow)/x\right\rceil,\\
 g&=\left\lceil(s_1+14)/(x-1)\right\rceil,&
 \tau&=\left\lceil(s_1+g)/14\right\rceil .
\end{aligned}
\]
Write \(q=H_f-x-4\) and \(R_q=\sum_{i=1}^{17}\min(q,ix)\). The two receiver transitions have fee \(E_{\rm fee}\); the fixed charge includes that fee, initialization, final exact work and clock allowances, less the overlap already counted in \(Ad\):
\[
\begin{aligned}
 E_{\rm fee}&=(s_1-17\cdot197)q+197R_q+s_2(u-f),\\
 F_{\rm pow}&=\big(448h+275+E_{\rm fee}+g(q+u-f)+784(4h)+12\tau\\
 &\hspace{6em}{}-6D_\downarrow-2D_\uparrow\big)_+ .
\end{aligned}
\]
Here \(t_+=\max(0,t)\). The padded intercept is \(F_{\rm pow}+A\); it differs from \(F_{\rm pow}\) even if exactly the same heights are used.

For a target \(c\) and a tail schedule with \(A<cx\), the table uses
\[
 d=\left\lceil\frac{F_{\rm pow}+A}{cx-A}\right\rceil,\qquad
 K=\left\lceil\frac{Ad+F_{\rm pow}}{c}\right\rceil .
\]
In each row \(d\ge64\), \((d-1)x<K\le dx\), \(Ad+F_{\rm pow}\le cK\), and \(Ad+F_{\rm pow}+A\le cxd\). On \(K\le L\le xd\) restrict the one network at \(2^{xd}\). For \(L\ge xd\) use the padded affine bound, whose slope is now below the target. Both ends are included. This proves the entire tail, not just the chosen powers.

## Worked check at 65

For the fixed overhead, \(h=8178\) and \(h=8768\) give two network bounds, each valid at every positive width:
\[
 \frac{4252376}{65420}L+2{,}702{,}411{,}215,\qquad
 \frac{4559068}{70140}L+2{,}897{,}388{,}275.
\]
Subtract \(65L\). The first line increases and the second decreases. The lower of the two has its maximum at
\[
 L=\frac{11183296305764100}{92801},\qquad
 B=\frac{263778369602195}{92801}<2{,}842{,}408{,}699.
\]
This proves the first row's all-width claim. `Refined.switched_65` retains the rational overhead and `Refined.affine_65` uses its ceiling.

For the tail, `Refined.power_65` supplies, for every integer \(d\ge64\), a comparator network of width \(2^{143628d}\) with
\[
 D(2^{143628d})\le 9{,}333{,}944d+5{,}921{,}493{,}638 .
\]
Here \(h=17954\), \(x=143628\), \(65x-A=1876>0\), and \(d=3{,}161{,}422\) is used for the first block. At \(K=454{,}068{,}575{,}416\), the exact checks are
\[
\begin{aligned}
 (d-1)x &=454{,}068{,}575{,}388 < K < xd=454{,}068{,}719{,}016,\\
 65K-(Ad+F_{\rm pow}) &=34,\\
 65xd-(Ad+F_{\rm pow}+A) &=90.
\end{aligned}
\]
The first margin pays for the restricted network beginning just 28 logarithmic units into the block. The second pays for all subsequent widths by the padded affine estimate. No interpolation of unproved network depths is used. The fourth term saves 21 layers in the short tree here, but at the smaller scales 8178 and 8768 it ties the earlier result because the minimum still selects the third term. The new all-width overhead at 65 comes from switching schedules, not from attributing a saving to the fourth term at those scales.

## What is close to a limit, and what is not

### Remainder in this clock

Write \(k=\log_2(1+L)\) and \(s=\sqrt{L(1+k/128)}\). For \(s\ge300000\) choose
\[
 h=\lceil s/43+1/2\rceil,\qquad j=\lceil65k/256-7/4\rceil .
\]
Then \(k\ge36\), \(3(h+5)\le2^{2j}\), and \(J_h\le2j+2\). The rounded short height may be clipped to its already certified upper endpoint. `FineEnvelope.lean` proves
\[
 8s/43\le x\le8s/43+8,\qquad A\le Cx+1554(1+k/128),\qquad
 F_{\rm pow}+A\le45000x.
\]
The slope contributes at most \(8353s\) in excess of \(CL\), leaving enough for the intercept in \(16730s\). For \(s\le300000\), the three-term bound \(C_3L+16000s\) suffices because \(C_3-C<0.002\) and \(L\le s^2\). Both bounds remain available at every width, so the larger remainder constant need not worsen a finite-width guarantee.

For every `Loom.Param` one also has \(F_{\rm pow}\ge41000x\) and \(A\ge Cx+1156+(459/25)\log_2 x\). Even with the padding charge removed,
\[
 CL+13390s\ \le\ (A/x)L+F_{\rm pow}\ \le\ Ad+F_{\rm pow}\qquad(0\le L\le xd).
\]
This is a lower bound on the **expression used to pay for the network**, not on its actual depth. Simply choosing the scale more accurately cannot give \(CL+O(1)\) from this expression.

### A branching lower bound for arbitrary potentials at fixed rates

This second limitation does not assume any of the four formulas in (2). Let \(V\) be any real-valued function obeying the following zero-noise interface (`Charged.Path.Admissible`):

- **Seed:** \(r(p)\le8V(p,0)\) for every \(p\in[0,1]\).
- **Top comparison:** \(V(p,c)\le V(p,H(p))\) whenever \(0\le c\le H(p)\).
- **Split:** For all real splits and costs satisfying (1) at \(\eta=0\), the last inequality of (3) holds at \(\eta=0\).

No differentiability, asymptotic power law or monotonicity between intermediate costs is assumed. Suppose also that the full short test (`Charged.Path.Short`) holds for every real feasible packet:
\[
 \left.
 \begin{gathered}0\le p\le1,\quad M,P\ge0,\\ M\le2\delta P,\quad Mr(p)\le\delta^2P/16\end{gathered}
 \right\}
 \ \Longrightarrow\
 8M\theta^f V(p,H(p))\le\delta^3P/4096 .
 \tag{10}
\]
The rates are \(\theta=0.9344\), \(\phi=0.8285\). The theorem `Refined.Branch.price_floor` gives, for every \(h\ge1\) and heights \(f,u,w_o\) satisfying (10) and the full and ordering decay tests in (8),
\[
 \frac{2f+u+3w_o}{8h-4}>
 C_{\rm br}:=(6-2\gamma)a+6b,\qquad \gamma=\frac{4485}{4973}.
\]
This already drops all nonnegative clock surcharges. The bound concerns any potential using these tests, not just the clock with the particular value of \(s_h\) in (7).

#### Why keeping both children matters

Putting \(d=p\) follows only one nonempty child. That simpler argument in `ChildPath.lean` gives \(4a+2+6b\), about 64.9685422. Instead keep a small positive lower child. At a density \(0<p\le1/16\), attach a resource \(0<m\le p\) and define an auxiliary cost cap
\[
 B(p,m)=-m\ln p+p/4-4p^2.
\]
It satisfies \(0\le B(p,m)\) and \(B(p,m)+p\ln2\le H(p)\). When \(p\le1/32\), put
\[
 \rho=1/586,\quad \sigma=585/293=2(1-\rho),\quad d=p-\rho m .
\]
Pass resources \(\rho m\) and \(\sigma m\) to the children. The lower child's density is exactly \(\rho m\); the upper child's density is \(p+d\ge\sigma m\). Both densities are at most \(1/16\). The key closure inequality is
\[
 I+\frac{B(p-d,\rho m)+B(p+d,\sigma m)}2\le B(p,m). \tag{11}
\]

To see (11), put \(y=p+d\). In the left side minus the right side, the \(h_0(p-d)\) term cancels. Use \(d\ln d\le d\ln p\), \(h_0(1-p)\le p\), and \(h_0(1-y)\ge y(1-y)\). The difference is at most
\[
 \rho m/2-(1-\rho)m\ln(y/p)+y^2/2-4d^2 .
\]
As \(d\ge3p/4\), we have \(y^2\le8d^2\) and \(\ln(y/p)\ge1/3\). The displayed upper bound is nonpositive. This proves closure without assuming that the cost equals its cap.

#### Finite descent before passing to a limit

Let \(\xi=9/10\), \(Q=999/1000\). Comparing integer powers proves
\[
 \rho^\gamma+\sigma^\gamma\ge 2\theta,\qquad
 \rho^\xi+\sigma^\xi\le 2\theta Q.
\]
For example the two lower witnesses are \(3189450/10^9\) and \(1865610552/10^9\). Their sum exceeds \(2\theta\) by \(2/10^9\). To check each, raise to the 4973rd power, with no floating-point evaluation.

For every finite depth \(j\) one can choose a cost \(c_j\) satisfying
\[
 0\le c_j\le B(p,m),\qquad
 V(p,c_j)\ge R_j(m):=(m^\gamma-Q^j m^\xi)/256.
\]
At \(j=0\), \(R_0(m)\le0\) and the seed allows \(c_0=0\). At \(p\ge1/32\) the seed alone also suffices, since \(V(p,0)\ge p/8\ge1/256\). Otherwise take the two inductive cost witnesses and use the parent cost identity. Equation (11) makes the parent feasible, including the orientation term, and the power comparisons give
\[
 R_j(\rho m)+R_j(\sigma m)\ge2\theta R_{j+1}(m).
\]
The split inequality proves the induction. Now put \(m=p\), compare every witness to \(V(p,H(p))\) using the top comparison, and let \(j\) tend to infinity. Only the scalar lower bound is sent to the limit; the costs need not converge. In particular
\[
 V(p,H(p))\ge p^\gamma/256\qquad(0<p\le1/16).
\]
Use \(M=2\delta,\ P=1,\ p=\delta/32\) in (10). Both packet constraints are tight. Substitution forces
\[
 \theta^f(2^{-8h-5})^\gamma\le2^{-16h-8},\qquad
 f\ge a\big((2-\gamma)8h+8-5\gamma\big).
\]
Combining this with \(u\ge a(16h+20)\) and \(w_o\ge b(16h+18)\) proves the claimed conditional price floor.

### How much is still available at fixed rates?

Lean proves \(64.97348829018301<C_{\rm br}<64.97348829018303\). The identity \(4485\cdot214-193\cdot4973=1\) gives an exact expression for the gap:
\[
 \boxed{C-C_{\rm br}=a/532111,\qquad
 0.000019198579<C-C_{\rm br}<0.000019198580.}
\]
The floor has not been shown attainable. It does not apply if one reduces the compression or ordering factor, proves a narrower set of feasible packet states, changes the radix or the number of preparations, or uses a different analysis. For a larger gain, the natural next experiment is to track which child states can coexist across two consecutive splits instead of imposing the same independent one-step test on every real split. This is a research direction, not a further bound.

## Lean proof map

The root is `AKS701.FineAudit`. The namespace `AKS701` is retained for compatibility. In `Refined.same_wiring` a minimum-depth witness is chosen after the individual network bounds have been established. This proves that a single network at a given width satisfies all applicable clauses, not that different schedules have identical comparator pairs.

| Question | File and main entry points under `AKS701` |
|---|---|
| What are the two contraction factors? | `LawRates`, `CertCover`, `PolarData`: `Law.Cert.compression_test` and `Law.PolarCheck.ordering_test` |
| Why do the first three terms work? | `LawPotential`, `FusionEdge`, `FusionPotential`, `ChildCharge` and `ChildPotential`; the companion guides give the earlier tables and certificate details |
| Where does the fourth charge enter? | `FineCharge`: `Law.Fine.information`, `asymmetric`, `two_powers`, `dominates`, `coarse` and `add_noise` |
| Where are both child caps used? | `FinePotential`: `Law.Fine.Closure`, `contract_four`, `Packed.next` and `packed` |
| Why do the heights suffice? | `FineClock`: `Loom.liftBits`, `shortBits`, `Heights` and `Loom.Grouped.Checks`; `FinePacket`: `fine_eq`, `fine_line`, `fast_cost` and `prep_cost` |
| Are these actual comparator layers? | `FineLayers`: `Loom.prepare`, `joint_order`, `splitter`, `evolve`, `start`, `power`, `network_power`, `arbitrary` and `at_log` |
| What exactly is the analytic conclusion? | `FineRate`: `Refined.coefficient_interval`, `improvement`, `strict_price`, `price_infimum`, `affine_above`, `epsilon_bound`, `eventual_networks` and `eventual` |
| What proves the numerical pairs? | `FineBounds`: `last_cell`, `switched_65`, `power_65`, `at_charged` and every `affine_…` and `depth_…` theorem; `FineAudit`: `Table`, `all_rows`, `same_wiring` and nine `verified_…` statements |
| What shows the width-dependent excess? | `FineFloor` and `FineEnvelope`: `Refined.Envelope.relaxed_floor`, `power_floor`, `no_fixed_relaxed` and `bound` |
| What is the scope of the obstruction? | `ChildPath`: `Charged.Path.Admissible` and `Short`; `Branch`: `Refined.Branch.split_budget`, `descend`, `at_top`, `short_floor` and `price_floor`; `FineAudit`: `Branch.actual`, `actual_short`, `gap` and `remaining` |

The archive includes a build and replay procedure, local checks against the [pinned comparator-network specification](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/contributions/UpperBoundContrib/Spec.lean), and independent rational checks. The separate [upstream fingerprint list](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/TRUSTED.sha256) disagrees with [the tickets script](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/scripts/tickets) at the pinned revision. That script is not part of the proof. This is a local Lean verification, not an upstream CI pass.

The common-image argument builds on [Anton Totomanov's sorting-network size construction](https://hexagonmath.org/pdf/2612.03792v1); see also [An improved upper bound on the size of sorting networks](https://hexagonmath.org/pdf/2612.05442v1). Size counts comparisons, whereas depth counts layers on a parallel schedule. The clock and the physical network proof address this latter question. No claim of priority, optimality, independent peer review or external acceptance is made.
