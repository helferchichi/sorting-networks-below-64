# Sorting networks below 64

[![Verify Lean proofs](https://github.com/helferchichi/sorting-networks-below-64/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/helferchichi/sorting-networks-below-64/actions/workflows/verify.yml)
[Lean 4.29.0-rc4](lean-toolchain) · [Bounds by input size](#depth-bounds-by-input-size) · [Proof guide](Sorting-networks-separated-compression.md) · [16 overheads and cutoffs](Sorting-networks-separated-compression.md#sixteen-explicit-pairs) · [Reproduce](docs/VERIFICATION.md) · [Cite](CITATION.cff)

This Lean 4 formalization proves an **asymptotic upper bound of approximately 63.8680721302** on the number of parallel comparator layers per binary logarithm of the width. At smaller widths, a [separate construction](#depth-bounds-by-input-size) sorts 1,000 inputs in at most 53 layers and one million inputs in at most 205. The wiring is fixed before the input is known. The result is about depth, not the total number of comparisons.

The comparator model and foundational lemmas come from [VarunVejalla/sorting-network](https://github.com/VarunVejalla/sorting-network) at [`6ac53d3`](https://github.com/VarunVejalla/sorting-network/commit/6ac53d34ba032c960a82e66a4ba50eb5276273fd). That project builds on [girving/aks](https://github.com/girving/aks), Geoffrey Irving's Lean formalization of the AKS sorting network. The [attribution notes](NOTICE.md) distinguish the imported files from the two-step compression proof, layer construction and depth estimates here.

## The theorem

Let D(n) be the [minimum sorting depth](AKS/Bounds/Minimum.lean) on n wires and let L = log₂ n. The [exact coefficient](AKS701/FacePrice.lean#L12-L13) uses F(t) = ln(2) / (−ln t):

```math
\limsup_{n\to\infty}\frac{D(n)}{\log_2 n}
\;\le\; C
= \frac{416}{99} F(0.932634208) + 6 F(0.8285) < 64.
```

Lean [bounds C strictly](AKS701/FacePrice.lean#L58-L62) between **63.868072130218711** and **63.868072130218723**. The proof gives more than a [limsup inequality](AKS701/FaceRate.lean#L243-L245): for every ε > 0, [all sufficiently large widths](AKS701/FaceRate.lean#L247-L265) admit a network of depth at most (C + ε)L. For the same positive slack, [a constant overhead](AKS701/FaceRate.lean#L221-L237) suffices at every positive width.

At C itself, the [all-width theorem](AKS701/FaceAudit.lean#L232-L246) has a growing remainder:

```math
D(n)\le C L+16050\sqrt{L\left(1+\frac{\log_2(1+L)}{128}\right)}
\qquad(n\ge 1).
```

The statement to inspect first is [`AKS701.Separated.same_wiring`](AKS701/FaceAudit.lean#L307-L325). For each positive width it gives one list of disjoint comparator layers satisfying [all applicable rows of the formal table](AKS701/FaceAudit.lean#L255-L305). For every linearly ordered type and every input, including repeated keys, the output is sorted and is a permutation of the input. The proof selects a minimum-depth witness; different schedules need not produce identical wiring.

## Depth bounds by input size

**15 log₂ n layers suffice for every width up to 268,435,456 inputs.** This follows from the [column sorter](AKS701/Column.lean#L27-L56), not the asymptotic compression argument. Each range below includes both endpoints and every integer width in between, not just powers of two. Where bounds overlap, take the smallest applicable upper bound.

### Bounds without an additive term

Write L = log₂ n. For [every integer c ≥ 15](AKS701/RangeAudit.lean#L356-L378), the column sorter gives D(n) ≤ cL whenever 1 ≤ n ≤ 2<sup>2c−2</sup>. The last row uses a different argument and has no upper cutoff.

| Upper bound on D(n) | Valid widths n | Lean proof |
|---|---|---|
| 15L | 1 ≤ n ≤ 2<sup>28</sup> = 268,435,456 | [`minimum_15`](AKS701/Frontier.lean#L85-L110) |
| 16L | 1 ≤ n ≤ 2<sup>30</sup> = 1,073,741,824 | [`column_prefix` at 16](AKS701/RangeAudit.lean#L356-L378) |
| 17L | 1 ≤ n ≤ 2<sup>32</sup> = 4,294,967,296 | [`column_prefix` at 17](AKS701/RangeAudit.lean#L356-L378) |
| 63.76L = (7970/125)L | 1 ≤ n ≤ 2<sup>126</sup> | [`prefix_126`](AKS701/TwoAudit.lean#L199-L223) |
| (8224/127)L ≤ 64.756L | 1 ≤ n ≤ 2<sup>128</sup> | [`prefix_128`](AKS701/ChildAudit.lean#L188-L212) |
| (8483/129)L ≤ 65.76L | 1 ≤ n ≤ 2<sup>130</sup> | [`prefix_130`](AKS701/GroupedAudit.lean#L137-L161) |
| 85L | 1 ≤ n ≤ 2<sup>168</sup> | [`prefix85`](AKS701/RangeAudit.lean#L380-L382) |
| 99L | 1 ≤ n ≤ 2<sup>196</sup> | [`minimum_99`](AKS701/Ranges.lean#L110-L112) |
| **194.45L** = (3889/20)L | **Every n ≥ 1** | [`uniform_3889`](AKS701/RangeAudit.lean#L117-L124) |

### Layer counts at specific widths

Let b = ⌈L⌉, so 2<sup>b</sup> is the smallest power of two at least n. The [column construction](AKS701/Column.lean#L9-L56) builds a sorter on 2<sup>b</sup> wires and restricts it to n wires, giving

```math
D(n)\le A(b)=\frac{b(b+1)}{2}-\left\lfloor\frac{b}{4}\right\rfloor.
```

For example, at 2<sup>28</sup> inputs the 15L bound gives 420 layers, while A(28) gives **399**. [Lean checks all seven rows](review/FiniteBounds.lean#L15-L46), including the rounding of A(b)/L **up** to the next hundredth when needed.

| Inputs n | b | At most A(b) layers | A(b)/L, rounded up |
|---:|---:|---:|---:|
| 1,000 | 10 | 53 | 5.32 |
| 10,000 | 14 | 102 | 7.68 |
| 1,000,000 | 20 | 205 | 10.29 |
| 134,217,728 | 27 | 372 | 13.78 |
| 268,435,456 | 28 | 399 | 14.25 |
| 1,000,000,000 | 30 | 458 | 15.32 |
| 4,294,967,296 | 32 | 520 | 16.25 |

These are upper bounds, not measured runtimes or claims of optimal depth. At 1,000 inputs, a separate counting argument gives the other side of the [verified interval 18 ≤ D(1,000) ≤ 53](AKS701/Frontier.lean#L112-L120).

### Bounds with a negative additive term

The first five bounds hold for **every** width starting at the indicated threshold. The two bounds with coefficient 99 have an upper cutoff as well.

| Upper bound on D(n) | Valid widths n | Lean proof |
|---|---|---|
| (701/3)L − 1,491 | n ≥ 91 | [`minimum_offset_from_91`](AKS701/Ranges.lean#L31-L51) |
| 196L − 1,491 | n ≥ 220 | [`minimum_offset_196_from_220`](AKS701/Progress.lean#L261-L262) |
| 196L − 1,896 | n ≥ 985 | [`minimum_196_from_985`](review/FiniteBounds.lean#L48-L61) |
| (584/3)L − 2,097 | n ≥ 2,285 | [`minimum_offset_584`](AKS701/MixedBound.lean#L68-L69) |
| 196L − 2,123 | n ≥ 2,376 | [`minimum_offset_196`](AKS701/Progress.lean#L255-L256) |
| 99L − 926 | 949 ≤ n ≤ 2<sup>186</sup> | [`minimum_99_from_949`](review/FiniteBounds.lean#L63-L76) |
| 99L − 1,491 | 96,998 ≤ n ≤ 2<sup>179</sup> | [`minimum_99_1491`](AKS701/Frontier.lean#L52-L71) |

## What the constants mean at finite widths

Each row gives two guarantees: **D(n) ≤ cL + B** for every n ≥ 1 and **D(n) ≤ cL** whenever n ≥ 2<sup>K</sup>. The schedules can differ. K is an exponent, not a wire count.

| Exact c | All-width overhead B | Sufficient exponent K |
|---:|---:|---:|
| 66 | 33,011,750 | 66,421,681 |
| 65 | 67,492,567 | 234,677,748 |
| 64 | 575,445,264 | 17,524,535,651 |
| 63.9 | 2,411,566,171 | 304,080,432,569 |
| 63.868072131 | 122,124,123,729,492,189 | 628,409,828,521,444,853,245,510,439 |

For example, [the 64 row](AKS701/FaceBounds.lean#L99-L108) gives 64L + 575,445,264 everywhere, but the zero-overhead tail starts at 2<sup>17,524,535,651</sup>. A separate [small-width construction](AKS701/TwoAudit.lean#L199-L224) gives 63.76L through 2<sup>126</sup>. These results do **not** establish 64L throughout the gap. The [uniform 194.45L bound](AKS701/RangeAudit.lean#L118) does hold at every positive width.

See [all 16 pairs and their parameters](Sorting-networks-separated-compression.md#sixteen-explicit-pairs), the [worked example at 64](Sorting-networks-separated-compression.md#worked-check-at-64), and the [Lean proofs of every row](AKS701/FaceBounds.lean). The last row above uses a rational value strictly larger than C. An [earlier table](AKS701/RangeAudit.lean#L410-L425) also gives large-width cutoffs for coefficients from 194 down to 67.

## How the construction works

After comparing the two halves of a Boolean input, the construction sends the lower and upper outputs to two smaller compressors. The proof tracks how far apart the children's densities become at the next split. It accounts for both children together and proves separate inequalities at the two endpoints of one child's allowed range. Only the analysis looks ahead. The network still uses fixed comparisons.

| Question | Mathematical argument | Lean entry points |
|---|---|---|
| Why does one choice of permutations work for every input? | [Joint counting and averaging](Sorting-networks-separated-compression.md#selecting-the-permutations-before-seeing-any-input) | [`Swaps.choose`](AKS701/TwoMass.lean#L60), [potential](AKS701/TwoPotential.lean) |
| How are the two endpoints combined? | [Separate supporting inequalities](Sorting-networks-separated-compression.md#why-the-two-endpoints-need-different-bounds) | [`Paid.interpolate`](AKS701/FaceCover.lean#L26), [`contract_two`](AKS701/FaceLaw.lean#L162) |
| Why does the bound cover every split? | [Interior](Sorting-networks-separated-compression.md#the-interior-estimate) and [edge cases](Sorting-networks-separated-compression.md#very-small-densities) | [Integer certificates](AKS701/FaceData.lean), [`compression_test`](AKS701/FaceCover.lean#L115) |
| How do the compressors yield a sorter? | [Packet timing and physical layers](Sorting-networks-separated-compression.md#the-physical-construction) | [`network_power` and `arbitrary`](AKS701/FaceLayers.lean#L1867-L1886) |
| Why this coefficient and these cutoffs? | [Layer counts](Sorting-networks-separated-compression.md#where-the-coefficient-comes-from) and [nonpower widths](Sorting-networks-separated-compression.md#why-the-tails-include-nonpowers) | [`price_infimum`](AKS701/FaceRate.lean#L213), [`last_cell`](AKS701/FaceBounds.lean#L28), [`Envelope.bound`](AKS701/FaceEnvelope.lean#L366) |

The [full proof map](Sorting-networks-separated-compression.md#lean-proof-map-and-reproducibility) lists the intermediate results. The name `AKS701` is historical; [the package root](AKS701.lean) imports the final `FaceAudit` module.

## Reproduce the checks

Use Bash, Git, Python 3.10+ and [elan](https://github.com/leanprover/elan). Run from the repository root with the committed [toolchain](lean-toolchain) and [dependency lock](lake-manifest.json). Do not run `lake update`.

```bash
bash review/check_saved.sh       # Integrity and saved reports, not a new proof check
bash review/check_numbers.sh     # Regenerate certificate data and check the tables
bash review/cache.sh             # Fetch the required Mathlib cache
bash review/verify.sh            # Build, inspect dependencies and check the specification
```

The [verification guide](docs/VERIFICATION.md) explains the 238 library modules, 36 final axiom guards, 763 declaration reports and [saved replay](logs/face-replay.log). To replay all dependencies in a fresh Lean environment after the build, run `lake env leanchecker --verbose --fresh AKS701.FaceAudit`. Run memory-intensive checks one at a time.

## Limitations and provenance

- **Exact coefficient:** The remainder at C is sublinear in L, not constant. The proof gives neither CL + O(1) at C nor a uniform bound of 64L.
- **Optimality:** C is the infimum of the analyzed schedule prices. This does not prove that the coefficient, overheads or cutoffs are optimal for sorting networks.
- **Construction cost:** The main argument proves existence. The [verified executable generator](review/FaceGenerate.lean#L18) uses exhaustive search, not an efficient method for large widths.
- **Verification:** Lean checks formal proofs, not the prose or Python programs. No claim of novelty, peer review or acceptance by the upstream project is made.
- **Upstream check:** All imported Lean files and the [Apache 2.0 license](AKS/LICENSE) match the pinned Git blobs. The upstream fingerprint list disagrees with its own unused `scripts/tickets` file. [Details and reproduction](docs/VERIFICATION.md#provenance-and-known-discrepancy).

When citing this work, please also credit [VarunVejalla/sorting-network](https://github.com/VarunVejalla/sorting-network) and [Geoffrey Irving's AKS formalization](https://github.com/girving/aks). Both software references are listed in [CITATION.cff](CITATION.cff).
