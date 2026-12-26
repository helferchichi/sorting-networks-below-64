# Attribution and scope of the imported code

This repository builds on [VarunVejalla/sorting-network](https://github.com/VarunVejalla/sorting-network), **Sorting-network depth bounds in Lean**, at commit [`6ac53d34ba032c960a82e66a4ba50eb5276273fd`](https://github.com/VarunVejalla/sorting-network/commit/6ac53d34ba032c960a82e66a4ba50eb5276273fd). Its [README at that commit](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/README.md) credits [Geoffrey Irving's AKS formalization](https://github.com/girving/aks) and [Mathlib](https://github.com/leanprover-community/mathlib4). The upstream work and contributors retain credit for their code.

## What is inherited

| Local files | Origin at the pinned commit | Role |
|---|---|---|
| [`AKS/`](AKS/), 20 Lean files | [`upper-bound/best/AKS/`](https://github.com/VarunVejalla/sorting-network/tree/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/best/AKS) | Comparator and depth definitions, the minimum-depth interface, bitonic and zero-one results, and auxiliary counting and probability lemmas. |
| [`Spec.lean`](review/UpperBoundContrib/Spec.lean), [`FromCertificate.lean`](review/UpperBoundContrib/FromCertificate.lean), [`Axioms.lean`](review/UpperBoundContrib/Axioms.lean) | [`upper-bound/contributions/UpperBoundContrib/`](https://github.com/VarunVejalla/sorting-network/tree/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/contributions/UpperBoundContrib) | The upstream specification, certificate adapter and axiom checks. These are separate from the main library. |
| [`AKS/LICENSE`](AKS/LICENSE) | [`LICENSE`](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/LICENSE) | Complete Apache License, Version 2.0, for the upstream material. |

These files are copied without modification. The upstream license is preserved for them; this notice does not assign a license to the other material in this repository.

## What this project adds

The [pinned upper-bound package](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/best/README.md) describes a coefficient of 789.75. This is a description of that revision, not a claim about the latest upstream result. The library here uses the same notion of minimum depth but does not import that final bound as an assumption.

- [`AKS701/`](AKS701/) contains the local proof development, including the earlier estimates used in the proof, joint two-child counting, separate endpoint inequalities, the packet schedule, the network construction and the 16 final pairs of bounds.
- [`Candidate.lean`](review/UpperBoundContrib/Candidate.lean) and [`review/Audit.lean`](review/Audit.lean) are local. They instantiate the upstream statements for both the minimum and existence of networks. This is not an upstream submission or endorsement.
- The [construction guide](Sorting-networks-separated-compression.md) explains the mathematical antecedents and the difference between size and depth. [`research/`](research/) and [`review/`](review/) contain arithmetic checks, scripts and supplementary proofs, with the upstream exceptions listed above.

## How to compare the files

Use a local clone of the upstream repository containing the pinned commit. The comparison reads Git objects, so its working tree need not be checked out at that revision.

```bash
bash review/compare_imports.sh /path/to/sorting-network
```

The [comparison record](logs/face-blobs.log) lists the files. A separate [upstream manifest check](docs/VERIFICATION.md#provenance-and-known-discrepancy) fails for one script that is neither imported nor executed here. The checks are distinct.

The initial import used the Lean sources in `AKS-TwoStep-Lean-verification-and-proof-guide.zip` (SHA-256 `e3a939760230d1ada5e09fe2df63f27615ab562862dad3da8a442f44f34a0204`). The archive is not a dependency. [CITATION.cff](CITATION.cff) records the upstream reference and its revision.
