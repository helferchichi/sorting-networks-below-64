# Reproducing the Lean verification

[Result and limits](../README.md) · [Construction](../Sorting-networks-separated-compression.md) · [Formal statements](../AKS701/FaceAudit.lean#L255-L325) · [Attribution](../NOTICE.md)

Run all commands from the repository root. The saved transcripts document the original source distribution. Only the build and Lean checks below verify proof terms on your own machine.

## Reading the proof

The package root `AKS701.lean` imports `AKS701.FaceAudit`. This target reaches 238 local library modules, including 20 upstream modules, the first 25 two-step modules and the 16 modules for the separate endpoint estimates. The directory name `AKS701` is historical.

- **Count and charge:** `TwoSwaps`, `TwoOrbit`, `TwoShare`, `TwoCanonical` and `TwoMass` charge the spreads of both children simultaneously. The representative used in the counting argument does not change the network input.
- **Prove decay:** `TwoLaw`, `TwoCharge`, `TwoPotential` and `FaceLaw` define the two-step potential and the test for per-layer contraction. `FaceDefs` through `FaceCover` discharge it, including the edges. `Law.Two.Sharp.Cert.Paid.interpolate` first eliminates the supporting multipliers at the endpoints, so the two endpoint proofs need not choose the same multiplier. `FaceData` has 31 band checks by `decide +kernel` covering 2,047 single and 1,246 paired certificate leaves. Python generates witnesses, not proofs.
- **Construct the layers:** `FaceClock`, `FacePacket` and `FaceLayers` implement the packet deadlines and the sorting argument. `Shuttle.network_power` gives the power-width result and `Shuttle.arbitrary` handles restriction without extra layers.
- **Price the construction:** `FacePrice` proves the log bounds. `FaceRate` proves the positive-slack results. `FaceBounds` proves the sixteen pairs, with `last_cell` covering the first partial radix block of every tail. `FaceEnvelope` bounds the width-dependent remainder.
- **Inspect the public theorem:** In `FaceAudit` look for `Table`, `all_rows` and `same_wiring` in the namespace `AKS701.Separated`. The file includes 36 guarded dependency reports. The checks at 64 and 63.9 in the guide can be matched to `tail_price_64`, `power_64`, `tail_price_63_9` and `power_63_9`.
- **Distinguish optional results:** In `review/`, `Shared` proves the obstruction for one common multiplier. `FaceLimit` and `FaceTight` analyze two different restricted proof methods. These are not lower bounds on sorting networks. `TwoGenerate` and `FaceGenerate` prove correctness and depth of an exhaustive generator. Neither the optional analyses nor the generator is an assumption of the main proof.

The other four Markdown guides describe earlier stages. The guide for each stage is retained because the checks compare the human table with that stage's formal statements. For the last stage, use `Sorting-networks-separated-compression.md`, not the earlier two-step guide.

## Reproducing the evidence

Checking saved transcripts requires Bash, awk, ordinary Unix utilities, a SHA-256 utility and Python 3.10 or later. The arithmetic scripts require only the Python standard library.

```sh
bash review/check_saved.sh
bash review/check_numbers.sh
```

The first command checks the manifest and compares saved reports with the requested declarations. It does not authenticate the archive or recheck proof terms. The second regenerates the four certificate data files for byte comparison and checks inequalities, rounded heights, the tables and their endpoints. The optional `--search` mode reproduces previously selected parameter witnesses. It is not a global optimality check. The Lean proof does not trust the search or the Python code.

### Build and replay

Use Bash, Git and [elan](https://github.com/leanprover/elan). The pinned version is Lean 4.29.0-rc4, commit `95583d74bd14ff8cc2b789347d15dfdad1259f97`. The [manifest](../lake-manifest.json) fixes [Mathlib](https://github.com/leanprover-community/mathlib4) at `294b7c26a7cac74c34b43ddace82c85ebff331b1` and pins its transitive dependencies. A first build needs network access to the dependencies. Do not run `lake update`.

The short path is `bash review/cache.sh` followed by `bash review/verify.sh`. The [cache script](../review/cache.sh) selects the imported Mathlib modules and their dependencies; `--list` prints the roots without making a network request. The [verification script](../review/verify.sh) checks the project inventory, builds the library and runs the live audits. The equivalent manual steps, with an additional full replay as the last command, are:

```sh
set -euo pipefail
export LEAN_NUM_THREADS=1
lean --version
bash review/cache.sh
lake build
lake --rehash --no-build build
lake env lean Verify.lean     | bash review/check_axioms.sh
lake env lean VerifyFine.lean | bash review/check_axioms.sh --fine
lake env lean VerifyTwo.lean  | bash review/check_axioms.sh --two
lake env lean VerifyFace.lean | bash review/check_axioms.sh --face
lake env lean -DautoImplicit=false review/FiniteBounds.lean
bash review/check.sh
lake env leanchecker --verbose --fresh AKS701.FaceAudit
```

Run the commands sequentially, especially on memory-constrained systems. The largest certificate and the fresh replay each require substantial memory. The four inspection files also work without the pipes if you wish to read the definitions and statements. With the pipes, use `pipefail` so an error on either side is reported.

- **Bounds by input size:** [`FiniteBounds.lean`](../review/FiniteBounds.lean) checks the [seven column budgets](../README.md#layer-counts-at-specific-widths) and their ratios using integer powers. For budget d and displayed ratio r/100, it checks n<sup>r−1</sup> &lt; 2<sup>100d</sup> ≤ n<sup>r</sup>. It also extends two inequalities from 1,000 inputs down to 985 and 949, retaining the upper cutoff in the latter case. The five guarded axiom reports run live in `review/verify.sh`; they are separate from the 238 library modules and the historical inspection logs.
- **Specification:** `review/check.sh` compiles the [pinned specification](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/contributions/UpperBoundContrib/Spec.lean), `FromCertificate`, the local `Candidate`, the upstream `Axioms` and our `review/Audit.lean`. It checks both the eventual pointwise bound on the canonical minimum (`BoundSpec`) and existence of comparator networks (`NetSpec`), including the direct network proof. This local check does not register an upstream submission.
- **Kernel replay:** [Lean's checker](https://github.com/leanprover/lean4/blob/v4.29.0-rc4/src/LeanChecker.lean) replays declarations in a fresh Lean environment. It uses Lean's own kernel. This is not verification by another proof assistant, a peer review or a clean build from source.
- **Targeted source rebuild:** After the main build, `bash review/recheck_face.sh` creates a temporary tree which can see only the 222 earlier project modules plus external dependencies. It recompiles all 16 final-stage sources and the package root. The corresponding earlier-stage script is `bash review/recheck_two.sh`. Neither script claims a fresh build of every external package.
- **Optional supplements:** `bash review/check_limit.sh` compiles and replays the six analyses over their imports. `bash review/check_generator.sh` compiles and replays the two generator modules, prints the actual layers at widths 1 through 4, and tests the printed lists on every Boolean input and every permutation at these widths. Those finite tests are not the sorting proof.

### Continuous verification

The [GitHub Actions workflow](../.github/workflows/verify.yml) runs on pushes to `main`, pull requests targeting `main` and manual dispatches. It checks saved evidence and arithmetic, builds the project from source over the pinned dependencies, runs the live declaration checks and compiles the supplementary proofs. The full fresh replay is an extra manual option. A green default run does not certify that optional step. This workflow is local to this repository, not the upstream project's CI.

### Updating the manifest

The manifest covers every tracked file except itself, including these instructions. After editing, stage the intended files and run the following in a clean working tree with no unstaged edits to the indexed files, using GNU tools:

```bash
set -euo pipefail
git ls-files -z -- . ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
bash review/check_saved.sh
git add SHA256SUMS
```

Checksums alone do not authenticate this commit or prove any theorem. If a proof changes, rerun the live checks and identify which commit any newly recorded logs describe.

## Saved transcripts

Read [`logs/face-*.log`](../logs/) for this stage. Logs with other prefixes document earlier stages, not the final module or the final coefficient. Saved paths and timestamps belong to the original runs and are not needed for reproduction.

| Logs in `logs/` | Evidence |
|---|---|
| `face-data-build.log`, `face-audit-build.log` | Successful compilation of the main data and public audit targets |
| `face-build.log`, `face-rehash.log` | Incremental root build and dependency consistency check with cached hashes disabled |
| `face-rebuild-concurrent.log`, `face-rebuild.log` | First targeted rebuild killed with status 137 during concurrent checks, then a separate run of the same source rebuild |
| `face-replay.log`, `face-logout-control.log` | Fresh-environment replay of `AKS701.FaceAudit` and separate shell-exit control |
| `face-review.log` | Local pointwise, network and explicit-bound checks |
| `verify-final.log`, `fine-verify.log`, `two-verify.log`, `face-verify.log` | 353, 118, 162 and 130 inspection reports, respectively |
| `face-numbers.log` | Independent arithmetic, comparison of guides and formal tables, and reproduction of previously selected schedules |
| `face-limit.log`, `face-generator.log` | Supplementary proofs and replays, with 30 and 6 axiom reports respectively |
| `face-blobs.log`, `two-strict.log` | Direct comparison with Git blobs and the separate upstream manifest failure |

The four inspection scripts request 763 distinct declarations. Four certificate equalities use only `propext` and the other 759 report `propext, Classical.choice, Quot.sound`. No `sorryAx` or additional axiom is accepted by the report checker. Warnings about tactic style and large exponents that were not expanded are different from proof errors.

The fresh Lean replay reported `Full replay exit: 0`. In this particular login shell the outer command runner returned 1 after the logged `exit 0`, when the shell ran its `clear_console -q` logout hook. The separate control transcript reproduces the same outer status with the shell builtin `true` and no Lean command. The check of the replay log refers to the Lean result, not the outer shell status. Neither run needs to be repeated in a login shell.

## Provenance and known discrepancy

The comparator model is from the [pinned sorting-network project](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/best/README.md). The upstream license is in `AKS/LICENSE`. With a separate Git repository containing commit `6ac53d34ba032c960a82e66a4ba50eb5276273fd`, run:

```sh
bash review/compare_imports.sh /path/to/sorting-network
```

This reads Git blobs, not the checkout contents. The twenty foundational Lean files, the three upstream review files (`Spec`, `FromCertificate` and `Axioms`) and the license matched byte for byte. `Candidate` and `review/Audit.lean` are local files.

The separate upstream [trusted-file manifest](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/upper-bound/TRUSTED.sha256) disagrees with the Git blob for [scripts/tickets](https://github.com/VarunVejalla/sorting-network/blob/6ac53d34ba032c960a82e66a4ba50eb5276273fd/scripts/tickets) at the pin. Its expected digest starts `21b1b317`; the blob's digest starts `a4471ac5`. The script is not imported or run by the Lean proofs. `bash review/compare_upstream.sh /path/to/clean-pinned-checkout` reproduces that separate failure. Do not read the direct comparison or the local specification checks as an upstream CI pass.

The repository intentionally omits `.lake`, compiled objects, dependency checkouts and local overrides. It makes no claim of optimality, priority, peer review or upstream acceptance.
