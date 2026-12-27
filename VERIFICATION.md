# Verifying the cut and feedback bounds

Use [Lean v4.36.0](lean-toolchain) and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` as specified in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).

## Independent checks

Start with the four bounds of Theorems 1 and 2. In a clean checkout with Elan, run these
commands from the project root. On Linux the sandbox requires bubblewrap
and permission to create user namespaces. If a line starts with `bwrap:`, the
sandbox did not start and no checker read the proof. Lake then still
prints that each kernel `rejected the solution`. Fix the sandbox and run
the command again before you draw any conclusion.

### A. Compare the statements and replay their proofs

```sh
lake exe cache get
lake comparator --paranoid
```

[Challenge.lean](Challenge.lean) imports only Mathlib. It restates the
definitions, including the minimum over feedback sets. Its four intentional
`sorry` proofs mark the weighted and unit cut and feedback bounds. The
comparator matches these statements against the theorems in
[comparator.json](comparator.json) and checks their proofs and dependencies.
The four targets are `primary_weighted_cut` (27), `primary_weighted_feedback` (100),
`primary_majority_cut` (109) and `primary_unit_feedback` (200).
The challenge stays outside the default build.

### B. Check the default build with Lean 4.36.0

```sh
lake build --wfail
lake test
lake check
```

[Verify.lean](Verify.lean) checks axiom dependencies for every declaration
in all 55 library modules at build time. It rejects unused project axioms too. Only `propext`, `Quot.sound` and
`Classical.choice` are allowed. It visits private declarations and
every public declaration. The 20 [clients](scripts/Checks) compile separately.
[scripts/check.sh](scripts/check.sh) runs the first two commands.

`lake check` replays the default export in Lean's kernel, including imported
Lean and Mathlib declarations. Its exporter can omit a private declaration
that no public declaration uses. Its axiom check can miss an unused axiom.
Lean itself declares `sorryAx`, unused in this export.

### C. Replay the same export with the Lean 4.37.1 checkers

```sh
elan toolchain install leanprover/lean4:v4.37.1
lake env leanexport DigraphCycleBound DigraphCycleBound.Headline Verify > whole.jsonl &&
  elan run leanprover/lean4:v4.37.1 lake check --paranoid --from-export whole.jsonl
```

Generate the file from the commit you are checking. Lake runs these five
checkers and Lean's default kernel on the supplied file. They cannot
establish which checkout produced it.
The project builds and exports with 4.36.0 throughout. The newer version
is used only for replay because 4.36.0's nanoda exhausted 24 GiB on this
export. The version in 4.37.1 fixes [nanoda issue 44](https://github.com/ammkrn/nanoda_lib/issues/44).

### Trial measurements

These are direct trials on an x86-64 Ubuntu 24.04 virtual server limited
to four CPUs. They measure individual steps without the sandbox. Peak memory is maximum process RSS for A and the export, and the service peak for C.
They do not establish a verdict for the commands above.

| Step | Export bytes | Seconds | Peak memory |
| --- | ---: | ---: | ---: |
| A, export the four solution proofs | 81,266,551 | 10.3 | 1.89 GiB |
| A, replay those proofs with five checkers in sequence | 81,266,551 | 88.8 | 0.39 GiB |
| B and C, export the default build | 1,372,876,565 | 164.1 | 3.23 GiB |
| C, leanchecker-paranoid | 1,372,876,565 | 476.1 | 2.27 GiB |
| C, lean4lean | 1,372,876,565 | 562.2 | 1.93 GiB |
| C, con-leche | 1,372,876,565 | 83.2 | 1.76 GiB |
| C, con-ron | 1,372,876,565 | 63.6 | 1.17 GiB |
| C, nanoda | 1,372,876,565 | 110.7 | 1.47 GiB |
| C, Lean default kernel | 1,372,876,565 | 390.9 | 1.88 GiB |

## What the statements count

The [root](DigraphCycleBound.lean) publicly imports `Headline`, `Interpolation`, `CutInterval`, `OppositeSign` and Mathlib's `Combinatorics.Digraph.Basic`. Use the prefix `DigraphCycleBound.` for library modules and `CycleBound.Graph` for the graph declarations below.

* [Geometry](DigraphCycleBound/Geometry.lean) defines an asymmetric edge relation with no directed triangle on an arbitrary vertex type. The root's `ofDigraph` preserves `G.Adj` definitionally. [Digraph](scripts/Checks/Digraph.lean) applies `primary_majority_cut_of_digraph` to a directed path and checks which block supplies arc tails. The root also exports `primary_feedback_of_digraph` for a single deletion set satisfying both cardinality bounds.
* For a proper ordered cut $(L,T)$, `edges T L` counts backward arcs and `missing T L` counts crossing holes once. On $S\times S$, `gamma` divides the ordered missing count by two. The weighted analogues are `prodEdges`, `prodHoles` and `weightedGamma`. Each ordered hole $ij$ contributes $z_i^2z_j$ to `holeMoment`, hence $H=2\gamma$ at unit masses.
* [Foundation](DigraphCycleBound/Foundation.lean) requires the deleted pairs to be arcs and the positive transitive closure of the remainder to be irreflexive. The declarations `minimum` and `weighted_minimum` give attaining sets. Weights need be nonnegative only on $S$. A proper cut requires two nonempty blocks, even when a block has zero mass.

## Following the proofs

The [paper](paper/digraph-cycle-bound.pdf) gives the mathematical argument. These modules connect the individual steps to the statements.

| Question | Source and declarations |
| --- | --- |
| How do paths enter the cost? | [Proof.PathLedger](DigraphCycleBound/Proof/PathLedger.lean), [Proof.PivotResiduals](DigraphCycleBound/Proof/PivotResiduals.lean) and [Proof.OuterAccounting](DigraphCycleBound/Proof/OuterAccounting.lean) collect the path terms, diagonal and triple residuals. |
| What controls two simultaneous hits? | [Proof.FlankSpread](DigraphCycleBound/Proof/FlankSpread.lean) and [Proof.FlankConcentration](DigraphCycleBound/Proof/FlankConcentration.lean) supply the overlap and concentration bounds. [ConcentrationWitness](DigraphCycleBound/ConcentrationWitness.lean) proves sharpness of $3/2$. The transferred rows use only 11 and the plain row only the sum bound. |
| Where are the constants used? | [Scalar](DigraphCycleBound/Scalar.lean), [ArcCertificate](DigraphCycleBound/ArcCertificate.lean) and [IndependentCertificate](DigraphCycleBound/IndependentCertificate.lean) give the parameters and inequalities. [FlankEstimate](DigraphCycleBound/FlankEstimate.lean) supplies `outer_estimate` at `.primary`, `.comparison` and `.plain`. |
| What changes when the pivot stays separate? | [Proof.WeightedPivot](DigraphCycleBound/Proof/WeightedPivot.lean) gives `scaled_cut_of_outer` and `scaled_split_of_outer`. [Proof.WeightedRecursion](DigraphCycleBound/Proof/WeightedRecursion.lean) uses the estimate on **every subset** for `ranks_of_outer` and `feedback_of_outer`. [Headline](DigraphCycleBound/Headline.lean) gives both weighted statements and their unit versions. For Proposition 4 at $10000/14207$, use `plain_weighted_cut` and `plain_weighted_feedback`. |
| How does 27 become 109? | [OppositeSign](DigraphCycleBound/OppositeSign.lean) gives `primary_opposite_cut` (107) and `plain_opposite_cut` (6182). [MajorityCertificate](DigraphCycleBound/MajorityCertificate.lean), [MajorityMoments](DigraphCycleBound/MajorityMoments.lean) and [MajorityCut](DigraphCycleBound/MajorityCut.lean) give joint rounding and `primary_majority_cut` (109). |
| Which interpolation is used? | For feedback [Interpolation](DigraphCycleBound/Interpolation.lean) applies [Proof.SlopeOne](DigraphCycleBound/Proof/SlopeOne.lean) with independent fair choices and interpolates the same minimum. For cuts [Proof.SharedSlope](DigraphCycleBound/Proof/SharedSlope.lean) holds the main law fixed. [CutInterval](DigraphCycleBound/CutInterval.lean) selects after interpolation. |
| Which coefficients are optimal? | `weighted_feedback_sharp` gives the greatest product coefficient $2t-1$ on $H$ for $173/246\le t\le1$. The unit result `unit_feedback_at` attains the ceiling $4t-2$ in `feedback_correction_le`. Both ceilings use the unit four-cycle across orders. [OrderedCycles](DigraphCycleBound/OrderedCycles.lean) gives the separate fixed-order cut limit `OrderedCycles.binary_ceiling` for $1/2\le t\le1$. |

### Bounds at 83/118

In [FlankEstimate](DigraphCycleBound/FlankEstimate.lean), `cut_finite` gives 13 for a binary cut. In [OppositeSign](DigraphCycleBound/OppositeSign.lean), `opposite_cut` gives $83-70(61757/136662)\gt 51$. The statement `majority_cut` gives 53. All require $n\ge2$. The statement `singleton_split` also takes that order hypothesis. It counts all incident holes across **three** blocks, including the middle singleton. Its two outer blocks may be empty.

For minimum deletion, `feedback_singleton` gives $118n\beta+96\gamma\le83n\gamma$ and `feedback_finite` gives the weaker numerator 13. Both hold at every order. With product prices, `weighted_feedback_at` at this slope gives $118W\beta_z+48H\le83W\gamma_z$ as well as the uniform estimate. The cut and feedback statements need no common partition.

### Majority cuts at real slopes

Import `DigraphCycleBound.MajorityInterval`. For $n\ge2$ each [statement](DigraphCycleBound/MajorityInterval.lean) gives a proper cut with $e\le tu-c(t)\gamma/n$. The cut can vary with the slope.

| Declaration | Closed interval | $c(t)$ | Left value | Right value |
| --- | --- | --- | --- | --- |
| `primary_majority_cut_at` | $[173/246,1]$ | $(1423t-839)/365$ | $109/246$ | $8/5$ |
| `comparison_majority_cut_at` | $[83/118,1]$ | $(97t-57)/25$ | $53/118$ | $8/5$ |
| `primary_majority_cut_at_unit` | $[173/246,1]$ | $(137t-64)/73$ | $109/246$ | $1$ |
| `comparison_majority_cut_at_unit` | $[83/118,1]$ | $(13t-6)/7$ | $53/118$ | $1$ |

[MajorityEndpoint](DigraphCycleBound/Proof/MajorityEndpoint.lean) and [MajorityPairs](DigraphCycleBound/Proof/MajorityPairs.lean) bound the minority through separated pairs. [MajorityAccounting](DigraphCycleBound/Proof/MajorityAccounting.lean) supplies `Placement.unit_balance`. [MajorityRounding](DigraphCycleBound/Proof/MajorityRounding.lean) proves `Placement.unit_aggregate` and `Placement.joint_cut` with a single sample, sign and rounding. Then `Placement.interval_cut` uses closedness and rational density. The last two rows follow by `saving_mono`. The [client](scripts/Checks/MajorityInterval.lean) checks the endpoints, an irrational slope, both plans, orientation and small orders.

### One-arc triples and the deterministic endpoint

Import [`DigraphCycleBound.OneArc`](DigraphCycleBound/OneArc.lean). The quantity `oneArcMass` is $J$, the sum of $z_i z_j z_k$ over triples with exactly one arc. Each appears once in isolated vertex, tail, head order. The declaration `slope_one_identity` gives the exact sum of pivot costs even for signed masses. The bounds below require nonnegative masses on $S$.

* `slope_one_cut` gives $We_z+H+J\le Wu_z$ for some proper cut when $n\ge2$. At every order `slope_one_feedback` gives $W\beta_z+H+J\le W\gamma_z$. The unit versions `slope_one_unit_cut` and `slope_one_unit_feedback` have $W=n$ and $H=2\gamma$. The divided cut `slope_one_unit_cut_of_le` allows any coefficient at most two on $\gamma/n$ after dropping $J$.
* `weighted_feedback_at_oneArc` gives $W\beta_z+(2t-1)H+((246t-173)/73)J\le tW\gamma_z$ throughout $[173/246,1]$.
* Import [`DigraphCycleBound.OneArcSharpness`](DigraphCycleBound/OneArcSharpness.lean) for the **cut** test `OneArc.Bound a b` on natural vertices with correction $aH+bJ$. The four-cycle gives $a\le1$ by `slope_one_moment_le`. At $a=1$ the greatest possible $b$ is one by `slope_one_cut_sharp` and the five-cycle. There is no optimality assertion here for $J$ in feedback. The [client](scripts/Checks/OneArc.lean) tests these limits, zero masses and the triple with $J=30$ and $H=100$.

### Further imports

* [Equality](DigraphCycleBound/Equality.lean) gives `tight_feedback_iff` for the three rational rows. Equality in the finite feedback inequality holds exactly at zero hole price or when the positive support is a directed four-cycle of equal masses. The interval theorem `weighted_feedback_equality_at` gives the same alternatives for $173/246\le t\lt1$. At $t=1$ the positive support may also consist of one missing pair or a four-cycle with equal opposite masses. [TwoCycles](DigraphCycleBound/TwoCycles.lean) separates equality of the split from equality of the minimum.
* For $n\ge2$, [BetaRecursion](DigraphCycleBound/BetaRecursion.lean) gives `beta_cut_minimum` over **all** proper cuts. [MatchingHoles](DigraphCycleBound/MatchingHoles.lean) proves `MatchingHoles.feedback`, `MatchingHoles.joint_cut` and `MatchingHoles.primary_cut`. With at most one missing neighbor per vertex, one cut for $n\ge2$ achieves the ceiling throughout $[1/2,1]$ and pays the child deficits. At the main slope this includes numerator 200. For product prices, `MatchingHoles.weighted_feedback` gives the half bound at every order and `MatchingHoles.weighted_joint_cut` gives one cut for all slopes in the interval with the child inequality. The joins give `OrderedCycles.joint_sharp` and `OrderedCycles.matching_ceiling`.
* [Obstruction](DigraphCycleBound/Obstruction.lean) rules out fixed shared hit and miss laws under the pointwise residual tests without transfer. [Tuning](DigraphCycleBound/Tuning.lean) gives `CycleBound.Tuning.floors`. The stronger floor requires **both** one-arc tests. These results leave other couplings and cancellation between triples open.
* [Peng and Wu](https://doi.org/10.5281/zenodo.25034156) prove the displayed sum in Section 4, p. 7, in their proof of Theorem 1. Their Section 2 mixture gives a finite law because there are only finitely many pairs $(L_i,T_i)$. In [PengWu](DigraphCycleBound/PengWu.lean), `PengWu.binary` uses `Summed` and `PengWu.feedback` uses `Summed` and `Uniform`. The module supplies `uniform`, `feedback_of_summed`, `binary_unconditional` and `feedback_unconditional` in that namespace. [PengWuSum](DigraphCycleBound/PengWuSum.lean) gives `PengWu.summed` using one rounded outcome per pivot. The unconditional interval statements are independent of this proof.

## Input digest

The SHA-256 of the ordered GNU `sha256sum` lines for the 82 inputs is

```text
ec3adae7da250e0e91b63009537abc67fe64f2f2a03643642b756daf37374849
```

Use the project root, LF line endings and a clean source tree. The order is the three configuration files, the root, the remaining 54 library sources sorted by path, `Verify.lean`, the 20 clients sorted by path, the check script, the challenge and the comparator configuration. Documentation, the paper, repository metadata and the workflow are outside the digest.

```sh
export LC_ALL=C
{
  sha256sum lean-toolchain lakefile.toml lake-manifest.json DigraphCycleBound.lean
  find DigraphCycleBound -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum
  sha256sum Verify.lean scripts/Checks/*.lean scripts/check.sh Challenge.lean comparator.json
} | sha256sum
```

## Building the paper

With Tectonic 0.17.0 and its TeX packages cached locally, run from the project root

```sh
mkdir -p paper-output
SOURCE_DATE_EPOCH=1798243200 TZ=UTC tectonic --only-cached --outdir paper-output paper/digraph-cycle-bound.tex
```

The output path is `paper-output/digraph-cycle-bound.pdf`.
