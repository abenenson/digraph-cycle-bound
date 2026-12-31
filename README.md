# Cuts and feedback arcs in 3-free oriented graphs

[![Lean CI](https://github.com/abenenson/digraph-cycle-bound/actions/workflows/lean.yml/badge.svg)](https://github.com/abenenson/digraph-cycle-bound/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/digraph-cycle-bound)](https://github.com/abenenson/digraph-cycle-bound/releases/latest)

**Every finite oriented graph without directed triangles has a feedback arc set of size at most $173\gamma/246$, where $\gamma$ counts missing pairs.**

Adam Benenson · [Paper (PDF)](paper/digraph-cycle-bound.pdf) · [TeX source](paper/digraph-cycle-bound.tex) · [Paper on Zenodo](https://doi.org/10.5281/zenodo.25677349) · [Verification and PDF build](VERIFICATION.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)

Write $\beta$ for the fewest arcs we must delete to break every directed cycle. [Chudnovsky, Seymour and Sullivan](https://web.math.princeton.edu/~pds/papers/triangles/paper.pdf) conjectured $\beta\le\gamma/2$. We lower [Peng and Wu's](https://doi.org/10.5281/zenodo.25034156) uniform coefficient from $(2+\sqrt{22})/9\approx0.7434$ to **$173/246\approx0.7033$**. The half bound remains open in general.

**Later work.** [James Kurz](https://doi.org/10.5281/zenodo.25776686) gives the stronger coefficients $2/3$, for feedback arc sets and for a single cut, and $16/25$, for feedback arc sets. [Shize Ren](https://doi.org/10.5281/zenodo.25836530) answers a question in Section 7.3 of the paper and proves $7/10$, for feedback arc sets and for a single cut.

* **Feedback at every order** satisfies $246\beta\le173\gamma$ and $246n\beta+200\gamma\le173n\gamma$. The numerator 200 is optimal across orders.
* **On at least two vertices**, some proper ordered cut satisfies $246ne+109\gamma\le173nu$. This lowers the upper bound on the first-cut constant, the least $c$ such that some proper cut always has $e\le cu$, to $173/246$, below both the stated upper bound $20000/23213$ of [Peng and Wu, Theorem 1.3](https://doi.org/10.5281/zenodo.25075094) and the bound $(2+\sqrt{22})/9$ implied by their pivot sum. The largest universal cut numerator lies in $[109,200]$.

Here $n$ is the size of the induced set $S$. A proper cut $(L,T)$ partitions it into two nonempty parts, with $L$ first. Count arcs **from $T$ to $L$** in $e$ and crossing missing pairs in $u$, once each. A missing pair, or hole, consists of two distinct vertices with neither arc. The graph has no loops or opposite arcs. Transitive triangles are allowed.

Cut $0\to1\to2\to3\to0$ after the first two vertices. The arc $3\to0$ goes backwards and both diagonals cross. Isolating 0 also costs one arc but separates only one hole. Deleting one arc is optimal, and $246\cdot4+200\cdot2=173\cdot4\cdot2$. With positive hole count this is the only unit equality case for the main finite feedback bound.

## Using the library

Use [Lean v4.36.0](lean-toolchain) with the [pinned Mathlib revision](lakefile.toml). For a sibling checkout add this dependency to the consuming project's `lakefile.toml`.

```toml
[[require]]
name = "digraph-cycle-bound"
path = "../digraph-cycle-bound"
```

To use v1.0.0 from Git, add this dependency instead.

```toml
[[require]]
name = "digraph-cycle-bound"
git = "https://github.com/abenenson/digraph-cycle-bound.git"
rev = "v1.0.0"
```

Run `lake update digraph-cycle-bound` in the consuming project. Start with

```lean
import DigraphCycleBound
open CycleBound

#check Graph.primary_majority_cut_of_digraph
#check Graph.primary_feedback_of_digraph
variable {V : Type*} (D : CycleBound.Graph V) (S : Finset V)
#check D.primary_majority_cut S
```

For a Mathlib `Digraph`, supply asymmetry of `G.Adj` and exclusion of a closing arc on each directed two-step path. At every order `Graph.primary_feedback_of_digraph` gives a subset $F$ of the induced arcs on $S$ whose removal leaves no positive-length closed walk. The same set satisfies $246\lvert F\rvert\le173\gamma$ and $246n\lvert F\rvert+200\gamma\le173n\gamma$. For a proper cut use `Graph.primary_majority_cut_of_digraph G asym noTri S hn` with `hn` proving $2\le n$. For the remaining statements use `Graph.ofDigraph G asym noTri`, which preserves adjacency by definition. [Worked example](scripts/Checks/Digraph.lean)

| Root declaration in `CycleBound.Graph` | Result |
| --- | --- |
| [`primary_majority_cut`](DigraphCycleBound/MajorityCut.lean) | Unit cut with numerator 109 |
| [`primary_unit_feedback`](DigraphCycleBound/Headline.lean) | Uniform and finite unit feedback, numerator 200 |
| [`primary_feedback_of_digraph`](DigraphCycleBound.lean) | Mathlib `Digraph`, explicit feedback arc set with both deletion bounds |
| [`primary_weighted_cut`, `primary_unit_cut`](DigraphCycleBound/Headline.lean) | Theorem 2 (3). Product cut and its unit specialization, numerator 27. See [WeightedPivot](DigraphCycleBound/Proof/WeightedPivot.lean). |
| [`primary_weighted_feedback`](DigraphCycleBound/Headline.lean) | Theorem 2 (4). Uniform and finite feedback with product prices. See [WeightedRecursion](DigraphCycleBound/Proof/WeightedRecursion.lean). |
| [`plain_weighted_cut`](DigraphCycleBound/Headline.lean) | Proposition 4 at $10000/14207$, proper product cut with numerator 1586 |
| [`plain_weighted_feedback`](DigraphCycleBound/Headline.lean) | Proposition 4 at $10000/14207$, product feedback with numerator 5793 |
| [`weighted_feedback_at`, `unit_feedback_at`, `feedback_rate_at`](DigraphCycleBound/Interpolation.lean) | Feedback throughout the interval, including the divided unit rate for $n\ge2$ |
| [`weighted_cut_at`, `unit_cut_at`](DigraphCycleBound/CutInterval.lean) | A proper cut at the requested slope |

## Product prices and sharp feedback corrections

Give vertex $i$ real mass $z_i\ge0$ on $S$ and each pair price $z_i z_j$. Subscripts $z$ denote total prices, with $\beta_z$ the minimum price of an actual feedback arc set. Even zero-price arcs must be deleted if needed to destroy cycles. Write

$$
W=\sum_{i\in S} z_i,\qquad H=\sum_{\lbrace i,j\rbrace\ \mathrm{hole}}z_i z_j(z_i+z_j).
$$

For each $173/246\le t\le1$ the following hold. Cuts require $n\ge2$ and may depend on $t$. Feedback holds at every order, including zero total mass.

| Prices | Some proper cut | Feedback |
| --- | --- | --- |
| Product | $2W e_z+(3t-2)H\le2tW u_z$ | $\beta_z\le t\gamma_z$ and $W\beta_z+(2t-1)H\le tW\gamma_z$ |
| Unit | $ne+(3t-2)\gamma\le tnu$ | $\beta\le t\gamma$ and $n\beta+(4t-2)\gamma\le tn\gamma$ |

The unit four-cycle forces both feedback corrections at each slope. At the main slope the product bounds give $492We_z+27H\le346Wu_z$ and $246W\beta_z+100H\le173W\gamma_z$. Unit masses give $H=2\gamma$ and $W=n$. The stronger cut with 109 uses unit prices throughout.

**Equality in the finite feedback bound.** Import [`DigraphCycleBound.Equality`](DigraphCycleBound/Equality.lean) and use `weighted_feedback_equality_at`. Zero hole price always gives equality. Otherwise keep only vertices of positive mass. For $173/246\le t\lt1$ equality holds exactly for a directed four-cycle with all four masses equal. At $t=1$ the support may instead be a single missing pair, and on a directed four-cycle only opposite masses need agree.

## Stronger cuts and a triple correction

Use these additional imports for the refinements below. The declarations are in `CycleBound.Graph`.

```lean
import DigraphCycleBound.MajorityInterval
import DigraphCycleBound.OneArcSharpness
```

For unit prices and $n\ge2$, choose a row and a real slope in its interval. Some proper cut has $e\le tu-c(t)\gamma/n$. Each row uses the same placement law throughout its interval and selects a cut after fixing $t$.

| Interval | $c(t)$ ending at $8/5$ | Weaker line ending at $1$ |
| --- | --- | --- |
| $[173/246,1]$ | $(1423t-839)/365$ | $(137t-64)/73$ |
| $[83/118,1]$ | $(97t-57)/25$ | $(13t-6)/7$ |

The two columns agree at the left endpoint of each row, giving $109/246$ and $53/118$ respectively. See [`primary_majority_cut_at` and `comparison_majority_cut_at`](DigraphCycleBound/MajorityInterval.lean) and their `_unit` corollaries.

At slope one a deterministic placement gives more. Sum $z_i z_j z_k$ once per triple with exactly one arc to get $J$. For $n\ge2$ some proper cut has $We_z+H+J\le Wu_z$. At every order $W\beta_z+H+J\le W\gamma_z$. At unit prices the corrections are $2\gamma+J$ in each inequality. For $173/246\le t\le1$, [`weighted_feedback_at_oneArc`](DigraphCycleBound/OneArc.lean) gives

$$
W\beta_z+(2t-1)H+\frac{246t-173}{73}J\le tW\gamma_z.
$$

For **cuts**, the four-cycle forces the coefficient of $H$ to be at most one. With that coefficient fixed at one, the [five-cycle](DigraphCycleBound/OneArcSharpness.lean) forces the coefficient of $J$ to be at most one. Its optimal cut has $u-e=3$ while deleting one arc breaks the cycle. The example leaves slack for feedback.

## Where the gain comes from

Force the in-neighbors of a pivot left and its out-neighbors right. Sample one path through the pivot with missing ends, proportionally to the product of the endpoint masses. Every nonneighbor tests the same sample for a reverse path through itself. A dummy misses all tests at zero sample mass. A shared sign shifts the probabilities in opposite directions for hits and misses. This gives $10000/14207$ before transferring path contributions between opposite pivots and squaring the resulting sums.

Without transfer, Proposition 4 gives $28414We_z+1586H\le20000Wu_z$ for some proper cut when $n\ge2$. At every order it gives $14207\beta_z\le10000\gamma_z$ and $14207W\beta_z+5793H\le10000W\gamma_z$. With unit masses the fair cut has numerator 1586 and feedback has numerator 11586. The sign bias improves the cut separately.

For the scalar inequalities on triples, see [ArcCertificate](DigraphCycleBound/ArcCertificate.lean) and [IndependentCertificate](DigraphCycleBound/IndependentCertificate.lean). [PivotResiduals](DigraphCycleBound/Proof/PivotResiduals.lean) splits the graph cases in `pivot_nonpos`. At $83/118$ the public bounds use the common weighted estimate described in the paper. [Transfer](DigraphCycleBound/Transfer.lean) and [Triples](DigraphCycleBound/Triples.lean) belong to a separate rational calculation with other constants. No public cut or feedback bound depends on it.

For feedback keep the pivot in its own middle block. For a unit cut, [coupling it to the sign](DigraphCycleBound/OppositeSign.lean) gives 6182 at $10000/14207$ and 107 at $173/246$. [Putting it opposite the majority](DigraphCycleBound/MajorityCut.lean) gives 109 at $173/246$ and 53 at $83/118$. For fixed counts, the allowance for $e$ at $83/118$ minus that at $173/246$ is $(u-44\gamma/n)/7257$. Either sign is possible, and the cuts may differ.

[Peng and Wu](https://doi.org/10.5281/zenodo.25034156) prove and display the summed pivot inequality in Section 4, p. 7, in the proof of Theorem 1. Their Section 2 mixture of independent choices and a common threshold induces a finite law because there are finitely many possible partitions. Their sum already gives finite corrections at their slope. [PengWu](DigraphCycleBound/PengWu.lean) records the deductions and the unconditional interval specializations. [PengWuSum](DigraphCycleBound/PengWuSum.lean) proves the sum independently with one rounded outcome per pivot.

[Peng and Wu's counterexample](https://doi.org/10.5281/zenodo.25075094) separates the two problems. With 81 holes, 30 deletions suffice, yet the best cut has ratio $36/71$. When each vertex misses at most one other vertex, import [`DigraphCycleBound.MatchingHoles`](DigraphCycleBound/MatchingHoles.lean). Two-coloring the vertices so that each missing pair has different colors gives two cliques, so $\beta\le\gamma/2$ follows from [Chudnovsky, Seymour and Sullivan, Theorem 3.1](https://web.math.princeton.edu/~pds/papers/triangles/paper.pdf). For $n\ge2$ **one cut** achieves $ne+(4t-2)\gamma\le tnu$ for every $1/2\le t\le1$ and satisfies the child inequality in Section 7.2, as Appendix E proves. This gives 200 at the main slope on this class. [Ordered joins of four-cycles](DigraphCycleBound/OrderedCycles.lean) force the ceiling separately at every order $4m$, $m\ge1$.

For matching holes with product prices, [`MatchingHoles.weighted_feedback`](DigraphCycleBound/MatchingHoles.lean) gives $\beta_z\le\gamma_z/2$ at every order. For $n\ge2$, `MatchingHoles.weighted_joint_cut` gives **one proper cut** for the chosen masses with $We_z+(2t-1)H\le tWu_z$ simultaneously for $1/2\le t\le1$. That cut also satisfies

$$
e_z-u_z/2\le(\gamma_z(L)/2-\beta_z(L))+(\gamma_z(T)/2-\beta_z(T)).
$$

The two child costs are attained minima. With unit masses the correction becomes $(4t-2)\gamma$.

## Verification

Run `lake build` with the pinned dependencies. It builds all 55 library modules and [Verify.lean](Verify.lean), which checks every declaration, including private ones, for dependencies on axioms beyond `propext`, `Quot.sound` and `Classical.choice`. Run `lake test` for the 20 [clients](scripts/Checks). The shell script is a convenience. The proof does not rely on it.

Start independent verification with `lake comparator --paranoid` for the four bounds of Theorems 1 and 2. Then run `lake check` with Lean 4.36.0. Use the [verification guide](VERIFICATION.md#independent-checks) to export the default build and replay it with all five Lean 4.37.1 checkers. This avoids a memory bug in the older nanoda. Linux requires bubblewrap and user namespaces.

The [digest of the 82 verification inputs](VERIFICATION.md#input-digest) is

```text
ec3adae7da250e0e91b63009537abc67fe64f2f2a03643642b756daf37374849
```

See the guide for the [proof modules](VERIFICATION.md#following-the-proofs), comparison bounds, examples and [paper build](VERIFICATION.md#building-the-paper).
