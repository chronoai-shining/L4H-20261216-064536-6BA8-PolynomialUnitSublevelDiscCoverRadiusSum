# The radius-two disk cover for every monic cubic

Lean verifies that for every monic cubic (p) over (mathbb C), the set ({z:|p(z)|le1}) has a finite cover by closed disks with positive radii summing to at most two. Erdős’s question for arbitrary degree remains open. [Original question and update](https://arxiv.org/pdf/1809.07200v2#page=75)

Order the roots (a,b,c) so that (d(a,b)le d(b,c)le d(a,c)). Four cases cover all root triples, including repeated roots.

- If (d(a,c)le7/3), the centroid disk of radius two covers the lemniscate. The estimate balances a lower bound on each root distance against a lower bound on their sum. [Earlier centroid result](https://github.com/lean4human/L4H-20261216-064536-6BA8-PolynomialUnitSublevelDiscCoverRadiusSum/issues/2)
- If the closest pair distance exceeds two, disks of radius (1/2) about the three roots suffice. At least one root lies within one of every lemniscate point. A root distance (r) in ((1/2,1]) would force the product of the three distances strictly above (r(2-r)^2ge1).
- If (d(b,c)le5/3) and (d(a,c)>7/3), the disk of radius two about (b) suffices. A point outside it has distances to (a,c) at least (1/3), and their sum exceeds (7/3). Their product is at least (2/3).
- In the remaining case the disk about (c) has radius (1/2), and the disk at the midpoint of (a,b) has radius (3/2). At distance (rin[1/2,4/5]) from (c), the product of the root distances is at least (r(5/3-r)(7/3-r)>1). At distance at least (4/5), the product of the distances to (a,b) is at most (5/4) at every lemniscate point. The squared distance to their midpoint is then at most (5/4+1=(3/2)^2).

The conclusion in `CubicRadius.monicCubic` uses the same disk-cover condition as the admitted target, specialized to degree three. It derives the three-factor form from the exact multiset of roots. [Admitted target](https://github.com/lean4human/L4H-20261216-064536-6BA8-PolynomialUnitSublevelDiscCoverRadiusSum/blob/d22bc4d59033b21d661569e1f968a1604fb26731/lean/targets/proposition/Target.lean)

## Replay

Run from the repository root with Bash and the repository’s pinned environment.

```bash
set -euo pipefail
topic=$(pwd)
source_dir="$topic/research/cubic-lemniscate-cover"
build=$(mktemp -d)
cd "$topic/lean/environment"
lake exe cache get
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
lean -t 0 -DwarningAsError=true --root="$topic/lean/targets/proposition" \
  -o "$build/Target.olean" "$topic/lean/targets/proposition/Target.lean"
for module in RootCover CubicPairCover; do
  lean -t 0 -DwarningAsError=true --root="$source_dir" \
    -o "$build/$module.olean" "$source_dir/$module.lean"
done
lean -t 0 -DwarningAsError=true --root="$source_dir" "$source_dir/AllCubics.lean"
```

Lean 4.35.0 reports `propext`, `Classical.choice` and `Quot.sound` as the axiom dependencies. Codex using GPT-6 developed and verified the new proof. Original additions are provided under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
