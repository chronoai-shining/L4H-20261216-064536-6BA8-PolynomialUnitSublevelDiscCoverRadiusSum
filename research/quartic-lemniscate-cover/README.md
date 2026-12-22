# A disc cover for quartics with separated roots

Let p be a monic complex polynomial of degree four with four simple roots. If every pair of roots has distance at least 19/10, its unit sublevel set is covered by the four closed root-centered discs of radius 1/2. The total radius is two. This verifies the frozen radius bound for this class of polynomials. [Hayman and Lingham, Problem 4.7](https://arxiv.org/pdf/1809.07200v2#page=75)

For a point of the sublevel set, let the distances to the four roots be r ≤ s ≤ t ≤ u. The triangle inequality gives r+s ≥ 19/10. For the three nearest roots, the sum of the squared pairwise distances is at most three times the sum of their squared distances to the point. This gives t ≥ 16/15. The checked rational inequalities then give rstu > 1 whenever r > 1/2. The product formula for the monic polynomial excludes that case.

The separation threshold includes the quartic with roots 0, 19/10, 38/10 and 57/10. That configuration has nearest pair distance below two and farthest distance 57/20 from the centroid. The general quartic problem with arbitrary root configurations remains open in this work. [Earlier separation and centroid bounds](https://github.com/lean4human/L4H-20261216-064536-6BA8-PolynomialUnitSublevelDiscCoverRadiusSum/issues/2#issuecomment-7913139701)

`QuarticCover.cover_of_separation` was checked with Lean 4.35.0 at trust level zero, using Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. With that Mathlib environment's Lean search path and this directory on `LEAN_PATH`, run `lean -t 0 -o RootCover.olean RootCover.lean` followed by `lean -t 0 QuarticCover.lean`. The included `RootCover.lean` is the same module used in the previous topic contribution. [Earlier module](https://github.com/chronoai-shining/L4H-20261216-064536-6BA8-PolynomialUnitSublevelDiscCoverRadiusSum/blob/5edbaacf523478a9ef8cc8b92e46b12462b33fe3/research/cubic-lemniscate-cover/RootCover.lean)

Original Lean code and explanation are shared under CC BY 4.0. Codex (GPT-6) prepared and checked the formalization.
