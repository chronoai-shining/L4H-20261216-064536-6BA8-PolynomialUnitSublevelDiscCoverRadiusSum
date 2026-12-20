# A radius-two centroid disk for monic polynomials

Let (p) be monic of degree (nge2) and (c) the mean of its roots counted with multiplicity. If every root is at distance at most (1+1/n) from (c), Lean proves that the unit sublevel set of (p) lies in the closed disk of radius two about (c). [Original problem](https://arxiv.org/pdf/1809.07200v2#page=75)

A more general criterion takes (t>0). If every root is within (2-t) of (c) and (t^{n-1}(2n-(n-1)t)ge1), the same disk covers the sublevel set. At a point outside the disk, all (n) root distances (d_i) exceed (t). Their sum exceeds (2n) by the triangle inequality and the defining property of the centroid. The product satisfies
[
 prod_i d_i ge t^{n-1}left(sum_i d_i-(n-1)tight).
]
The right side then exceeds one. Taking (t=1-1/n) and applying Bernoulli’s inequality gives (t^{n-1}ge1/n), which yields the (1+1/n) criterion.

The file `CentroidCover.lean` contains both statements and a definition of the root centroid. The arbitrary-root case of Erdős’s question remains open. Follow the build instructions in the cubic README to compile `RootCover.lean`, then run Lean on `CentroidCover.lean` with the same environment and trust level. The kernel reports `propext`, `Classical.choice` and `Quot.sound`. Codex using GPT-6 developed and checked the proof. Original additions are licensed under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
