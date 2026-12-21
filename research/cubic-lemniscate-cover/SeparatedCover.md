# The lemniscate cover for roots separated by two

Let $p$ be a monic complex polynomial of degree $n\ge 3$. Suppose all roots are simple and the distance between any two is at least two. The closed discs of radius $2^{-(n-2)}$ centered at the roots cover $\{z : |p(z)|\le 1\}$. Their total radius is $n/2^{n-2}$, which equals $3/2$ for $n=3$ and is at most one for $n\ge 4$. The arbitrary-root question asks for total radius at most two. [Hayman and Lingham, Problem 4.7](https://arxiv.org/pdf/1809.07200v2#page=75)

For a point of the sublevel set, let $t$ be the distance to a nearest root. Monicity gives the product of the $n$ root distances as $|p(z)|$, so $t\le 1$. If $t=1$, then all distances are one. Two points on a unit circle at distance at least two must be antipodal. There cannot be three such pairwise separated points, so $t<1$.

Write $m=n-1$. The other $m$ root distances are at least $2-t$. If $mt\le 1$, Bernoulli's inequality gives

$$
(2-t)^m=2^m(1-t/2)^m\ge 2^m(1-mt/2)\ge 2^{m-1}.
$$

Hence $t>2^{-(m-1)}$ would give a product greater than one. If $mt>1$, the same inequality gives

$$
t(2-t)^m\ge t(1+m(1-t))=1+(1-t)(mt-1)>1.
$$

Thus every point is within the stated radius. The argument includes root pairs at distance exactly two.

The formalization reuses the root factorization and basic unit-disc cover in `RootCover.lean`. Configure the pinned environment and compile `RootCover.lean` as described in the [replay instructions](README.md#replay). Then run the following command.

```bash
lean -t 0 -DwarningAsError=true --root="$source_dir" "$source_dir/SeparatedCover.lean"
```

Lean 4.35.0 checked `lemniscate_cover_separated_two` and `lemniscate_separated_total_bound` at trust level zero with Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both depend on `propext`, `Classical.choice` and `Quot.sound`. Codex using GPT-6 developed and checked the formalization. Original additions are offered under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
