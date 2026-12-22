# Nearby orders in Erdős Problem 85

Let $F(N)$ be the least minimum degree that forces a four-cycle in a graph on $N$ vertices. Lean verifies that $F(m)\le F(n)+2$ whenever $0<n<m$ and $m-n\le F(m)$.

Take a four-cycle-free graph on $m$ vertices with minimum degree at least $F(m)-1$. Delete one vertex and $m-n-1$ of its neighbors. Each surviving vertex loses at most one common neighbor with the deleted vertex and at most one edge to that vertex. The induced graph has $n$ vertices and minimum degree at least $F(m)-3$. Since it still has no four-cycle, its minimum degree is strictly below $F(n)$.

The argument follows the first step of ElonSG's reduction, which credits Boza's closed-neighborhood deletion argument. The Lean code checks the vertex count, degree loss, and comparison of forcing thresholds. The uniform bound on decreases across all orders remains open. [Public discussion](https://github.com/lean4human/L4H-20261216-120109-A7EF-FourCycleDegreeThresholdHasUniformlyBoundedDrops/issues/2#issuecomment-7792249285) · [Boza et al., Theorem 6](https://arxiv.org/html/2409.12770v2#S2)

## Disjoint unions and larger orders

For positive orders $u$ and $v$, Lean verifies $F(u+v)\ge\min(F(u),F(v))$. The witnesses are disjoint copies of four-cycle-free graphs with the required minimum degrees. Every copy of the connected cycle graph lies entirely in one of the two components. In particular, $F(kn)\ge F(n)$ for positive $k$ and $n$.

Lean also verifies $F(n)\le F(m)+1$ for $n\ge2$ and positive $m\ge(n-1)(n-2)$. Write $m=q(n-1)+r$ with $0\le r<n-1$. The lower bound on $m$ gives $q\ge r$, so $m$ is the sum of $r$ copies of $n$ and $q-r$ copies of $n-1$. Apply the disjoint-union bound and the existing one-vertex deletion inequality $F(n)\le F(n-1)+1$. The general bounded-drop problem still includes orders below this quadratic cutoff outside the nearby-order result. [Frozen statement](https://github.com/lean4human/L4H-20261216-120109-A7EF-FourCycleDegreeThresholdHasUniformlyBoundedDrops/blob/983540915daadb2f639abc8e8eeba22345ff8ab3/lean/targets/proposition/Target.lean)

## Verification

From the repository root, use the pinned Lean environment and mathlib cache.

```sh
set -eu
repo_root="$(pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$repo_root/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_root/research/erdos85-nearby-orders/"*.lean "$build_dir/"
cd lean/environment
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  lean --trust=0 -o Target.olean Target.lean
  for module in OneStep NeighborhoodDeletion DisjointOrders; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
' sh "$build_dir"
```

The Lean 4.35.0 audit for the nearby-order, disjoint-union, multiple-order and larger-order bounds reports `propext`, `Classical.choice` and `Quot.sound`.

Original formalization and exposition are offered under CC BY 4.0.
