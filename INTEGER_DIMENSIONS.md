# Formal supplement for integer dimensions

**Abraham Brakha** · Source files and build log from 28 December 2026

The [main manuscript](Selberg_dimension2_Brakha.pdf) presents the argument in dimension two. The formal supplement records an extension for each integer $k\ge 2$. The claimed improvement may depend on $k$. There is no uniform lower bound on the improvement as $k$ grows in these statements.

## Statements

For each such $k$, [SelbergNK.selberg_N](lean/SelbergNK.lean) gives $c>0$ and $K_0$ such that for every $K\ge K_0$ and every admissible law $\mu$,

$$
\binom{K+k}{k}\mu(0)\le 1-c.
$$

Admissibility refers to the binomial moments of the harmonic product model at dimension $k$ up to weight $2K$. The proof uses the dimension-two result for $k=2$ and a separate argument for $k\ge3$.

In the notation of [CribleDef.lean](lean/CribleDef.lean), [CribleBK.theoreme_B_k](lean/TheoremeBK.lean) asserts that for every integer $k\ge2$ there exists $0<c(k)<1$ such that all constants strictly above $(1-c(k))k!e^{k\gamma}$ are admissible upper-sieve bounds at level two, and

$$
F_k(2)\le(1-c(k))\,k!e^{k\gamma}<k!e^{k\gamma}.
$$

The statement in terms of $\Gamma(k+1)$ is called `CribleBK.theoreme_B_k_Gamma`. The [reference bound](lean/SelbergAtteintK.lean) also gives the non-strict estimate without the correction. Identifying the exact optimum within the classical pure-square procedure in every dimension requires its own argument. The strict comparison with the displayed numerical threshold is the formal assertion.

## Checking the extension

The [64-module order](lean/order-k.txt) shares 39 files with the 47-module dimension-two build. Each shared file is present once. The general build uses 34 dimension-two modules, 16 further harmonic modules and 14 sieve modules. [The log](verification/lean-k-2026-12-28.txt) records the axiom lists. Its first two warnings refer to the same initial declarations described in the [verification record](verification/README.md).

The supplement supplies the formal sources, an account of the statements and their archived verification. An independent mathematical reading of the conventions and the proof is pending.
