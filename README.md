# A proposed strict improvement on Selberg’s upper sieve at level two

**Abraham Brakha** · Manuscript of 28 December 2026, revised 29 December 2026 · Preprint for review

[Read the paper in French](Selberg_dimension2_Brakha.pdf) · [Markdown source](PREUVE_DIM2.md) · [Verification record](verification/README.md) · [Supplement for integer dimensions](INTEGER_DIMENSIONS.md)

Under the dimension and remainder hypotheses of §1, the 27-page paper proposes a strict improvement in dimension two,

$$
F_2(2) \le (1-c_2)\,2 e^{2\gamma} < 2 e^{2\gamma}, \qquad c_2>0.
$$

The gain is extremely small. The main point is that it survives refinement of the Poisson model. A separate Lean supplement treats each integer $k\ge2$ with a constant depending on $k$.

## What to check

- **Theorem A, §§2–9.** A correction to Selberg’s square on a finite Poisson grid gives a positive improvement independent of the mesh once the grid is sufficiently fine.
- **Theorem B, §10.** The transfer to divisibility data must keep the support below the allowed level and the remainder coefficients bounded independently of the sifting limit.
- **Baseline, Appendix A.** The comparison is with the pure quadratic sieve at the specified level. The treatment of the remainders matters.
- **Scope, §13.** The optimal value and extremal sets remain undetermined. [Maynard’s Question 7](https://doi.org/10.4171/ICM2022/206) asks for both optimal sieve functions and extremal sets. The paper rules out one candidate value under its hypotheses, subject to independent review.

## Earlier work and status

[Brady’s thesis](https://www.notzeb.com/phd-thesis.pdf), p. 9, already anticipates a possible improvement over Selberg at level two. [Brady’s note on Poisson imitators](https://www.notzeb.com/poisson-imitators.pdf), Theorem 5, describes a related transfer attributed to Selberg, with pointwise error assumptions. [Selberg’s 1950 discussion](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1950.1/ICM1950.1.ocr.pdf#page=294) concerns the factor eight for twin primes. Its historical interpretation depends on the assumptions. The comparison here concerns the convention in §1.

This is a proposed proof. The author describes substantial AI assistance in §16. The archived Lean logs list only the usual three axioms for the main proof declarations. The [verification record](verification/README.md) explains two admitted reference declarations, the finite coupling and the remaining questions for human review. The twin-prime corollary and parts of Appendix A are outside the formalization. No priority claim is made.

## Files and integrity

The paper is restricted to dimension two. The [supplement](INTEGER_DIMENSIONS.md) and its archived log are separate. No new Lean run was performed for this release. From the repository root, run the following command to verify file hashes, the original audit digests, the module orders and the recorded axiom lists.

~~~sh
bash verify-archive.sh
~~~

Appendix A.4 uses [a Python diagnostic](scripts/controle_JV.py). For Appendix A.5 the two files referred to under the older path are [FormeSelberg.lean](lean/FormeSelberg.lean) and [SelbergAtteint.lean](lean/SelbergAtteint.lean).
