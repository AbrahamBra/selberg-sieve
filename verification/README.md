# Verification record

## Revision history

The 27-page paper of 28 December 2026 has been revised with AI assistance. The revision is dated 29 December 2026. Page 1 qualifies the historical interpretation. Pages 20–21 credit Brady's earlier suggestion, distinguish his two texts and locate Maynard’s question in §3.1. Page 22 describes the two reference declarations and the scope of the build record. The mathematical arguments in the paper have not been revised. The Markdown text incorporates the same corrections.

| PDF | SHA-256 |
| --- | --- |
| 28 December, original outside this repository | `f35b0be2224ed99dbcd3331b8f26360dd502b64be25ad4a44101bbc0bad02aef` |
| 29 December, revision included here | `8af5407d1d3e913274cca7a2a1c28996497719ac244cc688342d7ebbdd4860c2` |

## Dimension two

The [historical log](lean-2026-12-28.txt) lists the first 47 modules in [dependency order](../lean/order.txt). The 47 corresponding source files match the archived audit digests, collected in [reference-47.sha256](reference-47.sha256). To compare those files with the historical checksums, run from the project root

```bash
sha256sum --check verification/reference-47.sha256
```

Four further files are included for inspection. They cover the explicit constants and parts of Appendix A. They are outside the 47-module log.

| Statement | Declaration | In the archived 47-module log |
| --- | --- | --- |
| Theorem A | [Fermeture.selberg_N_dim2](../lean/Fermeture.lean) | Yes |
| Theorem B | [CribleB.theoreme_B_final](../lean/TheoremeB.lean) | Yes |
| A with the stated constant | [FermetureC2.selberg_N_dim2_c2](../lean/FermetureC2.lean) | No |
| B with the stated constant | [CribleBC2.theoreme_B_c2](../lean/TheoremeBC2.lean) | No |
| The quadratic form | [FormeSelberg.selberg_ge](../lean/FormeSelberg.lean) | No |
| The reference upper bound | [CribleB.Fsieve_le_selberg](../lean/SelbergAtteint.lean) | No |

## Reading the log

[Harmonique.lean](../lean/Harmonique.lean) preserves two earlier problem statements with `sorry`. These produce two warnings. The proof of Theorem A is the declaration in the **Fermeture** namespace. Its file includes an example comparing its type to that of the initial statement. In the archived output, the two main proof declarations list only `propext`, `Classical.choice` and `Quot.sound`. In particular neither list includes `sorryAx`.

The log was preserved from the original project. No new Lean run was performed when packaging these files. The correspondence between the mathematical definitions and the formal definitions is itself a question for review. The log does not establish the historical interpretation, all of Appendix A, or Corollary C.

## All integer dimensions

The [supplement](../INTEGER_DIMENSIONS.md) has its own [64-module log](lean-k-2026-12-28.txt), [order](../lean/order-k.txt) and [audit digests](reference-64.sha256). The statements are `SelbergNK.selberg_N`, `CribleBK.theoreme_B_k` and `CribleBK.theoreme_B_k_Gamma`. The two builds share 39 source files. The archive checker reads the recorded lists of axioms and compares file hashes. It does not execute the proofs.

## Questions for a mathematical reviewer

The following cross-check with [CribleDef.lean](../lean/CribleDef.lean) used the archived copy of H. Li, *Optimal sieve bounds and the parity problem in the critical range*, Hexagon 2612.06030v1, pp. 1–2, SHA-256 `f8cf8cc2f3487b7ab2b8e3968042adea977dc55425c1b706672cd269f393e252`. The source is not redistributed. The paper also compares the setting with [K. Ford’s notes](https://ford126.web.illinois.edu/sieve2023.pdf). Ford's Definition 2 concerns the sifting limit. The upper function here uses Li's convention.

| Item | Correspondence to check |
| --- | --- |
| Data | `Donnee` has finite support excluding zero and nonnegative weights. It imposes no cutoff at the scale parameter. |
| Multiplicativity | `gd` uses only prime values. All moduli in the error term divide the squarefree product of sieving primes. This is equivalent to using a multiplicative function on those divisors. |
| Dimension | `Omega` is the logarithm of Li's condition (1). Both endpoints of the prime range are included and every factor is positive. |
| Remainder | `Rerr` sums absolute remainders for divisors of the product with the inclusive cutoff at the stated level. |
| Quantifiers | In `CribleMaj` the proposed leading constant is fixed before the dimension allowance. The error coefficient and threshold can depend on that allowance, uniformly over larger sifting limits and the data. A real error coefficient can be replaced by its positive part. |
| Infimum | `Fsieve` takes the infimum of those constants. The final theorems also assert the actual bounds for each strictly larger constant. |
| Coupling | The finite Bernoulli construction passes to a limit. It does not formalize Lemma 10.1 verbatim. See the end of §10 for this and three other differences. |
| Classical comparison | Review both directions in Appendix A, especially the precise pure-square class and the Poisson argument. The full appendix and Corollary C are not covered by the logs. |

The supplementary script `python3 scripts/controle_JV.py` was replayed with NumPy 2.3.5 and matched [the saved output](../scripts/controle_JV_out.txt) byte for byte. It is an illustration, independent of the proof.

## Reproduction instructions for reviewers

The recorded environment is Lean 4.38.0-rc2 with [Mathlib at b7808c3](https://github.com/leanprover-community/mathlib4/tree/b7808c32e98265187e4a9da8ff7380cebbf94efc). With a working checkout of that revision and its compiled dependencies, use a fresh directory containing the files from `lean/`. The following Bash procedure is supplied as a guide. Set `MATHLIB` to the absolute path to the checkout. The order file lists the 47 main modules first, followed by the four extras.

```bash
set -euo pipefail
export LEAN_PATH="$(pwd):$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
tool="$(cd "$MATHLIB" && lake env which lean)"
"$tool" --version
while IFS= read -r name; do
    "$tool" -o "$name.olean" "$name.lean"
done < order.txt
```

For the integer-dimensional build, repeat in a fresh directory using `order-k.txt` as the input file. Inspect the axiom lists above and check the statement signatures. A successful compiler exit by itself cannot exclude admissions.
