# Witt ABC Lean

This Lean 4 project proves explicit upper bounds for the height of a positive coprime sum and for primitive weak Campana sums of type (3,3,4). Version 0.3.0 uses the constructions of Santiago Pineda Montoya and intermediate theorems from Project 11 of Levent Alpöge, Anonymous and Claude. Define $T_0(x)=x$ and $T_{n+1}(x)=2^{T_n(x)}$ over the reals.

## Verified bounds

| Paper | Hypotheses | Conclusion | Checked declaration |
| --- | --- | --- | --- |
| Height, Theorem 9.2, reduced H16 row | $a,b$ are coprime positive integers, $a+b=c$, $R=\operatorname{rad}(abc)$ and $R^{42}\le c^{41}$ | $c<T_3(525.495)$ | [WittABCIndependent.heightClosed](Logs/HeightNanoda.txt) |
| Campana, Theorem 3.1, signature (3,3,4) | $a,b,c$ are positive and pairwise coprime. One equals the sum of the other two. Every prime dividing $a$ or $b$ occurs there to exponent at least 3, and every prime dividing $c$ occurs there to exponent at least 4. | $\max(a,b,c)<T_3(53.449)$ | [WittABCIndependent.campanaClosed](Logs/ClosureNanoda.txt) |

Both bounds are unconditional under the displayed integer hypotheses. The decimals are exact rational numbers. In the Height theorem the radical is the product of the distinct primes dividing $abc$. Equality in the deficit is included. The integer implication is equivalent to $c<\max\{T_3(525.495),R^{42/41}\}$. [Maximum equivalence](WittABC/Project11/HeightMaximum.lean)

The local Height construction proves the existence of the H16 forms. The local Campana construction proves jet membership in both placements. The final applications use intermediate Project 11 proofs. The combined exports supply all the proof arguments. Nanoda accepted 137,731 declarations for Height and 136,028 for Campana with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [Height construction](WittABC/Project11/HeightClosed.lean) · [Campana construction](WittABC/Campana/Closure334.lean) · [Height provenance](Provenance/Height.json) · [Campana provenance](Provenance/Closure.json)

### Other results and their scope

* **Height 525.867** follows at the same deficit by monotonicity. The manuscript's separate calculation retaining every exponent coordinate and its general table have additional transfer hypotheses.
* **Transport 1561** holds at the same deficit. An earlier, separate export applies the logarithmic radical estimate of Project 11 to give $c<T_3(582)<T_4(10)<T_4(1561)$. That export also proves the height assertions `PairTransfer` and `TheoremA`. The unrestricted direct packet and decoder construction remains open. [Transport signatures](Logs/AACNanoda.txt)
* **Campana 53.754 and 54.065** have certified integer cost calculations for signatures (2,4,5) and (2,3,7). Applying those constants to the corresponding primitive sums still requires their logarithmic height bounds. [Cost checks](WittABC/Campana/IntegerBounds.lean) · [Conditional implications](WittABC/ABC/Third.lean)

The mathematical sources and original verification records correspond to research commit `f556d9a05ad3966666e8546b073fb6c6ec09665c`. The publication archives contain the source tree and the proof streams for the two principal theorems.

## Reproduce the proofs

The source archive includes the fixed Lean 4.34.1 toolchain declaration, the Mathlib manifest and the vendored modules. Extract the source ZIP, open the directory containing `lakefile.lean` and run the following commands with Elan and Git installed. Lake fetches the pinned dependencies on the first build.

```sh
lake build
lake env lean Tests/Height.lean
lake env lean Tests/Closure.lean
lake env leanchecker -v WittABC.Project11
lake env leanchecker -v WittABC.Campana
```

These commands check the Lean sources and print the local theorem signatures and axiom dependencies. To check the two closed applications, extract the companion `Witt_ABC_Lean-0.3.0-proofs.zip` **alongside the source ZIP into the same parent directory**. Both archives have the same top-level directory, `Witt_ABC_Lean/`. For a Git checkout, copy the extracted `tmp/` directory into the checkout root. Use Python 3.11 or later, the `zstandard` package, and the path to the Nanoda executable shipped with Lean 4.36.0.

```sh
python -m pip install zstandard
python Scripts/Verification/replay_height.py --checker /path/to/nanoda_bin
python Scripts/Verification/replay_closure.py --checker /path/to/nanoda_bin
```

Each command checks the compressed file digests, reconstructs a proof stream and passes it to Nanoda. Allow about 5 GB of working space for the two uncompressed files together. The option `--digest-only` checks stream integrity. The verification logs above give the final declarations and checker verdicts.

## Papers, citation and licensing

* Santiago Pineda Montoya, *Excess multiplicities and sparse coordinates in a conditional rational abc bound*. The archived title identifies the manuscript that supplied the H16 parameters. [Height v1](https://hexagonmath.org/2612.03176v1)
* Santiago Pineda Montoya, *A one-row Witt transfer and height bounds for weak Campana sums of type (3, 3, 4)*, 16 December 2026 manuscript.
* Santiago Pineda Montoya, *Witt auxiliary forms and jet decoders. Exact computational checks*. This DOI identifies the companion deposit of four manuscripts and their computations. [Zenodo record](https://doi.org/10.5281/zenodo.25311007)

Cite the software version and the paper for the bound you use. The software metadata identifies the author by ORCID. ChatGPT and Codex assisted with the mathematical development, drafting and formalization. [Citation file](CITATION.cff) · [Rights and upstream credits](NOTICE) · [Apache License 2.0](LICENSE)
