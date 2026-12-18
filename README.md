# Witt ABC Lean

This Lean 4 project proves explicit upper bounds for the height of a positive coprime sum and for weak Campana sums with hyperbolic integral thresholds. The project uses the constructions of Santiago Pineda Montoya and intermediate theorems from Project 11 of Levent Alpöge, Anonymous and Claude. Define $T_0(x)=x$ and $T_{n+1}(x)=2^{T_n(x)}$ over the reals.

## Sharper bounds on main

The following improvements use the same integer hypotheses as the named results below. Here $M$ is the maximum of the three entries and $R=\operatorname{rad}(abc)$. All decimals denote exact rationals.

| Case | Previous bound | New bound | Final declaration under `WittABCIndependent` |
| --- | --- | --- | --- |
| Height, positive coprime $a+b=c$, $R^{42}\le c^{41}$ | $c<T_3(525.495)$ | **$c<T_3(525.339)$** | `heightCounted` |
| Weak Campana $(3,3,4)$ | $M<T_3(53.449)$ | **$M<T_3(51.784)$** | `campana334Merged` |
| Weak Campana $(2,4,5)$ | $M<T_3(53.754)$ | **$M<T_3(52.017)$** | `campana245Merged` |
| Weak Campana $(2,3,7)$ | $M<T_3(54.065)$ | **$M<T_3(52.276)$** | `campana237Merged` |
| Every sorted hyperbolic integral signature | $M<T_3(54.065)$ | **$M<T_3(52.276)$** | `hyperbolicMerged` |

The weak Campana hypotheses require positive pairwise coprime integers with one equal to the sum of the other two. Each prime dividing an entry has at least the indicated multiplicity in that entry. All placements and units are covered. These estimates give finite search bounds. They leave the classification of solutions open.

We count the variables actually introduced by the Project 11 reduction. Height also uses a tighter factorial estimate. For Campana the two direct columns combine into one column of multiplicity two, while the sum keeps its own jet condition. [Proof guide and replay](Reports/Counted.md) · [Checked final declarations](Logs/CountedNanoda.txt) · [Provenance](Provenance/Counted.json)

For six more restrictive signatures the [two-root method](https://github.com/sapinedamo/fermat-powerful-lean/blob/2f34d5917fff29afd71f2371bf80c4d90eca372c/FULL_PAIRS.md) gives single powers of two, including $M<2^{166}$ for $(2,6,6)$ and $M<2^{98}$ for $(2,10,10)$. That proof uses OpenAI's proved cyclic comparison.

## Previously verified bounds through v0.3.1

| Paper | Hypotheses | Conclusion | Checked declaration |
| --- | --- | --- | --- |
| Height, Theorem 9.2, reduced H16 row | $a,b$ are coprime positive integers, $a+b=c$, $R=\operatorname{rad}(abc)$ and $R^{42}\le c^{41}$ | $c<T_3(525.495)$ | [WittABCIndependent.heightClosed](Logs/HeightNanoda.txt) |
| Campana, Theorem 3.1, signature (3,3,4) | $a,b,c$ are positive and pairwise coprime. One equals the sum of the other two. Every prime dividing $a$ or $b$ occurs there to exponent at least 3, and every prime dividing $c$ occurs there to exponent at least 4. | $\max(a,b,c)<T_3(53.449)$ | [WittABCIndependent.campanaClosed](Logs/ClosureNanoda.txt) |
| Campana, Theorem 3.1, signature (2,4,5) | Positive pairwise coprime sum as above, with minimum prime exponents 2, 4 and 5 on $a,b,c$ respectively. | $\max(a,b,c)<T_3(53.754)$ | [WittABCIndependent.campana245](Logs/CampanaExtraNanoda.txt) |
| Campana, Theorem 3.1, signature (2,3,7) | The same sum condition with minimum prime exponents 2, 3 and 7. | $\max(a,b,c)<T_3(54.065)$ | [WittABCIndependent.campana237](Logs/CampanaExtraNanoda.txt) |
| Campana, hyperbolic signatures | The same sum condition for thresholds $2\le u\le v\le w$ with $1/u+1/v+1/w<1$. | $\max(a,b,c)<T_3(54.065)$ | [WittABCIndependent.hyperbolic](Logs/CampanaExtraNanoda.txt) |

These bounds are unconditional under the displayed integer hypotheses. The decimals are exact rational numbers. In the Height theorem the radical is the product of the distinct primes dividing $abc$. Equality in the deficit is included. The integer implication is equivalent to $c<\max\{T_3(525.495),R^{42/41}\}$. [Maximum equivalence](WittABC/Project11/HeightMaximum.lean)

The local Height construction proves the existence of the H16 forms. The Campana proof covers every placement of the sum with its assigned threshold. The final applications use intermediate Project 11 proofs. The combined exports supply all the proof arguments. Nanoda accepted 137,731 declarations for Height and 136,028 for the first Campana signature and 136,247 for the two additional signatures and the hyperbolic consequence, with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [Height construction](WittABC/Project11/HeightClosed.lean) · [Campana construction](WittABC/Campana/Closure334.lean) · [Height provenance](Provenance/Height.json) · [Campana provenance](Provenance/CampanaExtra.json)

## Comparison with other bounds

### Rational abc triples at deficit 1/42

All rows in this table use the same positive coprime sum $a+b=c$ and the same hypothesis $R^{42}\le c^{41}$, where $R=\operatorname{rad}(abc)$. The column headed $u$ gives a strict bound $c<T_3(u)$. A smaller $u$ gives a smaller height bound. The last column records the evidence for each method.

| Source and method | $u$ in $c<T_3(u)$ | Derivation and verification |
| --- | ---: | --- |
| Alpöge, Anonymous and Claude, public rational theorem at $n=41$ | 583 | Substituting the deficit into the product bound gives $c\le T_3(582)^{1764}<T_3(583)$. [Public statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/AbcInequalityRationals.lean) |
| Witt ABC Lean, corollary of Project 11 | 582 | In *Witt ABC Lean*, we deduced and formalized $c<T_3(582)$ at deficit $1/42$ from the logarithmic radical inequality of Alpöge, Anonymous and Claude (Project 11). At the same deficit, Santiago Pineda Montoya's *Height* paper gives the stronger H16 bound $c<T_3(525.495)$. [Corollary in Lean](WittABC/ABC/LogRadical.lean#L156) · [Checked corollary](Logs/AACNanoda.txt) · [Checked Height bound](Logs/HeightNanoda.txt) |
| Pineda Montoya, *Height*, intermediate exponent and explicit cost at the original parameters | 562.21 and 557.78, respectively | The paper extracts two thresholds from intermediate Project 11 estimates. Lean checks the corresponding integer comparisons. [Baseline calculations](WittABC/ExplicitConstants/Height.lean) |
| *Height*, reflected form and then smaller weight | 528 and 526.6, respectively | The manuscript derives these thresholds using binary elimination and the original scalar input. [Height, §§3–4 and 9.3](https://hexagonmath.org/2612.03176v1) |
| *Height*, H16 with all factor coordinates | 525.867 | The full-coordinate derivation in Theorem 9.2 has transfer hypotheses. The numerical bound also follows unconditionally by monotonicity from the next row. |
| **Height, H16 with factor coordinates removed** | **525.495** | **Unconditional.** The combined proof constructs the H16 forms and supplies the required Project 11 lemmas. [Checked declaration](Logs/HeightNanoda.txt) |
| **Witt ABC Lean, refined H16** | **525.339** | Count the enlarged carriers in the Project 11 reduction and estimate the factorial by logarithmic increments. [Proof](WittABC/Project11/HeightCounted.lean) · [Kernel check](Logs/CountedNanoda.txt) |

The reduction from 582 to 525.495 is **56.505 in the top argument of the same three-level tower**. The public product estimate at $n=40$ has a different form, $c\le T_3(570)R^{42/41}$. At the boundary $R^{42}=c^{41}$, its radical factor equals $c$. [Height, §9.3](https://hexagonmath.org/2612.03176v1)

### Four-level tower comparisons

Here the same deficit gives a bound written $c<T_4(m)$. The identity $T_4(m)=T_3(2^m)$ converts between the two tables.

| Source and method | $m$ in $c<T_4(m)$ | Derivation and verification |
| --- | ---: | --- |
| OpenAI effective radical theorem, as evaluated by Yiran Yao | 134,400,002 | Yao's extraction from the formal logarithmic radical bound. [OpenAI source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean) |
| Yao, rows M and J | 32,855 and 16,745, respectively | Yao reports formal verification of the moment estimate in row M. Row J uses a joint count and an interval calculation. [Yao, Theorem 1.2 and §20](https://hexagonmath.org/2612.01748v1) |
| Pineda Montoya, earlier Witt auxiliary forms | 4,985 | Corollary 55.5 uses the transfer inputs of the precursor's Theorem A. [Witt auxiliary forms](https://hexagonmath.org/2612.02109v1) |
| Pineda Montoya, *Transport*, two-colour H16 calculation | 1,561 | Lean checks the numerical ceiling. The height implication is also checked through the independent Project 11 route. The general direct decoder construction remains open. [Numerical ceiling](WittABC/ABC/Sharp.lean) · [Transport, §14](https://hexagonmath.org/2612.03188v1) |
| Witt ABC Lean, corollary of Project 11 | 10 | In *Witt ABC Lean*, we deduced and formalized $c<T_3(582)$ at deficit $1/42$ from the logarithmic radical inequality of Alpöge, Anonymous and Claude (Project 11). Since $582<2^{10}$, this gives $c<T_4(10)$. Pineda Montoya's *Height* paper obtains the stronger bound $c<T_3(525.495)$ using its H16 construction. [Corollary in Lean](WittABC/ABC/LogRadical.lean#L156) · [Checked corollary](Logs/AACNanoda.txt) · [Checked Height bound](Logs/HeightNanoda.txt) |

The earlier export also proves the height assertions `PairTransfer` and `TheoremA` over their stated deficits. [Transport signatures](Logs/AACNanoda.txt)

### Weak Campana sums through v0.3.1

Here $M=\max(a,b,c)$ for a positive pairwise coprime triple with one entry equal to the sum of the others. A signature $(i,j,k)$ requires every prime factor of each entry to occur there with exponent at least $i$, $j$ or $k$, respectively. The signatures therefore specify different classes of triples.

| Signature | Bound on $M$ | Derivation and verification |
| --- | --- | --- |
| **(3,3,4)** | **$M<T_3(53.449)$** | **Unconditional.** The one-row construction proves jet membership in both placements and the combined proof supplies prime vanishing. [Checked declaration](Logs/ClosureNanoda.txt) |
| **(2,4,5)** | **$M<T_3(53.754)$** | **Unconditional.** The combined proof verifies the manuscript’s cost $k=2500$ and applies the Project 11 vanishing proof. [Checked declaration](Logs/CampanaExtraNanoda.txt) |
| **(2,3,7)** | **$M<T_3(54.065)$** | **Unconditional.** The combined proof uses the manuscript’s cost $k=9300$ and covers all three positions of the sum. [Checked declaration](Logs/CampanaExtraNanoda.txt) |
| **All hyperbolic integral signatures** | **$M<T_3(54.065)$** | **Unconditional.** Sort the thresholds with their attached entries. For thresholds at least two with reciprocal sum below one, one of the three preceding rows applies. [Classification](WittABC/Campana/Hyperbolic.lean) · [Checked declaration](Logs/CampanaExtraNanoda.txt) |

Version 0.3.1 incorporates the Campana proofs from research commit `9fe568e95c9c62a56f6b0c2a4785ea009246d641`. [Proof guide](Reports/CampanaExtra.md)

## Reproduce the current proofs

Use the [current proof guide](Reports/Counted.md) with a checkout of this commit and the pinned upstream proof. The combined proof stream has a separate kernel check. The older release archives below predate these improvements.

## Reproduce the earlier releases

The [release](https://github.com/sapinedamo/Witt_ABC_Lean/releases/tag/v0.3.1) includes source and proof archives. The source archive includes the fixed Lean 4.34.1 toolchain declaration, the Mathlib manifest and the vendored modules. Extract the source ZIP, open the directory containing `lakefile.lean` and run the following commands with Elan and Git installed. Lake fetches the pinned dependencies on the first build.

```sh
lake build
lake env lean Tests/Height.lean
lake env lean Tests/Closure.lean
lake env lean Tests/CampanaExtra.lean
lake env leanchecker -v WittABC.Project11
lake env leanchecker -v WittABC.Campana
```

These commands check the Lean sources and print the local theorem signatures and axiom dependencies. For complete replay from GitHub, extract the v0.3.1 source ZIP, the new Campana certificates and the shared proof inputs into the same parent directory. All three archives use the same top-level `Witt_ABC_Lean/` directory. [Campana proof ZIP](https://github.com/sapinedamo/Witt_ABC_Lean/releases/download/v0.3.1/Witt_ABC_Lean-0.3.1-campana-proofs.zip) · [Shared proof inputs](https://github.com/sapinedamo/Witt_ABC_Lean/releases/download/v0.3.0/Witt_ABC_Lean-0.3.0-proofs.zip)

Use Python 3.11 or later, the `zstandard` package, and the path to the Nanoda executable shipped with Lean 4.36.0.

```sh
python -m pip install zstandard
python Scripts/Verification/replay_campana_extra.py --checker /path/to/nanoda_bin
python Scripts/Verification/replay_height.py --checker /path/to/nanoda_bin
python Scripts/Verification/replay_closure.py --checker /path/to/nanoda_bin
```

Each command checks the proof digests and runs Nanoda. The new Campana replay streams the proof. The two earlier replays can use about 5 GB of temporary disk space together. The option `--digest-only` checks stream integrity. The verification logs above give the final declarations and checker verdicts.

## Papers, citation and licensing

* Santiago Pineda Montoya, *Excess multiplicities and sparse coordinates in a conditional rational abc bound*. The archived title identifies the manuscript that supplied the H16 parameters. [Height v1](https://hexagonmath.org/2612.03176v1)
* Santiago Pineda Montoya, *A one-row Witt transfer and height bounds for weak Campana sums of type (3, 3, 4)*, 16 December 2026 manuscript.
* Santiago Pineda Montoya, *Witt auxiliary forms and jet decoders. Exact computational checks*. This DOI identifies the companion deposit of four manuscripts and their computations. [Zenodo record](https://doi.org/10.5281/zenodo.25311007)

For the refinements on main, cite the exact commit together with the original manuscripts. The release citation and ZIP files describe v0.3.1. The software metadata identifies the author by ORCID. ChatGPT and Codex assisted with the mathematical development, drafting and formalization. [Citation file](CITATION.cff) · [Rights and upstream credits](NOTICE) · [Apache License 2.0](LICENSE)
