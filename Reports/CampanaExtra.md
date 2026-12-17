# The two remaining rows of the one-row Campana bound

Santiago Pineda Montoya, *A one-row Witt transfer and height bounds for weak Campana sums of type (3, 3, 4)*, draft dated 16 December 2026, Theorem 3.1, pp. 3–7. [Companion deposit](https://doi.org/10.5281/zenodo.25311007) · [Provenance](../Provenance/CampanaExtra.json)

## Statement

Let $a,b,c$ be positive pairwise coprime integers. One equals the sum of the other two. Write $M=\max(a,b,c)$ and $T_0(u)=u$, $T_{j+1}(u)=2^{T_j(u)}$. An $m$-full entry has valuation at least $m$ at each prime dividing it. This includes the unit. Attach the three thresholds to $a,b,c$ in that order.

| Thresholds | Strict bound | Final declaration in the combined proof |
| --- | --- | --- |
| $(2,4,5)$ | $M<T_3(53.754)$ | WittABCIndependent.campana245 |
| $(2,3,7)$ | $M<T_3(54.065)$ | WittABCIndependent.campana237 |
| $2\le u\le v\le w$ and $1/u+1/v+1/w<1$ | $M<T_3(54.065)$ | WittABCIndependent.hyperbolic |

All decimals are exact. The general statement uses the [threshold classification](../WittABC/Campana/Hyperbolic.lean) and the earlier [first row](../WittABC/Campana/Closure334.lean). Ordering the thresholds carries their entries along. The size order of the integers is unrestricted.

## From the manuscript to Lean

The [row definitions](../WittABC/Campana/RowsExtra.lean) normalize the sum as $x_0+x_1=x_2$ with $m_1\le m_0$. The [permutations](../WittABC/Campana/BoundsExtra.lean) cover $(4,2,5),(5,2,4),(5,4,2)$ for the first new bound and $(3,2,7),(7,2,3),(7,3,2)$ for the second. The entry with threshold two can be the sum.

| Parameter from §3 | $(2,4,5)$ | $(2,3,7)$ |
| --- | ---: | ---: |
| Coordinates $a$ | 11 | 12 |
| Power $t$ | 40 | 84 |
| $G_i=t-t/m_i$ in threshold order | 20, 30, 32 | 42, 56, 72 |
| Scale divided by $\log M$ | 128 | 288 |
| $W$ | 81.041 | 169.023 |
| Maximum degree $d_{\max}$ of an entry | 35 | 70 |
| Largest $d_{\max}W-(d_{\max}-d(m_1))G_1$ | 2446.435 | 9101.61 |
| Budget parameter $k$ | 2500 | 9300 |
| $J$ with $\log M < 2^J$ | 15183075644813865 | 18832036236543917 |

1. **Lemma 3.2.** [DegreesExtra](../WittABC/Campana/DegreesExtra.lean) rounds each $p(1-1/m_i)$ up and increases the second order by one when the sum of the orders is even. Both degrees $D,D+1$ meet (3.2). The [determinant proof](../WittABC/Campana/Determinant334.lean) supplies a pair of forms over the prime field closure. Its interface asserts nonvanishing for the 24th powers. Vanishing of the actual 40th or 84th power in a field implies vanishing of the element and hence of its 24th power. This reuses the determinant certificate at the exact powers of the paper.
2. **Lemma 3.3.** [OrdersExtra](../WittABC/Campana/OrdersExtra.lean) proves the direct divisibilities and the low jet estimate (3.4), including the floor and carry terms. [RelationsExtra](../WittABC/Campana/RelationsExtra.lean) combines the distinct indeterminates, bounds the quotient and supplies the formal relation powers. The final product of (3.3) is retained. Different coordinates within an entry may have a common prime.
3. **Sum chart.** [MovingExtra](../WittABC/Campana/MovingExtra.lean) reserves $h d_{\max}/p$ for the coefficient of index $h$. [SumExtra](../WittABC/Campana/SumExtra.lean) reuses the exact Witt identity for the moving linear factor and determinant. The two binary coefficients stay evaluated at their original slots. The first-slot correction belongs to the relation space. The degree of the second group determines the saving. [WeightsExtra](../WittABC/Campana/WeightsExtra.lean) bounds the unit and logarithmic weights. [ClosureExtra](../WittABC/Campana/ClosureExtra.lean) proves membership of both powers in the same polynomial space.
4. **Section 3.4.** [TransferExtra](../WittABC/Campana/TransferExtra.lean) verifies the coordinate, column, coprimality and height conditions, including the margin $1/k$. [BoundsExtra](../WittABC/Campana/BoundsExtra.lean) compares the actual budget plus two with $2^J$ via [Project11.cost_bound](../WittABC/Project11/Cost.lean). If $\log M\ge 2^J$, one prime $p>k$ avoiding $x_0x_1x_2$ annihilates both admissible powers, contradicting the determinant. [The integer checks](../WittABC/Campana/IntegerBounds.lean) and [the real tower conversion](../WittABC/ABC/Third.lean) yield the strict bounds.

The proof uses the original hypotheses and numerical parameters. The audit found no missing mathematical step in these two applications of Theorem 3.1. The spectral estimates and finite enumeration in later sections have separate inputs.

## Proof source and replay

Alpöge, Anonymous and Claude, Project 11, [readable revision 91ea0fd9](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14), supply arithmetic vanishing (V). The local Lean theorems take `WittABC.Project11.Uniform` as their first argument. The [composition script](../Scripts/Verification/compose_bounds11.py) constructs that argument by applying `Arithmetic.AbcPolynomialMethod.uniformPrimeVanishing_of_lifting_inputs` to `Arithmetic.AbcPolynomialMethod.primeConditionDepCoeff` and `Arithmetic.E.WidthExponentTheory.arithmeticInProof_60` in the [MIT proof export](https://math.mit.edu/~drew/alpoge-anon-claude/exports/11-abc-roth-subspace-class-groups/AbcInequalityRationalsProved.solution.ndjson.zst). The three final declarations belong to the combined stream. Each signature can be inspected in the [checker output](../Logs/CampanaExtraNanoda.txt).

From the extracted project directory, use Lean 4.34.1 with the pinned Lake manifest. The compressed streams allow a separate kernel check with Nanoda from Lean 4.36.0 and Python 3.11 or newer with zstandard.

```sh
lake build
lake env lean Tests/CampanaExtra.lean
lake env leanchecker -v WittABC.Campana
python -m pip install zstandard
python Scripts/Verification/replay_campana_extra.py --checker /path/to/nanoda_bin
```

The replay script verifies the compressed and expanded hashes and streams the upstream proof plus the extension through standard input. The [checker configuration](../Independent/nanoda_campana_extra.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The `--digest-only` option performs file integrity checks alone. For an independent reconstruction from the local sources, run the next command in a separate extracted copy after building, with lean4export for the pinned Lean toolchain.

```sh
python Scripts/Verification/compose_campana_extra.py --exporter /path/to/lean4export --checker /path/to/nanoda_bin
```

[Lake build](../Logs/CampanaExtraBuild.txt) · [Lean axiom queries and types](../Logs/CampanaExtraAxioms.txt) · [Leanchecker](../Logs/CampanaExtraReplay.txt) · [Source inventory](CampanaExtraInventory.json)

For this release, the composition script reuses the manuscript SHA-256 pinned in the provenance register. If you supply the original PDF at the path recorded there, the script checks its bytes as well.
