# Counting the enlarged variables in Project 11

## Results and scope

Let $T_0(x)=x$ and $T_{d+1}(x)=2^{T_d(x)}$. The following figures are strict upper bounds in the top argument of **the same three-level tower**. The reported improvement compares the same arithmetic domain in each row.

| Quantity and domain | Previously checked | Three columns with refined costs | Two columns with refined costs |
| --- | ---: | ---: | ---: |
| $M$, weak Campana $(3,3,4)$ | 53.449 | 52.060 | 51.784 |
| $M$, weak Campana $(2,4,5)$ | 53.754 | 52.280 | 52.017 |
| $M$, weak Campana $(2,3,7)$ | 54.065 | 52.528 | 52.276 |
| $M$, all sorted hyperbolic integral signatures | 54.065 | 52.528 | 52.276 |

Here $M=\max(a,b,c)$ for positive pairwise coprime integers, one equal to the sum of the others. In a signature $(u,v,w)$ every prime factor of each entry occurs at least $u,v,w$ times, respectively. Units are permitted. After sorting the thresholds together with their entries, hyperbolicity means $2\le u\le v\le w$ and $1/u+1/v+1/w<1$. The [classification](../WittABC/Campana/Hyperbolic.lean) reduces the full assertion to the first three rows. The theorem bounds a finite search without excluding all solutions. For instance $49+32=81$ has signature $(2,4,5)$ in the order $(49,81,32)$.

**Height.** For positive coprime $a+b=c$ and $R=\operatorname{rad}(abc)$, the new implication is

$$R^{42}\le c^{41}\quad\Longrightarrow\quad c<T_3(525.339).$$

Equality in the deficit is included. Santiago Pineda Montoya's [Height, Theorem 9.2](https://hexagonmath.org/2612.03176v1) gives 525.495 for the reduced H16 row. The earlier argument 582 was deduced and formalized in this project from the Project 11 logarithmic radical inequality. The improved estimate retains H16 and changes its cost proof. Since $512<525.339<1024$, direct rounding to an integral four-level argument still gives 10. This does not establish the separate direct packet decoder for arbitrary rows.

[Final signatures and Nanoda verdict](../Logs/CountedNanoda.txt) · [Previous Height proof](../Logs/HeightNanoda.txt) · [Previous first row](../Logs/ClosureNanoda.txt) · [Other previous rows](../Logs/CampanaExtraNanoda.txt)

## Where the savings enter

### The arithmetic input

The [readable Project 11 source](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd9b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod) by Levent Alpöge, Anonymous and Claude separates the pairwise coprimality criterion from the integer-point reduction. In that source, consult [the two carrier types](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd9b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/IntegerPointAtomBounds/MvPolynomial2.lean#L8-L24), [the pair criterion](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd9b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/IntegerPointAtomBounds/LetILarge.lean#L246-L249), [the integer reduction](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd9b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/ExplicitBoundsAssembly/ConstantH.lean#L23-L28), [the tower construction](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd9b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/TowerConstants/AbcStatementTowerCondition.lean#L25-L28). The [source inventory](../Provenance/AAC11.json) identifies the revision. The checked proof comes from the [MIT solution export](https://math.mit.edu/~drew/alpoge-anon-claude/exports/11-abc-roth-subspace-class-groups/AbcInequalityRationalsProved.solution.ndjson.zst).

Suppose the original variables, relations and columns have cardinalities at most $a$, and write $f$ for the actual number of columns. With $s$ rows, the two enlarged cardinalities are $|\iota|+1+4sf$ and $|\kappa|+2sf$. Hence $b=a+1+4sf$ suffices in place of $(4s+2)a$. The [carrier proof](../WittABC/Project11/Counted.lean) checks both sizes and $0<b\le1000k^8$. It instantiates the pair criterion at this smaller $b$ before applying the reduction. The internal amplification, the height and degree conditions and the bound on the forbidden primes are retained.

The local lemma `System.primeCounted` uses the proposition `Counted`. The [producer](../Scripts/Verification/compose_bounds11.py) builds it from the pair criterion with the original lifting inputs and `ExplicitBounds.IntegerPointReduction.maxInProof_61`, and supplies all eight remaining Height inputs. [The local declarations](../Tests/Counted.lean) exhibit each interface. In the combined proof the integer theorems use no such premise. The [manifest](../Provenance/Counted.json) records the upstream names and both proof digests. The proof producer has no authority to certify its own output.

### Campana

The starting point is S. Pineda Montoya, *A one-row Witt transfer and height bounds for weak Campana sums of type (3, 3, 4)*, 16 December 2026, Theorem 3.1 and §§3.2–3.4. The proof retains the canonical power coordinates, the parity correction for the two summands and the low jet for the sum. The following choices are subsequent refinements.

| Signature | $t$ | $k$ | $W$ | Scale | $a$ | Generic $6a$ | $a+13$ | $a+9$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $(3,3,4)$ | 24 | 920 | 49.060 | 72 | 10 | 60 | 23 | 19 |
| $(2,4,5)$ | 40 | 2447 | 81.041 | 128 | 11 | 66 | 24 | 20 |
| $(2,3,7)$ | 84 | 9102 | 169.023 | 288 | 12 | 72 | 25 | 21 |

For $p>k$ put $d_i=p-\lfloor p/m_i\rfloor$ before correcting the parity and $D=p+\lfloor\sum_i d_i/2\rfloor$. The [order and degree proof](../WittABC/Campana/DegreesExtra.lean) controls $t(D+1)$ by $Wp$ and charges the exact degree $m_1(3m_1-1)/2$ for the second summand. The [height margin](../WittABC/Campana/TransferExtra.lean) still holds. The [cost proof](../WittABC/Campana/RefinedCost.lean) bounds the full inner powers before rounding their binary lengths. With three columns this gives the [intermediate theorems](../WittABC/Campana/Refined.lean).

The direct multiplicities $G_i=t-t/m_i$ are even. If $U_0,U_1$ are the two direct monomials, use $U_0^{G_0/2}U_1^{G_1/2}$ with multiplicity **two** and keep the sum column separate. [Degree and coefficient bounds](../WittABC/Campana/MergedDirect.lean) and [the arithmetic system](../WittABC/Campana/MergedInput.lean) verify the individual height bound, coprimality and exact preservation of the logarithmic margin. There is a distinct issue for jets. In the polynomial ring of the slots, the two generators use disjoint variable sets. They are relatively prime, so the two divisibilities imply divisibility by their product **before taking the quotient by the sum relation**. [MergedJets](../WittABC/Campana/MergedJets.lean) proves this step and uses the original jet argument for the sum. [Merged](../WittABC/Campana/Merged.lean) now applies prime vanishing with $f=2$ and checks the final integer comparisons $(J+1)^{1000}<2^v$. Each top argument is $v/1000$.

[Optional CUDA search](../Scripts/Verification/counted_gpu.py) · [Recorded candidates](../Logs/CountedGPU.txt). The search covers $1\le k\le10000$ and $W-(2t+1)$ from 0.001 to 0.143 by thousandths. The numerator of the rounding excess repeats with period $t$. Lean proves the needed inequalities for every admissible $p$, independently of the GPU.

### Height

For H16 keep $n=16777169\cdot2^{128}$, $m=n-1$, $N=134217726n^2$, $r=56886$ and deletion count $D=12934$. The original variable bound is $a=3(r-D)+5=131861$ and $f=3(r-D)+2=131858$. There are two rows. The enlarged bound falls from $10a=1318610$ to $a+1+8f=1186726$.

The [second saving](../WittABC/Project11/HeightCounted.lean) comes from
$$\log(q!)\le(q+1)\log(q+1)-q,$$
proved by induction using $\log x\le x-1$. For $q=2m$, use $q+1\le2^{153}$ and $36\log2\le25$ to obtain the binary exponent $153(q+1)-\lfloor36q/25\rfloor$. The certified integer comparison is $2^{525338}<(J+1)^{1000}<2^{525339}$. The lower inequality checks the rounding of this cost estimate only. It gives no lower bound on the size of possible triples.

## Independent check

The current commit contains the [compressed proof extension](../Independent/Counted.ndjson.zst). Obtain the original solution at the MIT link above or from the [shared proof archive](https://github.com/sapinedamo/Witt_ABC_Lean/releases/download/v0.3.0/Witt_ABC_Lean-0.3.0-proofs.zip). Put the compressed file at `tmp/Bounds11/solution.ndjson.zst`. The replay also accepts `tmp/AAC4/solution.ndjson.zst`. With Python 3.11 or newer and Nanoda from Lean 4.36.0, run

```sh
python -m pip install zstandard
python Scripts/Verification/compose_counted.py --replay-only --checker /path/to/nanoda_bin
```

The checker receives the upstream stream followed by the extension and starts with an empty environment. The [configuration](../Independent/nanoda_counted.json) rejects every axiom outside `propext`, `Classical.choice` and `Quot.sound`. The [transcript](../Logs/CountedNanoda.txt) reports **138,295 declarations checked with no errors**, including all ten final applications. No local producer output or GPU is needed for this check.

For the Lean sources use the pinned toolchain and Mathlib revision. Run

```sh
lake build
lake env lean Tests/Counted.lean
lake env leanchecker -v WittABC.Project11
lake env leanchecker -v WittABC.Campana
```

The [build](../Logs/CountedBuild.txt), [axiom queries](../Logs/CountedAxioms.txt) and [module replay](../Logs/CountedReplay.txt) concern the local files. To regenerate the extension in a separate checkout after building, use a Lean 4.34.1 compatible lean4export and the same upstream file. This command regenerates the proof, manifest and log, then checks the result.

```sh
python Scripts/Verification/compose_counted.py --exporter /path/to/lean4export --checker /path/to/nanoda_bin
```

The proof uses neither the cubic radical estimate nor a Gaussian comparison. For stronger signatures a separate [two-root proof](https://github.com/sapinedamo/fermat-powerful-lean/blob/2f34d5917fff29afd71f2371bf80c4d90eca372c/FULL_PAIRS.md) gives much smaller bounds using the cyclic comparison. The two approaches have different ranges of application.
