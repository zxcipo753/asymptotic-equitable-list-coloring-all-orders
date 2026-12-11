# Equitable list coloring with square-root surplus at every order

Qian Peng and Peiwei Wu · December 12, 2026 · MSC 05C15

For a finite simple graph of order $n$ and maximum degree at most $r$, equitable $k$-choosability requires a proper coloring from every assignment of $k$-element lists, with at most $s=\lceil n/k\rceil$ occurrences of each name. The capacity is computed for the actual list size. [Manuscript (PDF)](manuscript/asymptotic_equitable_list_coloring_all_orders.pdf) · [TeX source](manuscript/asymptotic_equitable_list_coloring_all_orders.tex)

## Results

1. **High reachability.** In an edge-minimal counterexample to equitable $k$-choosability with $s\ge3$, $r\ge1$, and $k=r+1+g$ for $g\ge0$, every extremal nearly equitable coloring satisfies $b+b'<r$. Here $b$ counts the inaccessible classes and $b'$ counts those reachable from the excess class. The coloring first maximizes the number of nonempty short classes and then the number of vertices in accessible classes.
2. **All orders.** Each of $k\ge\lceil19r/18\rceil$, $k\ge1+\lceil21r/20\rceil$, and $k\ge r+1+\lceil(17+\sqrt{48r+481})/6\rceil$ suffices for ordinary equitable $k$-choosability at every $r\ge1$ and $n\ge1$. The third threshold is $r+(2/\sqrt3)\sqrt r+O(1)$. For each $\varepsilon>0$, $k\ge(1+\varepsilon)r+8+1/(3\varepsilon)$ suffices. Identical lists on $K_{r+1}$ give the lower bound of one for the infimum of the affine coefficients.
3. **Exact threshold through degree 21.** For $1\le r\le21$, every $k\ge r+1$ suffices at every order. The new exact degrees are $11\le r\le21$. Peng and Wu had proved the case $r=8$, and Wu and Peng the cases $r=9,10$. The uniform certificate covers all degrees from 1 through 21. [Degree eight, Theorem 1](https://doi.org/10.5281/zenodo.25036382) · [Degrees nine and ten, Theorem 1](https://doi.org/10.5281/zenodo.25087613)
4. **Limitation at zero surplus.** At $(r,k)=(4031,4032)$ three paths with 13, 13 and 3 edges admit 53,984 marked incidences on one independent transversal. The unit-charge slack is 42,970 and the adaptive-transfer slack is $4823/9$ even with every edge dominated. The construction specifies scalar receiving capacities. The Kostochka–Pelsmajer–West conjecture remains open at unrestricted degree.

The linear-order preprint gives $k\ge r+1+\lceil\eta r\rceil$ at capacity $s\ge\lceil(1+2\eta)/(4\eta^2)\rceil$ for $0<\eta\le1$ in Corollary 2. Its Corollary 4 already gives $k=r+1+\lceil\sqrt r\rceil$ under an order lower bound of size $O(r^2)$. At arbitrary order, Peng and Wu obtained limiting coefficient one with surplus $O\bigl(r(\log\log\log r/\log\log r)^{1/4}\bigr)$ for sufficiently large $r$. [Linear-order result](https://doi.org/10.5281/zenodo.25008730) · [Arbitrary-order result, Theorems 1 and 2](https://doi.org/10.5281/zenodo.25010591)

The closest unrestricted result is Peng and Wu's Theorem 1 on strong equity. In that theorem write $n=qk+b$ with $1\le b\le k$. For sufficiently large $r$, lists of size $k\ge r+C r^{17/18}(\log r)^{1/18}$ admit a proper coloring with at most $q+1=\lceil n/k\rceil$ vertices of each color and at most $b$ colors attaining the ceiling. This implies ordinary equitable $k$-choosability at the same polynomial threshold. A separate strong-equity result reaches $k\ge\max\{k_0,r+1\}$ under density, clique or fractional coloring assumptions on each color support. [Polynomial-surplus result, Theorem 1](https://doi.org/10.5281/zenodo.25017055) · [Color-support result, Theorem 1](https://doi.org/10.5281/zenodo.25041708)

Both unrestricted predecessors give limiting coefficient one for sufficiently large degree, with an unspecified cutoff. Theorem 2 lowers the all-orders surplus exponent for ordinary equity from $17/18$ to $1/2$ and gives explicit affine bounds for every $r\ge1$ and $n\ge1$. Its deterministic elementary proof uses the accessible-class forest and mixed payments of Kierstead and Kostochka. A matching of genuinely dominated children lets us count their edges at the short classes. [Kierstead–Kostochka](https://doi.org/10.1002/jgt.21710)

## Reproduction

Run from the repository root with Python 3.8 or later and Tectonic. Both Python modes run the complete verifier. Each successful run atomically replaces the same certificate. The two checksum lines should agree. The PDF build uses a fixed timestamp of midnight UTC on the manuscript date. Two builds with Tectonic 0.17.0 and the same TeX bundle produced identical PDFs.

```sh
python3 -W error -I -B scripts/verify_all_delta.py
shasum -a 256 verification/all_delta_verification.json
python3 -O -W error -I -B scripts/verify_all_delta.py
shasum -a 256 verification/all_delta_verification.json
export SOURCE_DATE_EPOCH=1797033600
tectonic --keep-logs --outdir manuscript manuscript/asymptotic_equitable_list_coloring_all_orders.tex
```

The vertex exchanges, reverse count and unbounded degree ranges have analytic proofs. Lemma 7.2 uses exact component and matching recurrences for $1\le g\le15$. Its last component test receives 148 tuples at $g=1$, eight at $g=2$, and none at larger surpluses in the strip. The unit-charge bound (E) enters this positive-surplus proof and is evaluated in Theorem 4.

At $g=0$, Lemma 8.2 exhausts 147 triples $(r,b,b')$. Each row below counts exclusions at the first applicable test.

| Objects tested | Exclusions in order | Remaining |
| --- | --- | ---: |
| 84,009 rooted-forest shapes with parameters | 1,363 singleton Hall, 253 empty initial $x$-interval, 1,428 short capacity, 79,345 static signed-transfer tests | 1,620 shapes |
| 5,138 positive supports on those shapes | 2,402 support-specific short-capacity exclusions | 2,736 supports for the $x$-interval |
| 3,790 feasible pairs of a support and an integer $x$ | 3,774 ordinary recurrence (I), 16 simultaneous short-empty recurrence | 0 visits |

The verifier uses only the standard library, integers and exact fractions. It checks its source for assertions, floating-point literals and true division. There is no Lean 4 formalization.

## Files

| File | Contents |
| --- | --- |
| [Manuscript](manuscript/asymptotic_equitable_list_coloring_all_orders.pdf) | Paper, including the two figures and the proofs of Hall and Hajnal–Szemerédi |
| [LaTeX](manuscript/asymptotic_equitable_list_coloring_all_orders.tex) | Self-contained source with native TikZ figures |
| [Verifier](scripts/verify_all_delta.py) | Both finite certificates, the polynomial and matching checks, and the three-path construction |
| [Certificate](verification/all_delta_verification.json) | Counts by degree and surplus, exact coefficients and obstruction margins |
| [Citation](CITATION.cff) · [Deposit metadata](.zenodo.json) | Author identifiers, corresponding author in the citation file, and release metadata |
| [License](LICENSE) | CC BY 4.0 for the manuscript and figures, MIT for the verification code |

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
