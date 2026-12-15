# Reproducing the cubic pressure result

## Build and replay

Use Bash, Git and [elan](https://lean-lang.org/install/) on Linux or WSL.
Start from the root of a fresh checkout. The first command uses the network
to fetch dependencies and their compiled cache.

```sh
lake exe cache get
bash verify
LEAN_NUM_THREADS=2 lake env leanchecker -v Cubic
```

[lean-toolchain](lean-toolchain) pins Lean 4.33.1. The [Lake configuration](lakefile.toml)
and [manifest](lake-manifest.json) pin Mathlib at
`db584cd6d46c92f209a44c0f1c829460d327499d` and fix its dependencies.
Run `bash verify` after changes. It builds every imported project module,
scans the sources and prints the public statements and their axiom sets.
The final command independently replays the compiled project declarations
in Lean's kernel. Keep the toolchain and dependency revisions fixed.

The recorded run used Ubuntu 24.04 under WSL with an existing compiled
dependency cache. The revision of each dependency and the Mathlib toolchain
were checked against the pins. The local cache configuration and compiled
files are excluded from the archive. The source files are identical to the
checked ones. All project modules were compiled with `--trust=0` and
`-DwarningAsError=true`. The [build and axiom report](verification/lean.txt)
records a build from a clean copy of the release sources. The
[kernel log](verification/kernel.txt) covers all 23 project modules in the
working copy. Their Lean text agrees with the release after converting line
endings to LF.

The text scan returned no matches. Each of the 48 named declarations in
the report depends on exactly `propext`, `Classical.choice` and `Quot.sound`.
These are Lean's standard propositional extensionality, choice and quotient
principles. No project axiom, proof placeholder or unevaluated physical
hypothesis supplies the pressure equality. No further auxiliary axiom was
reported.

## How the paper maps to Lean

Start at [Cubic.lean](Cubic.lean). The only hypothesis on the real coupling
in `pressure_formula` and `two_angle_limit` is $0\le K$.

1. **Spin sum.** [Base](Cubic/Base.lean) represents a site by a function from
   `Fin 3` to `ZMod N`. A true bit denotes a negative spin.
   [Physical](Cubic/Physical.lean) counts the three positive directions at
   every site, including seams. Its `spinSum` is $Z_N$. Its
   `periodicPressure` is $\log Z_N/N^3$ for positive $N$. The value assigned
   at zero only totalizes a sequence on the natural numbers. The simple
   graph and finite error statements use $N\ge3$.
2. **Angular formula.** `freq` uses directions $0,1,2$ in place of $d-1$.
   `channel` is the two-ended product $D_v$. The incoming wave uses the
   predecessor modulo the side length. [Angle](Cubic/Angle.lean) evaluates
   both integrals with the factor $2\pi$ and inserts the spin at the origin.
   `ratio` divides before `outer` takes the real part and integrates.
   [Kernel](Cubic/Kernel.lean) and `angular_sign` establish the pointwise sign.
3. **No vanishing denominator.** [Disk](Cubic/Disk.lean) proves the required
   open-disk exclusion by contraction. [Field](Cubic/Field.lean) proves the
   translation and derivative identities. [Roots](Cubic/Roots.lean) and
   [Moments](Cubic/Moments.lean) construct the spectrum and both expansions.
   The proof needs only a degree upper bound and reciprocal roots of norm
   at most one. `has_spectrum` in [Finite](Cubic/Finite.lean) supplies
   those data from the actual polynomial.
4. **Zero field.** [Filter](Cubic/Filter.lean) proves coefficient extraction
   and the bound $0\le B_n\le 2$. [Cesaro](Cubic/Cesaro.lean) uses finite
   differences of the weights. [Endpoint](Cubic/Endpoint.lean) passes to
   radius one at fixed volume by summable domination.
5. **Bulk limit.** [Local](Cubic/Local.lean) uses a local spin flip to prove
   exact agreement at all positive moment indices $k<N$. The paper gives
   a connected-support proof. In [Pressure](Cubic/Pressure.lean), index
   $j=0$ is $n=2$ and side $L=3$. In general $n=j+2$ and $L=j+3$.
   The sum through $M$ contains $M-1$ corrections. The same tail $T_M$
   controls the infinite series and, at $M=N$, the finite torus. This
   gives the bound $2T_N$ in equation (16).
6. **Other checks.** [Polynomial](Cubic/Polynomial.lean) gives the polynomial
   degree bound. [FirstTerms](Cubic/FirstTerms.lean) verifies equation (5).
   [Free](Cubic/Free.lean) counts the $3N^2$ deleted bonds and proves that
   the change in pressure is at most $3K/N$.

## Verification boundary

The formal claims cover the pressure and angular display in (1)–(4), the
example (5), the periodic bound (16) and the free limit. These theorems use
exact real and complex operations. No numerical quadrature data are assumed.
The formal development does not certify every sentence of the paper.
The extensions to directional couplings, alternative grids (17)–(18),
magnetization (19)–(20) and the independent high-temperature check are
written arguments. There is no assertion of priority or a critical exponent.

## Rebuild the documents

With TeX Live including New TX, run the following from the project root.
The second pass resolves bookmarks. PDF timestamps may vary.

```sh
cd docs
for file in CubicPressure CubicPressureSingle; do
  pdflatex -no-shell-escape -halt-on-error "$file.tex"
  pdflatex -no-shell-escape -halt-on-error "$file.tex"
done
```

The [paper source](docs/CubicPressure.tex) and [one-page source](docs/CubicPressureSingle.tex)
are self-contained. To check the distributed file bytes on Linux, run
`sha256sum -c SHA256SUMS` at the repository root before rebuilding.
