# Exact Nonnegative Rank of Regular n-Gon Slack Matrices for 25 ≤ n ≤ 32

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 46 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

**[Samuil Petkov](https://orcid.org/0009-0009-9889-253X)**  
Department of Physics, École normale supérieure, Université PSL, Paris, France

**[December 15 reproduction files](repro_bundle/).** The revised bundle includes the three cycle lists, a check of the vertex labels for all 322 polytopes and the revised paper verifier. Its [instructions](repro_bundle/README.md) use the local [manifest](repro_bundle/SHA256SUMS.txt). The commands below refer to the December 14 files.

This repository accompanies the manuscript of December 14, 2026. It contains the [paper's witnesses](paper/anc/), [solver sources and inputs](solver/), and [verification records](checks/).

For the slack matrix $S_n$ of the regular $n$-gon, the paper reports $\mathrm{rank}_{+}(S_n)=10$ for $25\leq n\leq32$. In other words, the smallest inner dimension of a factorization $S_n=WH$ with both factors entrywise nonnegative is ten.

**What you can verify here.** Python checks the ten-dimensional factorizations and specific lower-bound witnesses. Establishing that the lower-bound searches cover every case also requires the geometric argument in the paper and the C++ and SAT computations. We reran the Python checks and the three C++ tests below when preparing this repository. We did not repeat the full search. The SAT exclusion still lacks a standalone DRAT or LRAT proof trace.

<!-- mathematical-illustration -->
## Can nine facets cast a regular 30-sided shadow?

A polygon can be the shadow of a higher-dimensional shape with surprisingly few flat faces, called facets. For each edge, write a row of distances from its line to all the vertices. This **slack matrix** has two zeros per row, one at each endpoint. Build a layer by assigning nonnegative weights to edges and vertices, then multiplying the two weights in each cell. By Yannakakis’s theorem, the minimum number of layers that add up to the matrix equals the minimum facet count.

For the regular 30-gon, ten layers suffice. The paper’s geometric argument and computer searches rule out nine. In fact, every convex 30-gon needs at least ten facets. The paper settles the regular cases from 25 through 30, leaving 33 as the first open order.

![Two strips of weights produce one matrix at a time as ten layers add up to the regular 30-gon’s slack matrix.](docs/intuition/motion.gif)

The animation illustrates the upper bound of Vandaele, Gillis and Glineur with brightness scaled separately for each layer and a fixed scale for the sum. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## How the lower bound works

If a factorization of inner dimension at most nine existed, the polygon could be obtained by projecting a higher-dimensional polytope with at most nine facets. The paper reduces the relevant dimensions to four and five.

* In dimension four, a modular computation tests the equations that the candidate projections must satisfy.
* In dimension five, the search uses 322 combinatorial types of simplicial polytopes on nine vertices. A SAT calculation rules out a projected boundary of length 30. This bounds the number of vertices in a planar projection by 29.
* For orders 25 through 29, a projection with $L$ boundary vertices can lose vertices in the limit. The paper derives a determinant inequality that persists under this degeneration. The exact tests examine the 15 pairs $25\leq n\leq L\leq29$. A violation excludes the candidate.

The distinction between checking a list and proving it exhaustive matters here. For example, Python checks that all 395 supplied cycles of length 29 are distinct, occur in the catalog and fail the determinant test. The separate search determines whether any other such cycle exists.

## Run the Python checks

Use Python 3.10 or later from the repository root. Both commands use only the standard library. The second runs the sign-table generator in a temporary directory.

~~~sh
python3 -I -B -O paper/anc/verify_nr01_certificates.py
python3 -I -B -O check_inputs.py
~~~

The [paper verifier](paper/anc/verify_nr01_certificates.py) checks 6,540 polynomial identities and nonnegativity for the eight upper bounds, the 322 rational realizations, determinant signs for orders 24 through 29 and an order-24 positive control. It tests the 395 cycles at order 29 and all 22,910 choices of a dropped vertex and edge at order 28. See the runs [with](checks/verifier-optimized.txt) and [without](checks/verifier.txt) Python optimization.

The [input comparison](check_inputs.py) checks [SHA256SUMS](SHA256SUMS) before reading the solver data. It compares all 322 identifiers and facet sets, the 395 cycles and all 113,049 determinant signs with the paper verifier. It also regenerates the [C++ header](solver/exact_rerun/exact_sign_tables.hpp) byte for byte. See the [comparison results](checks/input-comparison.txt). Keep generated files outside `solver/` and `paper/anc/` so the manifest continues to match.

## Repeat the short C++ checks

These tests use g++ with C++17 and require no SAT solver. The order-16 control should remain feasible. Both cycle tests should report zero survivors. See the [recorded results](checks/cpp-controls.txt).

~~~sh
mkdir -p build
g++ -std=c++17 -O2 solver/test_s16_control.cpp -o build/control
g++ -std=c++17 -O2 solver/exact_rerun/verify_cycles_exact.cpp -o build/cycles
./build/control
./build/cycles 29 29 solver/cycles_poly_L29.txt
./build/cycles 29 28 solver/cycles_poly_L29.txt
~~~

## Rebuild the full search on Linux

Use Bash, Python 3, GNU core utilities, awk, grep, Make, GCC and g++ with C++17 and OpenMP. Obtain the source distributions of [CaDiCaL 2.1.2](https://github.com/arminbiere/cadical/releases/tag/rel-2.1.2) and [Kissat 4.0.2](https://github.com/arminbiere/kissat/releases/tag/rel-4.0.2) separately. The following commands assume that the two source tarballs are in the repository root and that `work/` does not exist. Use a fresh directory for each run because enumeration replaces some of the input files.

~~~bash
set -e
mkdir work
cp -R solver/. work/
tar -xzf cadical-rel-2.1.2.tar.gz -C work
tar -xzf kissat-rel-4.0.2.tar.gz -C work
(cd work/cadical-rel-2.1.2 && ./configure && make -j4)
(cd work/kissat-rel-4.0.2 && ./configure && make -j4)
OMP_NUM_THREADS=4 bash replay.sh work
~~~

The [replay script](replay.sh) expects `work/cadical-rel-2.1.2/src/cadical.hpp`, `work/cadical-rel-2.1.2/build/libcadical.a` and `work/kissat-rel-4.0.2/build/kissat`. It turns Python assertions on for the older audit scripts. The search can take substantial time. Inspect `work/replay-logs/` if a solver times out, reaches a cap or produces a different count.

| Stage | Expected result |
| --- | --- |
| [Enumerate spheres](solver/enum_spheres_fast.cpp) and [select Gale data](solver/dump_gale_322.cpp) | 337 candidate four-spheres on nine vertices, 322 selected types |
| Test length 30 with [Kissat](solver/audit_n30.py) and [CaDiCaL](solver/enum_cycles_cadical.cpp) | All 139 eligible cases infeasible |
| [Enumerate the shorter cycles](solver/enum_cycles_v2.cpp) | 395 of length 29, 6,844 of length 28 and 61,214 of length 27 |
| [Check the dimension-four obstruction](solver/d4v9_certify.cpp) | 33,170 modular checks with no failures |
| [Run the exact tests](solver/exact_rerun/run_portable.sh) | One survivor for the order-24 control, none for the 15 target pairs |

The [historical run log](solver/exact_rerun/exact_rerun_log.txt) records the dimension-four checks and the exact tests on the enumerated cycles. The original logs for the length-30 SAT runs and the preceding cycle enumerations were unavailable. The replay script rebuilds those stages and compares the subsequent outcomes with the historical log. Runtime and intermediate SAT statistics may vary.

The [exact solver directory](solver/exact_rerun/) contains the integer sign generator, the cycle and dropped-vertex tests, and the SAT search with iterative refinement. Earlier numerical experiments, including `rbr_sa_nmf.cpp` and `cert_n29_witnesses.json`, remain available for inspection. The exact tests do not rely on their floating-point conclusions.

## File provenance

The C++ and Python solver sources, header and input data were extracted from the author's archives and checked against their original hashes. The three files in `paper/anc/` are unchanged. The portable shell runner uses paths relative to its own directory and honors the thread count set by the caller. The historical log omits the original account and machine labels. The release manifest covers the solver tree, paper witnesses and two root scripts.
