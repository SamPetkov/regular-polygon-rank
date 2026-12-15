# How to reproduce the polygon bounds

Samuil Petkov · 15 December 2026

A lift with nine facets would have to survive a series of tests. The supplied data describe the possible combinatorial types and the boundary cycles that remain after enumeration. There are two separate questions. Does a listed cycle pass the determinant test? Could a cycle be missing from the list? The short Python checks address the witnesses. The second question also requires the geometric reductions in the paper and the complete enumeration.

## Check the data first

Run these commands from this directory. The programs use the Python 3.10+ standard library.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B -O src/check_polytope_catalog_alignment.py
python3 -I -B -O data/verify_nr01_certificates.py
```

The [alignment checker](src/check_polytope_catalog_alignment.py) recomputes the facets of all 322 rational realizations using integer determinants. It compares their vertex labels and facet sets with the solver inputs. It also checks the explicit correspondence between the order-24 support pattern and the surviving cycle on sphere 146.

The [paper verifier](data/verify_nr01_certificates.py) checks the upper-bound identities for orders 25 through 32 and the order-24 control, the rational realizations and Gale transforms, and the signs used in the determinant inequalities. It checks all 395 supplied order-29 cycles, including their embeddings, and 22,910 ways of dropping one vertex and one edge. The file [exact_cycles_29.txt](data/exact_cycles_29.txt) includes the embedding information. The [solver output](data/cycles_poly_L29.txt) records the canonical cycles.

## Repeat the searches

Use Linux with Bash, GNU core utilities, Make, awk, grep, GCC and g++ with C++17 and OpenMP. Download the source archives of [CaDiCaL 2.1.2](https://github.com/arminbiere/cadical/releases/tag/rel-2.1.2) and [Kissat 4.0.2](https://github.com/arminbiere/kissat/releases/tag/rel-4.0.2) separately. The following example assumes that the two archives are in the current directory and that the work directory is new.

```bash
set -e
work=$(mktemp -d)
printf 'Work directory is %s\n' "$work"
tar -xzf cadical-rel-2.1.2.tar.gz -C "$work"
tar -xzf kissat-rel-4.0.2.tar.gz -C "$work"
(cd "$work/cadical-rel-2.1.2" && ./configure && make -j4)
(cd "$work/kissat-rel-4.0.2" && ./configure && make -j4)
OMP_NUM_THREADS=4 bash run_exact_procida.sh "$work"
```

The [launcher](run_exact_procida.sh) creates `replay/` under the work directory. All generated files stay there. For another run, use a fresh work directory with both solvers built in it. The launcher arranges the source files in the relative directories that the C++ includes and Python file readers expect. Running all the sources in one flat directory would break those paths.

The folders `replay/replay-logs/` and `replay/exact_rerun/` contain the logs and the survivor files. Inspect the cap flags as well as the final counts. The older search scripts use assertions, so the launcher clears `PYTHONOPTIMIZE`.

| Stage | Expected result |
|---|---|
| Enumerate spheres | 1,296 simplicial 3-spheres and 337 simplicial 4-spheres on nine vertices |
| Audit the dimension-four input | 11,664 vertex links, 41,664 edge links and vanishing first homology over $\mathbb F_2$ for all 1,296 complexes |
| Test the dimension-four obstruction | 33,170 modular checks over two passes, with no failures. The order-16 control remains feasible |
| Filter by Gale data | 322 selected types with the same identifiers and facet counts. The particular Gale witnesses can differ |
| Test length 30 | Kissat and CaDiCaL exclude a single cycle for each of the 139 eligible spheres |
| Enumerate polytopal cycles | [395 at length 29](data/cycles_poly_L29.txt), [6,844 at length 28](data/cycles_poly_L28.txt) and [61,214 at length 27](data/cycles_poly_L27.txt). The launcher compares all three files byte for byte |
| Test the limiting pairs | No survivors for the 15 pairs $25\le n\le L\le29$. One survivor on sphere 146 for the order-24 control |

The [additional check](src/check_3manifolds.py) tests that each edge link is one cycle and computes the first Betti number by reducing triangle boundaries over $\mathbb F_2$. A vanishing first Betti number alone cannot identify a 3-sphere. The [sphere generator](src/enum_spheres_fast.cpp) starts from the boundary of a simplex and uses bistellar moves. The [vertex-link audit](src/audit_d4_and_s16.py) checks the links and pairwise non-isomorphism.

The launcher regenerates [the sign table](src/exact_sign_tables.hpp) and compares it with the supplied header before running the [exact tests](src/run_portable.sh). The positivity flag covers every congruence-compatible tuple. The full three-way sign is required only on the admissible domain described in the [generator](src/gen_exact_signs.py). Numerical diagnostics printed during enumeration play no role in the exact determinant comparisons.

## What the log establishes

The [archived log](exact_rerun_log.txt) records the earlier dimension-four checks, the controls and the 15 limiting pairs. It omits local account and machine labels. The launcher compares 26 outcome records with this log. Timings and intermediate solver statistics may vary. The earlier log does not cover sphere generation, the length-30 searches, the three cycle enumerations or the added edge-link check. Replaying these computations requires the commands above. SAT conclusions still rely on the solver implementations. This directory contains no independent DRAT or LRAT certificates.

The original solvers, data and paper verifier were prepared with AI assistance. The public bundle preserves the numerical inputs and source files from the December 15 revision. It adds a portable launcher and the edge-link and homology check. The [manifest](SHA256SUMS.txt) covers every file in this directory except itself.
