# CycleCut

**Orienteering on a directed cycle with one or two time windows** · Research preprint · 5 December 2026

[Paper (PDF)](paper/CycleCut.pdf) · [LaTeX](paper/CycleCut.tex) · [中文说明](README.zh-CN.md) · [Prior work](LITERATURE.md) · [Verification log](verification.txt)

A vehicle follows a one-way cycle. It may wait, revisit vertices and stop anywhere. Each vertex pays at most once, even if the vehicle passes it on many laps. All windows are known at departure and service is instantaneous.

Buchin, Hagedoorn, Li and Rehs [asked whether exact single-window optimization on this graph is hard](https://arxiv.org/abs/2410.12401). We propose a polynomial algorithm. If the walk misses a connected window, exactly one gap between successive visits contains it, counting the gaps before the first and after the last visit. A directed cut charges that gap once. The optimum equals total available reward minus minimum cut capacity.

| Allowed service times per vertex | Can all vertices be served? | Maximize reward |
| --- | --- | --- |
| One closed interval | Polynomial, previously known | Polynomial, one minimum cut |
| At most two instants | Polynomial by 2-SAT | Strongly NP-hard |
| Two disjoint closed intervals of width one | Strongly NP-complete | Strongly NP-hard |

The first row allows nonnegative rational travel times and rewards. The last two rows use unit travel times. Hardness already holds for unit rewards. The cut has O(n² log(2n)) vertices and arcs. Solving it takes additional time. The width-one boundary assumes integral starts and unit travel. With rational starts on a continuous clock even arbitrarily short fixed positive rational widths up to one suffice for coverage hardness.

## Try the single-window solver

From this directory run

```sh
PYTHONPATH=python python3 - <<'PY'
from cycle import solve
value, served, walk = solve([1, 1, 1], [(6, 6), (1, 1), (2, 2)], [5, 6, 7])
assert (value, served) == (18, [0, 1, 2])
print(value, served, walk)
PY
```

Inputs are integer edge times, nonempty closed integer windows clipped to the horizon, and nonnegative integer rewards in vertex order. Scale rational times and rewards separately before calling. The solver starts at vertex 0 at time 0 and uses the latest deadline as its horizon. Each walk entry gives vertex, arrival and end of stay. The example returns to vertex 0 to earn its reward. This is an offline reference implementation for a fixed direction of travel.

## Reproduce the checks

Install Python 3.10+ and Lean 4.19.0. Both use only their standard libraries. Run `sh check.sh` at the repository root. With elan the version file in `proofs/` selects Lean. The script recompiles all six modules, prints theorem dependencies, then runs the Python checks with assertions enabled. To rebuild the paper separately run `cd paper && tectonic CycleCut.tex`.

| Files | Scope |
| --- | --- |
| [Core](proofs/Core.lean), [Cycle](proofs/Cycle.lean) | Integer walks, unique gap, dense cut equivalence and optimal recovery. See `ringDecision` and `ringRecovery`. |
| [Windows](proofs/Windows.lean), [Layout](proofs/Layout.lean), [Route](proofs/Route.lean) | Width-one construction from 3-CNF. `fullIff` uses a permutation of service events with travel inequalities. |
| [Guards](proofs/Guards.lean) | Local inequalities in the two-instant optimization reduction. |
| [Solver and checks](python/) | Sparse cut solver, independent small-instance comparisons, reduction tests, rational order enumeration and flow certificates. |

The sparse network, rational extension, full approximation and complexity arguments, and executable solver have no end-to-end Lean proof. Test families overlap. See Sections 11–12 for the precise boundaries. No external peer review or priority determination has taken place. AI assistance was used extensively in developing the arguments, code, formal proofs and manuscript.
