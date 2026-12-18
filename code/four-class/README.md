# Archived Python/JSON verifiers for the four-class route and Appendix C cone checks

Every bound in Table 1 of the manuscript (Rows 1--25, down to $c_* \lt 0.58300$) is formally
proved and verified directly inside Lean 4's kernel in `lean/Paley/`.
No Python scripts or external certificates are required to verify any Lean-formalized theorem.

This directory archives the standalone Python/JSON verifiers for the alternative **four-sign-class
$\mathrm{SU}(3)/\mathrm{USp}(4)$ route** described in Sections 19--22 (and Appendix F.4--F.8)
and the **higher-rank monodromy cone checks** in Appendix C.
That four-class route relies on higher-rank generalized Sato--Tate laws (Katz's Tannakian
classification) that are not yet formalized in Lean; in `lean/`, Rows 18--23 are proved
unconditionally via the simpler rank-two four-axis signed-cubic route of Section 23, and further
improved to $0.58485$ and $0.58300$ in Sections 23--24.

## Directory layout

- `c59795_vertex_cross/` — Row 18 ($0.59795$, Theorem 19.2)
- `c59760_four_classes/` — Row 19 ($0.59760$, Theorem 19.5)
- `c59650_square_kernel/` — Row 20 ($0.59650$, Theorem 20.3, plus `opp.py` cone check)
- `c59565_square_deg6/` — Intermediate degree-six square check ($0.59565$, Section 20)
- `c59525_square_columns/` — Row 21 ($0.59525$, Theorem 20.4)
- `c59455_fourth_moment/` — Row 22 ($0.59455$, Theorem 21.5)
- `c59395_four_class/` & `c59395_low_interval/` — Four-class $0.59395$ route (Theorem 22.6, Lemma 22.4)
- `phase_inverse/` & `exterior_rank_subtraction/` — Auxiliary phase-inverse and exterior rank-subtraction checks
- `cone_checks_rank2/`, `cone_checks_rank2_small/`, `cone_checks_square/`, `cone_checks_sp4/`, `cone_checks_sl3/`, `cone_checks_cubic/` — Appendix C integer and higher-rank monodromy cone checks
- `lib_*/` — Shared exact-rational replay and polynomial-test libraries

## Requirements

- Python 3.10+
- Python packages: `numpy`, `scipy`, `sympy` (for example, `pip install numpy scipy sympy`).
- A C++ compiler (`g++`), used by `lib_sparse_elimination/sparse.py` to compile `triangle.cpp` on the fly when running `c59395_four_class/minimal_cover.py` or `minimal.py`.

## Example commands

Run with `OPENBLAS_NUM_THREADS=1` from the repository root:

```sh
sha256sum -c code/four-class/c59395_four_class/minimal.sha256
python3 code/four-class/phase_inverse/phase.py
python3 code/four-class/exterior_rank_subtraction/three.py
python3 code/four-class/cone_checks_rank2/check.py
python3 code/four-class/cone_checks_rank2_small/small.py
python3 code/four-class/cone_checks_square/descent.py
python3 code/four-class/cone_checks_sp4/cones.py st
python3 code/four-class/cone_checks_sp4/old.py
python3 code/four-class/cone_checks_sl3/u3cones.py
python3 code/four-class/cone_checks_cubic/u3k3cones.py
python3 code/four-class/c59650_square_kernel/opp.py

OPENBLAS_NUM_THREADS=1 python3 code/four-class/c59795_vertex_cross/replay.py six.json fast
OPENBLAS_NUM_THREADS=1 python3 code/four-class/c59760_four_classes/replay.py six.json fast
OPENBLAS_NUM_THREADS=1 python3 code/four-class/c59650_square_kernel/replay.py four.json fast
OPENBLAS_NUM_THREADS=1 python3 code/four-class/c59525_square_columns/replay.py six.json fast
OPENBLAS_NUM_THREADS=1 python3 code/four-class/c59455_fourth_moment/replay_mega13.py c59455_low.json fast
```
