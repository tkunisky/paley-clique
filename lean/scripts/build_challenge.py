#!/usr/bin/env python3
"""Generate or check PaleyChallenges/Challenge.lean and PaleyChallenges/Solution.lean.

Usage:
  python3 scripts/build_challenge.py          # write Challenge.lean and Solution.lean
  python3 scripts/build_challenge.py --check  # fail if either file is out of date
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "PaleyChallenges"

DEFS = [
    "Paley/Frozen/Defs/PaleyGraph.lean",
    "Paley/Frozen/Defs/PaleyCliqueConst.lean",
    "Paley/Frozen/Defs/ProjConferenceMatrix.lean",
    "Paley/Frozen/Defs/IndepLocalization.lean",
    "Paley/Frozen/Defs/KestenMcKayDensity.lean",
    "Paley/Frozen/Defs/MellinAdjEig.lean",
    "Paley/Frozen/Defs/MellinSignedSum.lean",
    "Paley/Frozen/Defs/JacobiPhase.lean",
]

THMS = [
    ("Paley/Frozen/Theorems/Main.lean", "main", "_root_.Paley.main"),
    ("Paley/Frozen/Theorems/Main.lean", "main_c59395", "_root_.Paley.main_c59395"),
    ("Paley/Higher/BlendCliqueBound.lean", "paleyCliqueConst_lt_c583", "_root_.Paley.paleyCliqueConst_lt_c583"),
    ("Paley/Higher/ProductCliqueBound.lean", "paleyCliqueConst_lt_c58485", "_root_.Paley.paleyCliqueConst_lt_c58485"),
    ("Paley/Frozen/Theorems/Bound_c70711_HansonPetridis.lean", "cliqueBound_c70711_hansonPetridis", "_root_.Paley.cliqueBound_c70711_hansonPetridis"),
    ("Paley/Frozen/Theorems/WeakSpectralPseudorandomness.lean", "weak_spectral_pseudorandomness", "_root_.Paley.weak_spectral_pseudorandomness"),
    ("Paley/Frozen/Theorems/RichProjectivities.lean", "rich_projectivities", "_root_.Paley.rich_projectivities"),
    ("Paley/Frozen/Theorems/PureMellinLaw.lean", "pure_mellin_law", "_root_.Paley.pure_mellin_law"),
    ("Paley/Frozen/Theorems/NecklaceEstimate.lean", "necklace_estimate", "_root_.Paley.necklace_estimate"),
    ("Paley/Frozen/Theorems/MellinMarginal.lean", "mellin_marginal", "_root_.Paley.mellin_marginal"),
]

MATHLIB_IMPORTS = [
    "Mathlib.Algebra.Group.Pointwise.Set.Basic",
    "Mathlib.Algebra.MvPolynomial.Basic",
    "Mathlib.Analysis.Matrix.Spectrum",
    "Mathlib.Analysis.Real.Sqrt",
    "Mathlib.Analysis.SpecialFunctions.Pow.Real",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "Mathlib.Basic.Complex.Basic",
    "Mathlib.Combinatorics.SimpleGraph.AdjMatrix",
    "Mathlib.Combinatorics.SimpleGraph.Basic",
    "Mathlib.Combinatorics.SimpleGraph.Clique",
    "Mathlib.Combinatorics.SimpleGraph.Maps",
    "Mathlib.Data.EReal.Basic",
    "Mathlib.Data.Finset.Basic",
    "Mathlib.Data.Set.Card",
    "Mathlib.Data.ZMod.Basic",
    "Mathlib.FieldTheory.Finite.Basic",
    "Mathlib.LinearAlgebra.Matrix.Determinant.Basic",
    "Mathlib.LinearAlgebra.Projectivization.Action",
    "Mathlib.LinearAlgebra.Projectivization.Cardinality",
    "Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic",
    "Mathlib.NumberTheory.JacobiSum.Basic",
    "Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic",
    "Mathlib.NumberTheory.MulChar.Duality",
    "Mathlib.RingTheory.Polynomial.Chebyshev",
    "Mathlib.Topology.ContinuousMap.Bounded.Basic",
]

HEADER = """/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
"""


def extract_def(path: str):
    lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith(("/--", "def ", "noncomputable def ")))
    end = next(i for i, l in enumerate(lines) if l.startswith("end Paley"))
    body = list(lines[start:end])
    while body and not body[-1].strip():
        body.pop()
    return "\n".join(body)


def extract_thm_sig(path: str, name: str):
    """Extract full theorem signature up to its top-level `:=`, skipping internal `let`/`letI ... :=` binders."""
    lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
    idx = next(i for i, l in enumerate(lines) if re.match(rf"^theorem\s+{re.escape(name)}\b", l))
    start = idx
    if idx > 0 and lines[idx - 1].strip().endswith("-/"):
        j = idx - 1
        while j >= 0 and not lines[j].lstrip().startswith("/--"):
            j -= 1
        if j >= 0 and lines[j].lstrip().startswith("/--"):
            start = j
    # Find end of this theorem declaration (next top-level declaration or `end Paley`)
    decl_end = next(
        i for i in range(idx + 1, len(lines))
        if re.match(r"^(?:theorem\s+|lemma\s+|def\s+|/--|end\s+Paley\b)", lines[i])
    )
    # Find the LAST line ending in `:=` that is NOT a `let`/`letI` binder line
    candidates = [
        i for i in range(idx, decl_end)
        if lines[i].rstrip().endswith(":=")
        and not re.match(r"^\s*letI?\b", lines[i])
    ]
    if not candidates:
        raise RuntimeError(f"{path}:{name}: could not locate theorem `:=`")
    sig_end = candidates[-1]
    return "\n".join(lines[start:sig_end + 1])


def render(solution: bool) -> str:
    def_imports = [p[:-5].replace("/", ".") for p in DEFS]
    thms = [(name, extract_thm_sig(p, name), lib) for p, name, lib in THMS]
    sol_imports = sorted({p[:-5].replace("/", ".") for p, _, _ in THMS})
    out = [HEADER.rstrip("\n") + "\n"]
    out += [f"public import {m}" for m in MATHLIB_IMPORTS]
    out += [f"public import {m}" for m in def_imports]
    if solution:
        out += [f"public import {m}" for m in sol_imports]
    out.append("")
    if solution:
        out.append("""/-!
# Solution: Paley graph clique number bounds

Imports the same Mathlib-only definitions (`Paley.Frozen.Defs.*`) as `Challenge.lean` and proves
each of the ten headline theorems by applying the corresponding theorem from `Paley`.
Generated by `scripts/build_challenge.py`.
-/
""")
    else:
        names = "\n".join(f"- `{n}`" for n, _, _ in thms)
        out.append(f"""/-!
# Challenge: Paley graph clique number bounds

Standalone Mathlib-only statements of the ten headline theorems proved in `Paley`:

{names}

Imports only Mathlib and the eight standalone Mathlib-only definitions in `Paley.Frozen.Defs.*`
(zero `Paley` proof modules, zero `WeilConjectures`). Only this file contains deliberate `sorry`
proofs; `Solution.lean` discharges each statement from the library and `leanprover/comparator`
checks that definitions and statements match and replays proofs in NanoDa.
Generated by `scripts/build_challenge.py`.
-/
""")
    out.append("/-! ## Theorems -/\n\npublic section\n\nnamespace Paley.Challenge\n\n"
               "open Paley\n"
               "open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise\n")
    for _, sig, lib in thms:
        out.append(sig + "\n  " + (f"by exact {lib}" if solution else "sorry") + "\n")
    out.append("end Paley.Challenge\n\nend\n")
    return "\n".join(out)


def main() -> int:
    check = sys.argv[1:] == ["--check"]
    if sys.argv[1:] not in ([], ["--check"]):
        print(__doc__)
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    stale = []
    for fname, sol in (("Challenge.lean", False), ("Solution.lean", True)):
        text = render(sol)
        path = OUT / fname
        if check:
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                stale.append(fname)
        else:
            path.write_text(text, encoding="utf-8")
    for fname in stale:
        print(f"FAIL PaleyChallenges/{fname} is out of date; run scripts/build_challenge.py")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
