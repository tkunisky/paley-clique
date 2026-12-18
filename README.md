# The clique number of the Paley graph of sufficiently large prime order $p$ is at most $0.583\sqrt{p}$

<!-- release:start -->
<div align="center">

[![latest: v1](https://img.shields.io/badge/latest-v1-0b7285)](releases/v1/) [![PDF: v1](https://img.shields.io/badge/PDF-v1-0b7285)](releases/v1/paley-clique-v1.pdf) [![timestamps: OpenTimestamps](https://img.shields.io/badge/timestamps-OpenTimestamps-f7931a?logo=bitcoin&logoColor=white)](#checking-a-timestamp) [![Lean: Lean 4.37.0-rc2, standard axioms only](https://img.shields.io/badge/Lean-Lean%204.37.0--rc2%2C%20standard%20axioms%20only-2e7d32)](lean/) [![Hexagon: 2612.03978v1](https://img.shields.io/badge/Hexagon-2612.03978v1-5c4d9a)](https://hexagonmath.org/2612.03978v1)

<sub>Latest: v1 (2026-12-18) · 133 pages · 1 version</sub>

</div>

## Releases

| Version | Date | PDF | OTS | Release | External | Summary |
|---|---|---|---|---|---|---|
| `v1` | 2026-12-18 | [PDF](releases/v1/paley-clique-v1.pdf) | [.ots](releases/v1/paley-clique-v1.pdf.ots) | [v1](https://github.com/tkunisky/paley-clique/releases/tag/v1) | [Hexagon](https://hexagonmath.org/2612.03978v1) | Proves $\omega(G_p) \lt 0.58300\sqrt{p}$ for all sufficiently large primes $p \equiv 1 \pmod{4}$, asymptotically improving on the Hanson–Petridis bound $\omega(G_p) \le (0.70711 + o(1))\sqrt{p}$, fully formalized in Lean 4. |

<details>
<summary>BibTeX (v1)</summary>

```bibtex
@misc{paleyclique2026v1,
  author       = {Dmitriy Kunisky},
  title        = {{The clique number of the Paley graph of sufficiently large prime order $p$ is at most $0.583\sqrt{p}$}},
  year         = {2026},
  howpublished = {Hexagon preprint \texttt{hexagon:2612.03978v1}},
  note         = {Version v1, \url{https://github.com/tkunisky/paley-clique/tree/v1}},
}
```

</details>
<!-- release:end -->

## Overview and scope

For a prime $p \equiv 1 \pmod 4$, let $G_p$ be the Paley graph on $\mathbb{F}_p$, where distinct vertices $x, y \in \mathbb{F}_p$ are adjacent when $x - y$ is a nonzero square.
We prove that the asymptotic Paley clique constant satisfies

$$
c_* = \limsup_{\substack{p \equiv 1 \pmod 4 \\ p \text{ prime}}} \frac{\omega(G_p)}{\sqrt{p}} \lt 0.58300,
$$

and hence $\omega(G_p) \lt 0.58300\,\sqrt{p}$ for all sufficiently large primes $p \equiv 1 \pmod 4$.
This asymptotically improves on the Hanson–Petridis bound $\omega(G_p) \le (0.70711 + o(1))\sqrt{p}$.

The manuscript ([`releases/v1/paley-clique-v1.pdf`](releases/v1/paley-clique-v1.pdf)) presents the complete proof and links every formalized theorem, proposition, and lemma in footnotes to its exact Lean 4 declaration.
See [`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) for a detailed comparison between the manuscript exposition and the Lean 4 formalization.

## Verification and AI provenance

This project was developed with a multi-agent AI research and formalization system built and directed by Dmitriy Kunisky.
The mathematical theorems listed below are **fully machine-checked in Lean 4** (using Mathlib4 and `formal-arithmetic-geometry/weil-conjectures`), with zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
No external numerical files or solvers are required to verify the Lean proofs.
For completeness, [`code/four-class/`](code/four-class/README.md) archives the standalone Python/JSON verifiers for the alternative unformalized four-class $\mathrm{SU}(3)/\mathrm{USp}(4)$ route of Sections 19--22 and the higher-rank cone checks of Appendix C.
The prose of the manuscript (outside the human-edited abstract, introduction, and "Orchestrator's notes" in Appendix A) is largely AI-drafted; confidence in the proved theorems rests on the Lean 4 kernel (and can also be checked independently with `leanprover/comparator` and NanoDa).

### Key Lean entry points

All Lean 4 code lives in `lean/` (1,425 files, 880,603 lines: 516,317 lines of proof/definition code and 364,286 lines of kernel-checked rational/integer certificate data).

```lean
import Paley

#check Paley.main                            -- Theorem 1.1 (eventual): omega(G_p) < 0.58300 * sqrt(p)
#check Paley.paleyCliqueConst_lt_c583        -- Theorem 24.4: c_* < 583 / 1000 = 0.58300
#check Paley.paleyCliqueConst_lt_c58485      -- Theorem 23.5: c_* < 11697 / 20000 = 0.58485
#check Paley.main_c59395                     -- Theorem 23.3 (eventual): omega(G_p) <= 0.59395 * sqrt(p)
#check Paley.weak_spectral_pseudorandomness  -- Theorem 1.2
#check Paley.rich_projectivities             -- Theorem 1.3
#check Paley.pure_mellin_law                 -- Theorem 1.4
#check Paley.necklace_estimate               -- Theorem 3.1
#check Paley.mellin_marginal                 -- Lemma 9.1
#check Paley.openWordCancellation            -- Theorem 14.1
#check Paley.fourAxisOpenWord                -- Theorem 23.1
#check Paley.sixAxisOpenWord                 -- Theorem 24.1
```

### Building and checking locally

The formalization pins [Lean `v4.37.0-rc2`](lean/lean-toolchain), Mathlib4, and `formal-arithmetic-geometry/weil-conjectures` (`3b6ea4cf`) in [`lean/lake-manifest.json`](lean/lake-manifest.json).
Because compiling `weil-conjectures` and all 1,425 `Paley` modules exceeds standard hosted GitHub Actions runner limits, hosted Lean CI is omitted; build and verify locally from `lean/`:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=4 lake build Paley
lake env lean scripts/AxiomsAudit.lean > .lake/axioms.log
python3 scripts/check_axioms.py .lake/axioms.log scripts/AxiomsAudit.lean
```

Some certificate-checking modules use several gigabytes of memory; reduce `LEAN_NUM_THREADS` (for example to `1` or `2`) on memory-constrained machines.

### Independent comparator and NanoDa check

[`lean/PaleyChallenges/Challenge.lean`](lean/PaleyChallenges/Challenge.lean) restates the ten Mathlib-only headline theorems (`Paley.main`, `Paley.main_c59395`, `paleyCliqueConst_lt_c583`, `paleyCliqueConst_lt_c58485`, `cliqueBound_c70711_hansonPetridis`, `weak_spectral_pseudorandomness`, `rich_projectivities`, `pure_mellin_law`, `necklace_estimate`, `mellin_marginal`) importing only Mathlib and the eight standalone definitions in `Paley/Frozen/Defs/`.
[`lean/PaleyChallenges/Solution.lean`](lean/PaleyChallenges/Solution.lean) proves each statement from `Paley`.
To check definitions and proofs with [`leanprover/comparator`](https://github.com/leanprover/comparator) and the independent [NanoDa kernel](https://github.com/ammkrn/nanoda_lib) (requires `comparator`, `lean4export`, `landrun`, and `nanoda_bin`):

```sh
cd lean
python3 scripts/build_challenge.py --check
LEAN_NUM_THREADS=4 scripts/verify_comparator.sh
```

## Checking a timestamp

The OpenTimestamps (`.ots`) proofs in `releases/v1/` are anchored in the Bitcoin blockchain and can be verified locally with `opentimestamps-client`:

```sh
ots verify releases/v1/paley-clique-v1.pdf.ots
ots verify releases/v1/lean-manifest.sha256.ots
```

or upload the files and their `.ots` proofs at [opentimestamps.org](https://opentimestamps.org/).

## Licensing

This repository uses a dual license (see [`LICENSE`](LICENSE)):

- **Code and Lean 4 formalization** (`lean/`, `code/`, `docs/`): Apache License 2.0.
- **Manuscripts, exposition, and figures** (`releases/`): Creative Commons Attribution 4.0 International (CC-BY-4.0).
