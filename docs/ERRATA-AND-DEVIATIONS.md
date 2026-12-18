# Relationship between the manuscript and the Lean 4 formalization

This document records the exact relationship between the manuscript in
`releases/v1/paley-clique-v1.pdf` and the Lean 4 formalization in `lean/`.

1. **Arithmetic open-word cancellation (Appendix D vs. Appendix C).**
   Appendix C of the manuscript presents the Katz--Rojas-León Tannakian monodromy
   proof of Theorem 14.1, and `lean/Paley/Arithmetic/Toolkit/` formalizes its
   concrete algebraic and combinatorial lemmas (including the product criterion,
   Goursat--Kolchin--Ribet for products of $\mathrm{SL}_2$, unipotent block rules,
   admissible-path descent, and simultaneous variation).
   (For historical continuity during development, internal Lean namespaces inside
   `Paley/Arithmetic/Toolkit/` retain the prefix `AppendixA*`, which corresponds to
   Appendix C of the manuscript.)
   To prove Theorem 14.1, Lemma 9.1, Theorem 23.1, and Theorem 24.1 unconditionally
   in Lean without an external Tannakian library, `lean/Paley/Arithmetic/` implements the
   self-contained Weil-II-only fusion-graph and double-conference proof presented in
   Appendix D of the manuscript.

2. **Weak spectral pseudorandomness (Theorem 1.2: cliques vs. independent sets).**
   The manuscript states Theorem 1.2 for common-neighbor localizations of cliques.
   In Lean, `Paley.Frozen.Theorems.WeakSpectralPseudorandomness` (`Paley.weak_spectral_pseudorandomness`)
   and `Paley.Frozen.Defs.IndepLocalization` formalize the statement for common-nonneighbor
   localizations of independent sets (`IsNIndepSet`).
   For every prime $p \equiv 1 \pmod 4$, multiplication by any quadratic nonresidue is a
   graph isomorphism between $G_p$ and its complement $\overline{G_p}$, so the two
   formulations are equivalent (carrying clique localizations to independent-set
   localizations with complementary adjacency matrices whose bulk spectrum differs only
   by sign and rank-one projection).

3. **Four-axis and six-axis arithmetic exports (Theorems 23.1 and 24.1).**
   `Paley.fourAxisOpenWord` (`Paley.Arithmetic.JacobiCubeUniform`) and
   `Paley.sixAxisOpenWord` (`Paley.Arithmetic.QuartetSquareUniform`) export the existential
   uniform exponential trace bounds
   $|\mathrm{tr}(\mathrm{eval}\,w)/(q-1)| \le C \beta^{L}/\sqrt{q}$
   (with explicit constants $C = 41 \cdot 100^{8001}$ and $\beta = 100^{8801}$ proved inside
   their proof terms) for admissible four-axis and six-axis open words when
   $q \equiv 1 \pmod 4$ and $\mathrm{char}(\mathbb{F}_q) \equiv 1 \pmod 4$.
   The manuscript additionally summarizes the corresponding joint semicircular limiting
   interpretations in prose; the clique bounds (`0.59395`, `0.58485`, `0.58300`) consume
   the formalized uniform trace bounds directly.

4. **Table 1 Rows 16 and 18--23 (`0.59960` and `0.59795` through `0.59395`).**
   Row 16 (`0.59960`, `Bound_c5996_AnchorExchange`) is proved in Lean by weakening from
   Row 17 (`0.59890`, `Paley.Higher.Row17CliqueBound`).
   Sections 19--22 of the manuscript describe the four-sign-class
   $\mathrm{SU}(3)/\mathrm{USp}(4)$ descent from `0.59795` to `0.59395`.
   In `lean/`, `Paley.Higher.Row23CliqueBound` proves the `0.59395` bound directly via
   the simpler four-axis signed-cubic route of Section 23 (`Paley.main_c59395`,
   `Paley.cliqueBound_c59395_cubicKernel`), and exports Rows 18--22
   (`Bound_c59795_VertexCross` through `Bound_c59455_FourthMomentSplit`) by weakening
   from `0.59395`.
   The standalone Python/JSON verifiers for the unformalized four-class route and
   Appendix C cone checks are archived under `code/four-class/`.

5. **Final four- and six-axis bounds (`0.58485` and `0.58300`, Sections 23--24) and axiom hygiene.**
   `Paley.Higher.ProductCliqueBound` proves `Paley.paleyCliqueConst_lt_c58485`
   ($c_* < 11697/20000 = 0.58485$, Theorem 23.5), and
   `Paley.Higher.BlendCliqueBound` / `Paley.Frozen.Theorems.Main` prove the headline bound
   `Paley.paleyCliqueConst_lt_c583` ($c_* < 583/1000 = 0.58300$, Theorem 24.4)
   and `Paley.main` / `Paley.eventually_cliqueNum_lt_c583` (Theorem 1.1).
   Every rational and integer certificate is verified directly inside Lean's kernel with
   zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`, and only Lean's three
   standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
