/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OpenWordCancellation
public import Paley.Arithmetic.JacobiCubeUniform
public import Paley.Arithmetic.QuartetSquareUniform

/-!
# Top-level exports for the three open-word cancellation theorems

- `Paley.openWordCancellation` (`thm:open`)
- `Paley.fourAxisOpenWord` (`thm:fouraxis`, existential uniform trace bound)
- `Paley.sixAxisOpenWord` (`thm:sixaxis`, existential uniform trace bound)
-/

public section

namespace Paley

/-- Open-word cancellation (`thm:open`, Appendix D). -/
abbrev openWordCancellation :=
  Paley.Arithmetic.MellinByConference.openWordCancellation

/-- Four-axis open-word uniform trace bound (`thm:fouraxis`, Appendix D). -/
abbrev fourAxisOpenWord :=
  Paley.Arithmetic.MellinByConference.Curve.Convolution.Vertex.Third.uniform

/-- Six-axis open-word uniform trace bound (`thm:sixaxis`, Appendix D). -/
abbrev sixAxisOpenWord :=
  Paley.Arithmetic.MellinByConference.Curve.Convolution.Vertex.QuartetSquare.uniform

end Paley

end
