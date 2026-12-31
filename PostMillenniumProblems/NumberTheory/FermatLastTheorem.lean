/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three

/-!
# Fermat's Last Theorem (Problem 14)

Re-exports Mathlib's `FermatLastTheorem` statement (`∀ n ≥ 3, FermatLastTheoremFor n`)
together with the proved cases `n = 3` (`fermatLastTheoremThree`) and `n = 4`
(`fermatLastTheoremFour`).
-/

namespace PostMillenniumProblems.NumberTheory

/-- **Fermat's Last Theorem:** for all `n ≥ 3`, there are no nonzero natural solutions
to `a ^ n + b ^ n = c ^ n`. -/
abbrev FermatLastTheoremStatement : Prop := FermatLastTheorem

/-- `n = 3` case of Fermat's Last Theorem (from Mathlib). -/
theorem flt_three : FermatLastTheoremFor 3 := fermatLastTheoremThree

/-- `n = 4` case of Fermat's Last Theorem (from Mathlib). -/
theorem flt_four : FermatLastTheoremFor 4 := fermatLastTheoremFour

end PostMillenniumProblems.NumberTheory
