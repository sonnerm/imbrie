import imbrie.Model

/-!
# QDSign · the sign of the coupling (QA round, designer DD)

The canonical run has coupling `P.γ = ε^B > 0` (`PX.Params.γ`), while `QAStatement` quantifies over
both signs of `γ`. The radius is the same for `γ` and `−γ` (`QXRadius.R Θ γ` reads only `Θ γ`;
the constants package chooses `Θ γ` with `(Θ γ).P.γ = |γ|`), and the frame for `γ < 0` is the
frame for `|γ|` times `Z_all = ∏_i σ^z_i` on the right (`QD_DD_log.md` D4).

`SignFacts` is the hypothesis structure of this unconditional fact, **proved in
`QDSignPf.signFacts`** (kept as a structure so that the frame assembly does not import the proof): one
unitary per volume conjugating `boxHam γ` into `boxHam (−γ)` on every box
and leaving every dressed-Pauli tail unchanged under right multiplication. Its intended witness is
the diagonal `Z_all` with entries `∏_i (−1)^{s_i}`: it commutes with `bareDiagonal`, sends
`siteOp i σ^x` to its negative, and commutes with `localize S` (each factor of `Z_all` acts on one
site), so `tail (V * Z_all) = tail V`.
-/

set_option autoImplicit false

noncomputable section

namespace QDSign

open MBL Matrix ImbrieModel

/-- **The sign symmetry** (hypothesis; package QS). -/
structure SignFacts : Prop where
  conj : ∀ L : ℕ, ∃ Z : unitaryGroup (Config L) ℂ,
    (∀ (γ : ℝ) (ω : Disorder) (o : ℤ),
      (Z : Op L) * boxHam γ ω o L * star (Z : Op L) = boxHam (-γ) ω o L) ∧
    ∀ (V : unitaryGroup (Config L) ℂ) (i : Fin L) (a : Fin 3) (r : ℕ),
      tail (V * Z) i a r = tail V i a r

end QDSign
