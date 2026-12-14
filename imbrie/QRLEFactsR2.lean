import imbrie.QRLEFacts

/-! # QRLEFactsR2 · the guard of `b` does not lie left of `Λ` (FROZEN, added 2026-12-10)

Log: `imbrie/QR_HLF_log.md` §5. Stuck exit of the RAD prover: `Ival.clip` of an interval entirely left of `Λ` is the
single site `0` (`ofEnds` with `toNat`), not empty, so a ball about a guard `b.S` with `b.S.hi < 0` contains site `0`
while `bbox b` may be `{0}` only; then the birth box of a birth at site `0` leaves `bbox b` (counter-shape: `L = 10`,
`b.S = [−100, −100]`, `padB (j+1) = gk j = 1`, `padB (b.k+1) = 2`). `HLFRadStmt` needs that `b.S` reaches `Λ` from
the left. At record classes this is a history fact (births of the actual run have blocks meeting `Λ`, `B ⊆ S`);
NOT proved here. This is a new leaf, not a change of any frozen statement. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel

namespace QRLE

/-- **GUARDLEFT (FROZEN).** The guard of `b` does not lie entirely left of `Λ`. -/
def HLFGuardLeftStmt (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (G : QPBXTCCertP.DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) (c : QPT2Cat.T2Class) : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => 0 ≤ b.S.hi

end QRLE
