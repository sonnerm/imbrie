import imbrie.LR3aAux
import imbrie.LR3bAux
import imbrie.LR3cAux
import imbrie.LR3dAux

/-! # LR3eAux · `MInv` along the canonical run at an admissible history (item LR3e)

Log `LR_B_log.md` (amendment B). Induction on the clock: the start is LR3b (`minv_fstartY_aux`) and LR3a
(`part_fstartY_aux`); a step is the pass LR3c (`minv_gpassF'`, which keeps the partition and the clock) and the
strong step LR3d (`minv_strong_aux`, at the amended `MInv`). The partition after a step is the register's by
`rfl`.
-/

set_option autoImplicit false

noncomputable section

namespace PX.LR

open MBL ImbrieModel PX PX.FH
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- The invariant without the `InterOK` clause, by induction. -/
theorem minv_run_core {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ} {K : Count.Consts}
    {s : I1XScript.Sch} (hp : LRParHyp P par n C θ0 β' K s) (D : RS.Diag L) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) {guard : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : Adm (FPar.ofReg par) guard hard CC.empty H) (j : ℕ) :
    MInv P (P.a (1 + j)) (fRun P D par n μ ω o plus H j) ∧
      (fRun P D par n μ ω o plus H j).st.part = oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H j) ∧
      (fRun P D par n μ ω o plus H j).st.k = 1 + j := by
  induction j with
  | zero =>
    refine ⟨?_, part_fstartY_aux P n μ ω o plus _ H, rfl⟩
    show MInv P (P.a (1 + 0)) (FC.fstartY P n μ ω o L plus)
    exact minv_fstartY_aux hp.run μ ω o plus
  | succ j ih =>
    obtain ⟨hM, hpart, hk⟩ := ih
    set Y := fRun P D par n μ ω o plus H j with hY
    have hM' : MInv P (P.a Y.st.k) Y := by rw [hk]; exact hM
    have hG := (minv_gpassF' hp.run.valid hM').1
    have hkG : (I1JPass.gpassF P Y).st.k = 1 + j := hk
    have hS := minv_strong_aux hp.run D hA hp.amono hp.hsep j (Z := I1JPass.gpassF P Y) hkG hG
      (minv_gpassF' hp.run.valid hM').2 hpart
    refine ⟨?_, rfl, ?_⟩
    · have he : P.a (1 + (j + 1)) = P.a ((I1JPass.gpassF P Y).st.k + 1) := by rw [hkG]; ring_nf
      rw [he]
      exact hS
    · show (I1JPass.gpassF P Y).st.k + 1 = 1 + (j + 1)
      omega

end PX.LR
