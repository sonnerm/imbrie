import imbrie.QFEtR5Frz
import imbrie.QUO2aRun
import imbrie.QPRLKey
import imbrie.QPT1Price
import imbrie.CDOwners
import imbrie.QPRLT1
import imbrie.I1OpRun
import imbrie.I1OpStep

/-! # QFEtCons · consumer check of `QFEtR5Frz.CoreDisjunctR5Stmt` (worker `et5-cons`, round five, `engtyi`)

New file; nothing existing is edited. Proves the frozen statement `QFEtR5Frz.CoreDisjunctR5Stmt` (the core-row
disjunct of `QFTyITop.RadDLeaf` at the table mode `QUO2aRun.modeOf T`) from `OwnModeF3gStmt` and
`HresModeStmt`, through `QFTyICore.coreRowRad_F3''g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open ImbrieModel

namespace QFEtCons
open QPT1Price QPRLT1 QPRLK QUO2aRun I1OpStep I1OpRun

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The row value at the own provider does not depend on the table modes** [Lean] (from `OwnModeF3gStmt`). -/
theorem FeR_mode {P : DisorderLaw} (hown : QFEtR5Frz.OwnModeF3gStmt Crec P) (hs : QFTyIR3.StripNeedC Crec P)
    {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (cn : TabMode) {x : coords e → ℝ}
    (hx : x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) :
    FeR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) cn x =
      FeR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x := by
  unfold FeR
  rw [hown hs γ hγ L e n r hneC x hx cn (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) le_rfl]

/-- **`lamD` at the own provider does not depend on the table modes** at a core clock `k < jOf` [Lean]. -/
theorem lamD_mode {P : DisorderLaw} (hown : QFEtR5Frz.OwnModeF3gStmt Crec P) (hs : QFTyIR3.StripNeedC Crec P)
    {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (cn : TabMode) {x : coords e → ℝ}
    (hx : x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) {k : ℕ}
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) :
    QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) cn x k τ₀ =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀ := by
  have hz : QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) cn x k =
      QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k := by
    unfold QCRem.zR
    rw [hown hs γ hγ L e n r hneC x hx cn k hk.le]
  unfold QUCore.lamD QCRem.lamR
  simp only [QUCore.datOf, hz]


/-- **The core-row disjunct of `QFTyITop.RadDLeaf` at the table mode `modeOf T`** [Lean]: the frozen statement
`QFEtR5Frz.CoreDisjunctR5Stmt`, from `OwnModeF3gStmt` (the own copy at `x` does not depend on the modes) and
`HresModeStmt` (the two providers of `hres`), through `QFTyICore.coreRowRad_F3''g`. -/
theorem coreDisjunct_R5_of (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (hown : QFEtR5Frz.OwnModeF3gStmt Crec P) (hres : QFEtR5Frz.HresModeStmt Crec P) :
    QFEtR5Frz.CoreDisjunctR5Stmt Crec P := by
  intro γ L e n r hγ hneC hs M T k τ₀ βF β₁ βT βFT β₂ W ε us Pf φ I d Me N N₂ wL We εe ue A C φe S'
    hW hε hk huv hBS huv' hTT hT0 hlam hWe hεe hεe1 hue heng hA hC hq hinvHP harHP hinv hd hend hprod hclos
    hlast hQ hS hsep hsupp hread hβT hring hlamS hwL hprod₂ hclos₂ β_nonneg budget
  have hD := QCDom.dStar_sub (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r
  refine ⟨QFTyICore.coreRowRad_F3''g M (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) T
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀
    (fun _ => ((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) βF β₁ βFT β₂
    hW hε hγ (hneC.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) hD hk huv hBS huv' hTT
    (fun _ _ => ⟨_, QRS5.ownProv_local _ _, fun _ _ _ _ => rfl⟩)
    (hres hs hγ hneC hD M.S T hTT hring)
    ?_ ?_
    (QRS4C.frozenHP_of_samp T _ M.S _ _ _ βF
      (QFEtHp.sampHP_of_eng_inv n r T _ M.S _ _ _ βF hWe hεe hεe1 hue hA hC hq heng hinvHP harHP))
    hinv hd hend hprod hclos
    (QFEtEng.frozenTR_of_needD T _ M.S _ _ τ₀ _ βFT
      (QFEtEng.needTRd_of_eng n r T _ M.S _ _ τ₀ _ heng
        (QFEtCore.coreAtS_of r.1 T _ M.S _ _ hk τ₀ hlast)
        (QFEtCore.coreDefCanon _ _ γ L e r.1 T _ M.S _ _ hk τ₀ S' (QFEtR5Frz.modeOf_core hT0) hlast hQ hS
          huv hsep)
        (QFEtEng.trSecL_of_reader r.1 T _ M.S _ _ τ₀ _
          (QFEtBlind.lowBlind_row' r.1 T _ M.S _ _ _ hk τ₀ huv hsupp (QFEtAuditR4.mono_F3g hγ) rfl) hread)
        (fun c hc => by simpa using hβT c hc)))
    hlamS hwL hprod₂ hclos₂ β_nonneg budget⟩
  · intro x hx
    rw [QFTyIR3b.hF_of_extC (QFTyIDr.extC_of_strip P hs) hγ hneC hD x hx]
    exact (FeR_mode hown hs hγ hneC (QUO2aRun.modeOf T) (hD hx)).symm
  · intro x hx
    rw [hlam x hx]
    exact (lamD_mode hown hs hγ hneC _ (hD hx) hk τ₀).symm

end QFEtCons

#print axioms QFEtCons.coreDisjunct_R5_of
