import imbrie.QFEtCons
import imbrie.QFEtProvM
import imbrie.QFEtMode
import imbrie.QFEtR6Frz

/-! # QFEtZone · zone form of the dilated `AtomSupp` field and the row statement of record
(worker `et6-zone`, round six, `engtyi`)

New file; nothing existing is edited. Proves `QFEtR6Frz.LowBlindOnStmt` (zone versions of
`QUCore.unassigned_blind`, `tri_base`, `tri_row`) and `QFEtR6Frz.CoreDisjunctR6Stmt` (the proof of
`QFEtCons.coreDisjunct_R5_of` with `lowBlind_row'` replaced by `lowBlindOn`), and the implication
`CoreDisjunctR6Stmt → CoreDisjunctR5Stmt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtZone
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun QUCore QPD8b I1RLDefs QUNear QUNv QRD8 I1ZDefs I1QRel QRS4C I1YDefs
open QXFinal3 QUGCbStmt QRS5

section Blind
variable {L : ℕ}

/-- Zone form of `QUCore.unassigned_blind`. -/
theorem unassigned_blind_on (Z : GState L) (B : PP.Iv)
    (hs : QFEtR6Frz.AtomSuppOn Z.st (clip L B)) (j : Z.st.aIdx)
    (hnt : ¬ (Z.st.atom j).IsTable) (hna : ¬ AsgAtom Z B j) {u v : Config L}
    (huv : ∀ i, i ∉ clip L B → u i = v i) :
    dd (Z.st.atom j).op u v = 0 := by
  refine dd_eq_zero_of_supp (hs j) fun y hy => ?_
  rcases Finset.mem_union.1 hy with hy | hy
  · refine huv y fun hyB => hna ?_
    have hc : Z.st.part.cellOf y ∈ (Z.st.atom j).book := (Partition.mem_phys _).1 hy
    have hmeet : (Z.st.part.cell (Z.st.part.cellOf y) ∩ clip L B).Nonempty :=
      ⟨y, Finset.mem_inter.2 ⟨Z.st.part.mem_cellOf y, hyB⟩⟩
    unfold AsgAtom
    cases hk : (Z.st.atom j).kind with
    | bare src => exact ⟨_, hc, hmeet⟩
    | pos p x α I0 => exact ⟨_, hc, hmeet⟩
    | table K ρ => exact absurd ⟨K, ρ, hk⟩ hnt
  · exact huv y (Finset.mem_compl.1 hy |> fun h => by simpa using h)

/-- Zone form of `QUCore.tri_base`. -/
theorem tri_base_on (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) (τ₀ : TIx L bs)
    (hsupp : QFEtR6Frz.AtomSuppOn Z.st (clip L (tB τ₀))) {u v : Config L}
    (huv : ∀ i, i ∉ clip L (tB τ₀) → u i = v i)
    (m : ℕ) : Tri (outStR (stepDataT P Z R' bs t) cn) m u v := by
  rintro (j | τ)
  · by_cases ht : (Z.st.atom j.1).IsTable
    · exact Or.inr (Or.inr ht)
    · exact Or.inl (unassigned_blind_on Z (tB τ₀) hsupp j.1 ht
        ((asgA_none_iff P Z R' bs t j.1).1 j.2 τ₀) huv)
  · refine Or.inr (Or.inr ?_)
    show (outAtom (stepDataT P Z R' bs t) cn (Sum.inr τ)).IsTable
    exact outAtom_isTable (stepDataT P Z R' bs t) cn τ

end Blind

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- Zone form of `QUCore.tri_row`. -/
theorem tri_row_on (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (hsupp : QFEtR6Frz.AtomSuppOn (QCRem.zR F par' γ L e r R cn x k).st (clip L (tB τ₀)))
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a) :
    Tri (runR F par' γ L e r R cn x (jOf F.par e)).Y.st
      ((WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x (k + 1)).Y.st.k)
      (labL r.2.2.1) (labL r.2.2.2) := by
  have hbase : Tri (runR F par' γ L e r R cn x (k + 1)).Y.st
      ((WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x (k + 1)).Y.st.k)
      (labL r.2.2.1) (labL r.2.2.2) := by
    rw [runR_succ_st]
    exact tri_base_on _ _ _ _ _ _ τ₀ hsupp huv _
  exact (tri_runR F par' γ L e r R cn x hbase hmono le_rfl (jOf F.par e) hk).1

end Row

/-- **(a)** `QFEtR6Frz.LowBlindOnStmt` [Lean]. -/
theorem lowBlindOn : QFEtR6Frz.LowBlindOnStmt := by
  intro F par' γ L e r T D S Rx cn m k hk τ₀ huv hsupp hmono hm
  refine QFEtBlind.lowBlind_of_tri r T D S Rx cn m fun x hx u hu hux => ?_
  have go : ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QUCore.Tri (stF F par' γ L e r cn z (piM F par' γ L e r T Rx cn x x)) m
        (labL r.2.2.1) (labL r.2.2.2) := by
    intro z hz
    have := tri_row_on F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z hk τ₀
      (hsupp x hx u hu hux z hz) huv hmono
    rw [QFEtBlind.floor_indep r _ cn z k, hm] at this
    exact this
  exact ⟨go x (Or.inl rfl), go _ (Or.inr rfl)⟩

/-- **(b)** `QFEtR6Frz.CoreDisjunctR6Stmt` [Lean]: `QFEtCons.coreDisjunct_R5_of`'s proof with the zone form. -/
theorem coreDisjunct_R6 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) :
    QFEtR6Frz.CoreDisjunctR6Stmt Crec P := by
  have hown := QFEtMode.ownModeF3g Crec P
  have hres := QFEtProvM.hresMode_of Crec P QFEtMode.modeEq (QFEtMode.ownModeF3g Crec P)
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
          (lowBlindOn _ _ γ L e r.1 T _ M.S _ _ _ hk τ₀ huv hsupp (QFEtAuditR4.mono_F3g hγ) rfl) hread)
        (fun c hc => by simpa using hβT c hc)))
    hlamS hwL hprod₂ hclos₂ β_nonneg budget⟩
  · intro x hx
    rw [QFTyIR3b.hF_of_extC (QFTyIDr.extC_of_strip P hs) hγ hneC hD x hx]
    exact (QFEtCons.FeR_mode hown hs hγ hneC (QUO2aRun.modeOf T) (hD hx)).symm
  · intro x hx
    rw [hlam x hx]
    exact (QFEtCons.lamD_mode hown hs hγ hneC _ (hD hx) hk τ₀).symm

/-- **(c)** `CoreDisjunctR6Stmt → CoreDisjunctR5Stmt` [Lean]. -/
theorem r6_imp_r5 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (h : QFEtR6Frz.CoreDisjunctR6Stmt Crec P) : QFEtR5Frz.CoreDisjunctR5Stmt Crec P := by
  intro γ L e n r hγ hneC hs M T k τ₀ βF β₁ βT βFT β₂ W ε us Pf φ I d Me N N₂ wL We εe ue A C φe S'
    hW hε hk huv hBS huv' hTT hT0 hlam hWe hεe hεe1 hue heng hA hC hq hinvHP harHP hinv hd hend hprod hclos
    hlast hQ hS hsep hsupp hread hβT hring hlamS hwL hprod₂ hclos₂ β_nonneg budget
  exact h hγ hneC hs M T τ₀ βF β₁ βT βFT β₂ hW hε hk huv hBS huv' hTT hT0 hlam hWe hεe hεe1 hue heng hA hC
    hq hinvHP harHP hinv hd hend hprod hclos hlast hQ hS hsep
    (fun x hx u hu hux z hz => QFEtR6Frz.atomSuppOn_of_atomSupp (hsupp x hx u hu hux z hz) _)
    hread hβT hring hlamS hwL hprod₂ hclos₂ β_nonneg budget

end QFEtZone

#print axioms QFEtZone.lowBlindOn
#print axioms QFEtZone.coreDisjunct_R6
#print axioms QFEtZone.r6_imp_r5
