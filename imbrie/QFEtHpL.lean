import imbrie.QFEtMode
import imbrie.QFEtR6Frz

/-! # QFEtHpL · `HPInv` from the own-run inventory `HPInvLoc` and the zone form of the atom supports (worker `et6-hpl`)

QA workflow, `engtyi`, round six. New file; nothing existing is edited. Proves `QFEtR6Frz.HPInvRedStmt`.

* `hpInv_filter_aux` (generic in the two states): if `E` is a `LocIso` between `Y0` and `Y2`, both states have the
  zone form of the atom supports at `B`, the labels agree off `B`, and the high positive atoms of `Y0` of grade `p`
  whose booking meets `B` have weights summing to at most `A * C^p`, then the same holds for the high positive atoms
  of grade `p` that are not blind at both points (`Blind2 E u v`).
* `frz_run_eq_own`: the row's state of the all-frozen copy at `π x x` is the own run's (`piM_base`, `mixProv_true`,
  `runR_freeze`, `ownModeF3g`).
* `hpInvRed`: the headline.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtHpL
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun QUCore QPD8b I1RLDefs QUNear QUNv QRD8 I1ZDefs I1QRel QRS4C I1YDefs

/-- **The filter of `HPInv` is inside the filter of `HPInvLoc`** (generic in the two states) [Lean]. -/
theorem hpInv_filter_aux {L : ℕ} (Y0 Y2 : GState L) (E : LocIso (UL L) Y0 Y2) (B : Finset (Fin L))
    (u v : Config L) (huv : ∀ i, i ∉ B → u i = v i)
    (h0 : QFEtR6Frz.AtomSuppOn Y0.st B) (h2 : QFEtR6Frz.AtomSuppOn Y2.st B)
    (m : ℕ) (A C : ℝ) (p : ℕ)
    (hInv : ∑ j ∈ Finset.univ.filter (fun j : Y0.st.aIdx =>
        (QUCore.HighPos Y0.st m j ∧ (Y0.st.part.phys (Y0.st.atom j).book ∩ B).Nonempty) ∧
          (Y0.st.atom j).grade = p), |(Y0.st.atom j).weight| ≤ A * C ^ p) :
    ∑ j ∈ Finset.univ.filter (fun j : Y0.st.aIdx =>
        (QUCore.HighPos Y0.st m j ∧ ¬ Blind2 E u v j) ∧ (Y0.st.atom j).grade = p),
      |(Y0.st.atom j).weight| ≤ A * C ^ p := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => abs_nonneg _)) hInv
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  obtain ⟨-, ⟨hHP, hnb⟩, hg⟩ := hj
  refine ⟨Finset.mem_univ _, ⟨hHP, ?_⟩, hg⟩
  by_contra hne
  apply hnb
  have hemp : Y0.st.part.phys (Y0.st.atom j).book ∩ B = ∅ := by
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hne
  have hagree : ∀ i ∈ Y0.st.part.phys (Y0.st.atom j).book, u i = v i := by
    intro i hi
    apply huv
    intro hiB
    have : i ∈ Y0.st.part.phys (Y0.st.atom j).book ∩ B := Finset.mem_inter.2 ⟨hi, hiB⟩
    rw [hemp] at this
    simp at this
  refine ⟨?_, ?_⟩
  · refine QUCore.dd_eq_zero_of_supp (h0 j) ?_
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact hagree i hi
    · exact huv i (Finset.mem_compl.1 hi)
  · refine QUCore.dd_eq_zero_of_supp (h2 (eaU E j)) ?_
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · apply hagree
      have hb := E.ea_book ⟨j, Finset.subset_univ _⟩
      rw [← hb]
      exact hi
    · exact huv i (Finset.mem_compl.1 hi)

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The row's state of the all-frozen copy at `π x x` is the own run's** (every table mode `modeOf T`),
at every `x ∈ Dr''` [Lean]. -/
theorem frz_run_eq_own (P : DisorderLaw) (hs : QFTyIR3.StripNeedC Crec P) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (T : Bix → Prop) (cn : TabMode) {x : coords e → ℝ}
    (hx : x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) :
    runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) cn x x)) cn x
        (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) =
      runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x
        (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) := by
  rw [piM_base, ← mixProv_true
      (framesR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) cn x)
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x)]
  rw [runR_freeze]
  exact QFEtMode.ownModeF3g Crec P hs γ hγ L e n r hr x hx cn _ le_rfl

/-- **THE HEADLINE (D-ET10): `HPInv` from the own-run inventory `HPInvLoc` and the zone form of the atom
supports at the dilated sample** [Lean once built; statement verbatim `QFEtR6Frz.HPInvRedStmt`]. -/
theorem hpInvRed (P : DisorderLaw) : QFEtR6Frz.HPInvRedStmt Crec P := by
  intro hs γ hγ L e n r hr T S m A C k τ₀ huv hloc hy x hx u hu hux E p
  have hxr := QCDom.dStar_sub _ _ _ _ _ _ _ hx
  have hX := frz_run_eq_own Crec P hs hγ hr T (QUO2aRun.modeOf T) hxr
  -- the own run at `x`: `LocRunHyp`, hence `AtomSupp` of the row's state
  have hLoc := QFTyIDr.locRunOfOp P (QFTyIDr.opOnDr P hs) γ hγ L e n r hr x hxr
  have hAS : QUT1Ref.AtomSupp
      (runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x
        (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)).Y.st := by
    rw [runR_own]
    exact ((QUGCdRun.h1_local hLoc).1 _ le_rfl).atomSupp
  have hASx : QFEtR6Frz.AtomSuppOn
      (runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x))
        (QUO2aRun.modeOf T) x (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)).Y.st
      (clip L (tB τ₀)) := by
    rw [hX]
    exact QFEtR6Frz.atomSuppOn_of_atomSupp hAS _
  have hInv := hloc x hx p
  rw [← hX] at hInv
  exact hpInv_filter_aux _ _ E (clip L (tB τ₀)) _ _ huv hASx (hy x hx u hu hux) m A C p hInv

end F3g

end QFEtHpL

#print axioms QFEtHpL.hpInvRed
