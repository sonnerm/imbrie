import imbrie.QPRLKey
import imbrie.QPT1Price
import imbrie.QRS5Asm
import imbrie.QRS5VReg
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.QUO2aRun

/-! # QFTyIRoot · D8's `hres` at `F3g` from `hpair` alone (QA workflow, W4-root)

Log: `imbrie/QF_TYI_Root_log.md`. New file; nothing existing is edited.

`QRS5Asm.hres_D8_F3g` takes `hpair`, `hown`, `hfrz`. Here `hown` (the own provider's `ProvRG` at every point of `D`)
and `hfrz` (the `ringFrz` provider's `ProvRG` at every `dil S u x ∈ D`) are derived from `hpair`:
* `hown y`: `reg` from `QRS5V.regF_own` (witness `QPD7.rowWit_of_base`, `RowReg` from `QRS5P.rowReg`),
  `hg` from `QRS5Asm.hgOwnK_F3g`;
* `hfrz x u`: `QRS5W5.provRG_of_R` applied to `QRS5Asm.hgFrzR_F3g` (frozen `QRS5O.HgFrzStmtR`), fed with `PairIn`,
  `PassLR` (`QRS5R.passLR_F3g`), `ProvRGR` of the own provider (`QRS5W5.provRGR_of`) and `QRS5V.regF_ringFrz`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel

namespace QFTyIRoot

open QUO2aRun QPT1Price QPRLK
open QUGCbStmt QUGCeZone ImbrieModel.SLPolar

variable {L : ℕ}

theorem mono_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (e : CD.Key) (y : coords e → ℝ) (k : ℕ) :
    aR (QXFinal3.F3g Crec P q) γ e y k ≤ aR (QXFinal3.F3g Crec P q) γ e y (k + 1) := by
  show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
  have h := (QPConstEx.aT_ratio_nat k).1
  omega

theorem hres_D8_F3g_ofPair {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (T : Bix → Prop)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hpair : ∀ y ∈ D, QRS5S.PairIn (QXFinal3.F3g Crec P q) par' γ L e r.1 y) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
          (ownAt (QXFinal3.F3g Crec P q) γ L e (dil S u x)) (fun _ _ => false) ∧
        QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
          (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T (ownAt (QXFinal3.F3g Crec P q) γ L e)
            (fun _ _ => false) x (dil S u x)) (fun _ _ => false) := by
  have hL := QUDRFin.legal_F3g (Crec := Crec) P q hγ
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hne
  have hown : ∀ y ∈ D, QRS5V.ProvRG (QXFinal3.F3g Crec P q) par' γ L e r.1 y
      (ownAt (QXFinal3.F3g Crec P q) γ L e y) := fun y hy =>
    ⟨QRS5V.regF_own hL hW (QRS5P.rowReg hL hne (hD hy)),
      QRS5Asm.hgOwnK_F3g P q par' γ L e hL n r hne y (hD hy) (hpair y hy)⟩
  have hfrz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5V.ProvRG (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T (ownAt (QXFinal3.F3g Crec P q) γ L e)
          (fun _ _ => false) x (dil S u x)) := by
    intro x hx u hu hux
    refine QRS5W5.provRG_of_R (mono_F3g P q γ e (dil S u x)) ?_
    exact QRS5Asm.hgFrzR_F3g P q par' γ L e hL n r hne x (hD hx) (dil S u x) (hD hux) T
      (hTT _ hux) (hpair x hx) (hpair _ hux)
      (QRS5R.passLR_F3g P q hγ hne (hD hx) (hpair x hx))
      (QRS5R.passLR_F3g P q hγ hne (hD hux) (hpair _ hux))
      (QRS5W5.provRGR_of (mono_F3g P q γ e x) (hown x hx))
      (QRS5W5.provRGR_of (mono_F3g P q γ e _) (hown _ hux))
      (QRS5V.regF_ringFrz hL hW (QRS5P.rowReg hL hne (hD hux)) T x)
  exact QRS5Asm.hres_D8_F3g P q hγ hne hD S T hTT hpair hown hfrz

end QFTyIRoot
