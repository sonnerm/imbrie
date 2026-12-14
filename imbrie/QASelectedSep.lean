import imbrie.QASelect
import imbrie.QALocalBirth
import imbrie.QATestsFormal

/-! # Separation of every later birth from the selected radial block -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAProtected
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "b₀" => QALocalBirth.recOf k (QFEtM4.qOf r τ)

def Register (H : FH.Hist) (Q : PP.Iv) : Prop :=
  FH.LAdm (FH.FPar.ofReg QPConstEx.parT) (fun _ _ => true) Q H

theorem register (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) : Register H₀ (QPT1Price.Qiv e) := by
  obtain ⟨ω, j, hW, _, _⟩ := QFTyIDr.wit_of_rowBaseC hr
  obtain ⟨g, hA⟩ := QPBX.adm_rHY (QUDRFin.legal_F3g P QUConst.qStar hγ) hW.1 L j
  rw [QATests.decH_canonical hW rfl]
  exact FH.restrict_mem_LAdm _ g _ _ hA (I1HistAdm.ofReg_mono _) (I1HistAdm.ofReg_sep _) _

variable {H : FH.Hist} {Q : PP.Iv} {q : PP.Iv × PP.Iv × PP.Iv} {J j : ℕ}

theorem rec_mem (h : q ∈ I1OpRun.birthsAt H j) : QALocalBirth.recOf j q ∈ H := by
  obtain ⟨b,hb,rfl,rfl⟩ := I1TAdm.mem_birthsAt.mp h
  exact hb

theorem rec_live (h : q ∈ I1OpRun.birthsAt H j) : QPPiv9b.LiveAt H (j+1) (QALocalBirth.recOf j q) := by
  refine ⟨rec_mem h,Nat.lt_succ_self _,?_⟩
  intro b _ h1 h2
  exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2) h1)

theorem selected_live (h : QAChoose.Selected J r k τ) (hreg : Register H₀ Q) :
    QPPiv9b.LiveAt H₀ J b₀ := by
  have hm := rec_mem (show QFEtM4.qOf r τ ∈ I1OpRun.birthsAt H₀ k from List.get_mem _ _)
  refine ⟨hm,h.lt,?_⟩
  intro b hb hj hj' hsub
  have hq : (b.C,b.B,b.S) ∈ I1OpRun.birthsAt H₀ b.k :=
    I1TAdm.mem_birthsAt.mpr ⟨b,hb,rfl,rfl⟩
  apply h.last b.k hj hj' _ hq
  have hBS := FH.LAdm.BS hreg _ hm
  exact ⟨hBS.1.trans ((I1OpStep.tB τ).le.trans hsub.2), hsub.1.trans ((I1OpStep.tB τ).le.trans hBS.2)⟩

theorem gap_selected (P : DisorderLaw) (h : QAChoose.Selected J r k τ) (hreg : Register H₀ Q)
    (hkj : k ≤ j) (hj : j < J) (hq : q ∈ I1OpRun.birthsAt H₀ j) (hne : b₀ ≠ QALocalBirth.recOf j q) :
    10^16 * QPConstEx.aT (k+1) < (I1OpStep.tB τ).gap q.2.1 := by
  have hl := (selected_live h hreg).mono (show k < j+1 by omega) hj
  have hs := QPPiv9b.ladm_live_sep hreg hl (rec_live hq) hne hkj
  exact (QPPiv9b.sep_ge (P := P) (q := QUConst.qStar) (QPConstEx.aT (k+1)) (QPConstEx.aT_pos _)).trans_lt hs

end QAProtected
