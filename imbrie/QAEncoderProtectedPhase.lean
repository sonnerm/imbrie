import imbrie.QAEncoderProtectedCell
import imbrie.QPD7Run
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QUP3Step

/-! # Frame support under a step where exterior rotations agree -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX I1OpStep QUO2aRun QUP3 QPD7

namespace QAProtected.Prices

variable {L : ℕ} {V : Finset (Fin L)} {p q : QPGauge.Phase (Config L)} {a g : I1WRun.WSt L}

theorem phase_eq (h : GRel p a g) : (g.Y.st.S : Op L) = p.U.val * a.Y.st.S.val := by
  obtain ⟨⟨gs,U,he,hS⟩,_⟩ := h
  rw [he]
  exact hS

theorem phase_unique {A B SA SG : unitaryGroup (Config L) ℂ}
    (h : B.val * SG.val = q.U.val * (A.val * SA.val))
    (hs : SG.val = p.U.val * SA.val) :
    q.U.val = B.val * p.U.val * star A.val := by
  rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc] at h
  have hh := congrArg (fun M => M * star SA.val) h
  simp only [Matrix.mul_assoc _ SA.val, Unitary.mul_star_self_of_mem SA.2, Matrix.mul_one] at hh
  rw [hh,Matrix.mul_assoc,Unitary.mul_star_self_of_mem A.2,Matrix.mul_one]

variable {par : I1FRun.Params} {W : I1WRun.WPar} {RA RG : Prov L} {ω : Disorder}
  {o : ℤ} {j : ℕ} {bs : List Trip}
local notation "Za" => FC.wPassC par W a
local notation "Zg" => FC.wPassC par W g
local notation "R₁" => regAt W bs a
local notation "tA" => (fun i => RA j (List.get bs i) Za)
local notation "tG" => (fun i => RG j (List.get bs i) Zg)

theorem phase_advance (h : GRelF p a g)
    (h' : GRelF q (wStepR par W RA (fun _ _ => false) ω o j bs a)
      (wStepR par W RG (fun _ _ => false) ω o j bs g))
    (hs : StepHypF W RA RG (fun _ _ => false) j bs Za Zg R₁) :
    q.U.val = ((stepDataT W.P Zg R₁ bs tG).Tall : Op L) * p.U.val *
      star ((stepDataT W.P Za R₁ bs tA).Tall : Op L) := by
  obtain ⟨hG,hfac,hFAg⟩ := h
  have hp := pass_rel par W hG
  have hS : ((Zg).st.S : Op L) = p.U.val * (Za).st.S.val := by
    obtain ⟨_,_,hZ,hS⟩ := hp
    rw [hZ]
    exact hS
  obtain ⟨_,_,_,_,_,hFG,_⟩ := hs.gauge p hp hfac (FA_wPassC par W g hFAg)
  obtain ⟨⟨_,_,hY,_⟩,hF,_⟩ := hG
  have hR : regAt W bs g = R₁ := by
    unfold regAt
    rw [hF,hY]
    rfl
  have hout := phase_eq h'.1
  change ((outR (stepDataT W.P Zg (regAt W bs g) bs tG) (fun _ => false)).st.S : Op L) =
    q.U.val * (outR (stepDataT W.P Za R₁ bs tA) (fun _ => false)).st.S.val at hout
  rw [hR,hFG,hs.frameA] at hout
  exact phase_unique hout hS

theorem phase_step (h : GRelF p a g)
    (h' : GRelF q (wStepR par W RA (fun _ _ => false) ω o j bs a)
      (wStepR par W RG (fun _ _ => false) ω o j bs g))
    (hs : StepHypF W RA RG (fun _ _ => false) j bs Za Zg R₁)
    (hp : MFI.SupportedOn V p.U.val)
    (ha : ∀ ν : TIx L bs, MFI.SupportedOn ((sPart L R₁).cell (sCell R₁ bs ν)) (tA ν.1 : Op L))
    (hg : ∀ ν : TIx L bs, MFI.SupportedOn ((sPart L R₁).cell (sCell R₁ bs ν)) (tG ν.1 : Op L))
    (hm : ∀ ν : TIx L bs, (sPart L R₁).cell (sCell R₁ bs ν) ⊆ V ∨
      (tG ν.1 = tA ν.1 ∧ Commute (tA ν.1 : Op L) p.U.val)) :
    MFI.SupportedOn V q.U.val := by
  rw [phase_advance h h' hs]
  exact supported_tall hp hg ha hm

end QAProtected.Prices
