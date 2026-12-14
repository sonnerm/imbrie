import imbrie.QAEncoderDirect

/-! # Leading row contribution in the two actual runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS
namespace QAAligned

def CoreDelta (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) (B : PP.Iv) (lead : (ρ.κ → ℝ) → ℝ) : Prop :=
  let w := (pair ρ x y).rA ρ.clock
  let w' := (pair ρ x y).rB ρ.clock
  ∃ i r, (w.Y.st.atom i).kind = .table (clip ρ.L B) r ∧
    ∀ E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y,
      ∑ j ∈ ({i} : Finset w.Y.st.aIdx), QFEgNeed.dRow (ρ := ρ) w w' E j = lead y - lead x

def Tail (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) (x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) :
    QPBXTCCertP.OwnW → Prop
  | .free s => 0 ≤ s ∧ s.toNat < L
  | .core b => CoreDelta (QPFRow.rowII T F γ L e c h) x y b.B
      (QPBXTCCertP.OwnW.lead (QRM11.prov T F γ) L e c h (.core b))

end QAAligned
