import imbrie.QATailHull
import imbrie.QATailBox
import imbrie.QFClsB4

/-! # Block diagonality along the actual clock range of a projected tail -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RP

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i

def turn (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L n : ℕ) : Op L :=
  ((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L n).1
    (F.runAt γ ω L n).2).Tall : Matrix.unitaryGroup (Config L) ℂ)

variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
  (hf : QPT2Cover.CapFail F γ L ω j i t)
  (hnp : ¬ QRM7.psProj F γ L ω j i t τ σ)

include h hf hnp

theorem inside_block {K : Finset (Fin L)} (hin : ∀ y ∈ K, Inside T₀ ρ₀ O₀ σ y) :
    ∀ n, σ.clock ≤ n → n < j → QFClsPin.BlkD K (turn F γ ω L n) := by
  apply QFClsB4.blkD_tall_of_not_psProj' F γ h L ω hf.1 j i t τ σ K _ _ hnp
  · exact fun y hy => in_key h hf.1 y (hin y hy).1
  · intro y hy
    obtain ⟨x,z,hx,hz,hl,hr⟩ := (hin y hy).2
    exact ⟨x,z,hx,hz,hl.trans (Nat.le_add_right _ _),hr.trans (Nat.le_add_right _ _)⟩

end QATail
