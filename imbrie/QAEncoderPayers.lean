import imbrie.QAEncoderVision
import imbrie.QAEncoderMotion
import imbrie.QAEncoderRanked

/-! # Paying for the sources of connector changes

Only rotations moving the monitored site and moving siblings without a
visible rotation need payment. A payment region must reach the target
jump interval. It can be shared between arbitrarily many such changes.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Launch.Events
variable {L : ℕ} {ι : Type} (e : Launch.Events ι)

def Controls (cells : QPCodex.CellRule.Cells L) (g : QPBXEncF.Gd) (X : State L) (τ : QPBXTC.CLEx L) : Prop :=
  ∀ p ∈ addresses τ [], ∀ q ∈ addresses τ [], ∀ r, p <+: r → r <+: q → r ≠ q →
    ∀ x : Fin L, (x.val : ℤ) ∈ jumpSites τ.toL cells g q →
      ∀ b, atC τ r = some b → ¬ Sides.Clear x (Vision.sights X τ.toL x) q r b →
        ∀ z ∈ jumpHull τ.toL cells g q, e.Between p q z

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

theorem covers_of_controls (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t))
    {cells : QPCodex.CellRule.Cells L} {g : QPBXEncF.Gd} (he : e.Controls cells g (QPT2Cover.St F γ ω L j) τ) (pl : Config L) :
    e.Covers cells g pl τ := by
  intro p hp r hr hle hne x hreset hj z _ hz
  obtain ⟨a,ha,hb,_⟩ := envelop τ.toL cells g τ [] (QPBXEncG.atP_nil _) (physical hτ) r hr
  have hh := hj
  unfold jumpSites at hh
  rw [ha] at hh
  have hv := Vision.visible hγ hf hτ ha hb (mem_inter.mp hh).2
  by_contra h
  apply Sides.changed (Vision.narrow hγ hf hτ x) hv hreset hr hle hne hj
  intro s hs hs' hn b h₁
  by_contra h₂
  exact h (he p hp r hr s hs hs' hn x hj b h₁ h₂ z hz)

theorem fixed_controls (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t))
    (cells : QPCodex.CellRule.Cells L) {u v : Config L} {g : QPBXEncF.Gd} (h : Thread.Witness τ false ∅ g u v)
    (he : e.Controls cells g (QPT2Cover.St F γ ω L j) τ) :
    Trace.fixedWindow cells (QPBXEncF.usubF τ.toL) g τ.toL [] ≤
      4689 * QPT2Cover.grade F γ ω L j i + 4 * e.price :=
  fixed_ranked _ hγ hf hτ cells h (e.covers_of_controls hγ hf hτ he _)

end QAEncoder.Launch.Events
