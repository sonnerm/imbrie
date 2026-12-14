import imbrie.QAGaugeAlignedZone
import imbrie.QAGaugeAlignedRun
import imbrie.QAEncoderProtectedGateZero

/-! # Exact local pinching on both endpoints -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel
namespace QAAligned

variable {L : ℕ} {e : CD.Key} {k : ℕ}

theorem post_inner : QAGauge.postBox L e k ⊆ inner L e k :=
  QULd.inner_anti (Nat.le_add_right _ _)

theorem reach_inner :
    ∀ z ∈ QAGauge.postBox L e k, ∀ w : Fin L, w.val ≤ z.val + 617 * QPConstEx.aT (k+1) →
      z.val ≤ w.val + 617 * QPConstEx.aT (k+1) → w ∈ inner L e k := by
  intro z hz w hw hw'
  refine QULk.reachMargin 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB L e 0 k z hz w ?_ ?_
  all_goals unfold QULd.pF; omega

theorem pinch_of_zone (par : I1FRun.Params) (p : PX.Params) {a : I1WRun.WSt L}
    (h : QUZ.ZC (QAGauge.preBox L e k) a ∧ QUZ.RegF a ∧ QAProtected.Prices.ClearOn a (inner L e k)) :
    QAProtected.Local.Pinched par p a (QAGauge.postBox L e k) := by
  intro i hi
  exact QUZ.gd_in par p h.1 h.2.1 (i := i)
    (hi.trans (QAGauge.post_pre _ _)) (QUZ.gateOne_of_miss (x := a) h.2.2 post_inner i hi)

theorem both_at {T : QUNv.TwoRun L} {v : I1WRun.WSt L} {Ψ : QPGauge.Phase (Config L)}
    (h₁ : QUZ.ZC (QAGauge.preBox L e k) (T.rA k) ∧ QUZ.RegF (T.rA k) ∧
      QAProtected.Prices.ClearOn (T.rA k) (inner L e k))
    (h₂ : QUZ.ZC (QAGauge.preBox L e k) v ∧ QUZ.RegF v ∧
      QAProtected.Prices.ClearOn v (inner L e k))
    (hg : QPD7.GRelF Ψ v (T.rB k)) :
    QAProtected.Local.Pinched T.par T.W.P (T.rA k) (QAGauge.postBox L e k) ∧
    QAProtected.Local.Pinched T.par' T.W'.P (T.rB k) (QAGauge.postBox L e k) :=
  ⟨pinch_of_zone _ _ h₁, QAProtected.Prices.shift_pinched hg.1 (pinch_of_zone _ _ h₂)⟩

theorem gate_at {T : QUNv.TwoRun L} {v : I1WRun.WSt L} {Ψ : QPGauge.Phase (Config L)}
    (h₁ : QAProtected.Prices.ClearOn (T.rA k) (inner L e k))
    (h₂ : QAProtected.Prices.ClearOn v (inner L e k))
    (hg : QPD7.GRelF Ψ v (T.rB k)) (hε : 0 ≤ T.W.P.ε)
    (hb : I1RPShell.Book (T.rA k).Y) (ha : QAProtected.Prices.Access (T.rA k).Y (617 * QPConstEx.aT (k+1)))
    (hA : I1TCover.RegDisj (T.rA k).F) (hB : I1TCover.RegDisj (T.rB k).F)
    {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {δ : ℝ} {Wa : ℕ → ℝ}
    (hd : ∀ c, 0 ≤ dv c) (hδ : 0 ≤ δ) (hw : ∀ m, 0 ≤ Wa m) :
    QAGauge.Triangle.GateShift T k (QAGauge.postBox L e k) δ Wa S φ dv := by
  refine QAProtected.Prices.free_shift hε hd hδ hw ?_
  intro a h
  have hh := ((h₂.gauge hg).fixed reach_inner hB hb ha a h).trans
    (h₁.fixed reach_inner hA hb ha a h).symm
  rw [QAGauge.Triangle.gateShift, hh, sub_self, norm_zero]

def Pinned (T : QUNv.TwoRun L) (e : CD.Key) (k : ℕ) : Prop :=
  QAProtected.Local.Pinched T.par T.W.P (T.rA k) (QAGauge.postBox L e k) ∧
  QAProtected.Local.Pinched T.par' T.W'.P (T.rB k) (QAGauge.postBox L e k)

def Gates (T : QUNv.TwoRun L) (e : CD.Key) (k : ℕ) : Prop :=
  I1RPShell.Book (T.rA k).Y → QAProtected.Prices.Access (T.rA k).Y (617 * QPConstEx.aT (k+1)) →
  I1TCover.RegDisj (T.rA k).F → I1TCover.RegDisj (T.rB k).F →
  ∀ {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {δ : ℝ} {Wa : ℕ → ℝ},
    (∀ c, 0 ≤ dv c) → 0 ≤ δ → (∀ m, 0 ≤ Wa m) →
      QAGauge.Triangle.GateShift T k (QAGauge.postBox L e k) δ Wa S φ dv

theorem both_at_row (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) (e : CD.Key)
    (h₁ : QUZ.ZC (QAGauge.preBox ρ.L e k) (QRD7.runAG ρ x k) ∧ QUZ.RegF (QRD7.runAG ρ x k) ∧
      QAProtected.Prices.ClearOn (QRD7.runAG ρ x k) (inner ρ.L e k))
    (h₂ : QUZ.ZC (QAGauge.preBox ρ.L e k) (QRD7.runAG ρ y k) ∧ QUZ.RegF (QRD7.runAG ρ y k) ∧
      QAProtected.Prices.ClearOn (QRD7.runAG ρ y k) (inner ρ.L e k))
    (hg : ∃ Ψ, QPD7.GRelF Ψ (QRD7.runAG ρ y k) ((pair ρ x y).rB k))
    (hε : 0 ≤ (QPFRow.W ρ x).P.ε) :
    Pinned (pair ρ x y) e k ∧ Gates (pair ρ x y) e k := by
  obtain ⟨Ψ,hΨ⟩ := hg
  refine ⟨both_at (T := pair ρ x y) (k := k) h₁ h₂ hΨ,?_⟩
  intro hb ha hA hB κ S φ dv δ Wa hd hδ hw
  exact gate_at (T := pair ρ x y) (k := k) h₁.2.2 h₂.2.2 hΨ hε hb ha hA hB hd hδ hw

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem pin_gates (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam (F₀) γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ) :
    QAGauge.Box.Kept (F₀) γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII (T₀) (F₀) γ L e c r
      let D := QAGauge.Box.dom (T₀) (F₀) γ L e c
      ∀ x ∈ D, ∀ y ∈ D, ∀ k < ρ.clock,
        Pinned (pair ρ x y) e k ∧ Gates (pair ρ x y) e k := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx y hy k hk
  let e := QPT2Cover.key (F₀) γ ω L j i
  have hz := kept_zone hγ cut L ω j i t hcap u hu hne keep hlt r hr
  have hg := (kept_rel hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy).1 k hk.le
  exact both_at_row ρ x y e (hz x hx k hk.le) (hz y hy k hk.le) hg (QXFinal.eps_X hγ).1.le

end QAAligned
