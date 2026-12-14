import imbrie.QASourceAtoms
import imbrie.QAPrefixBound
import imbrie.QARadial

/-! # Total prefix cost along an actual free pivot -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel ImbrieModel.SLPolar

namespace QASourceAtoms
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ} {L : ℕ}
  {e : CD.Key} {r : QPRLK.RowKey''} {n : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

theorem line (hγ : (F₀).InRange γ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e)
    (z : QPT1Price.coords e → ℝ) (hz : z ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r.1)) (s t : ℝ) :
    let ω := fun u => QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) u)
    bill ((F₀).P γ) ((F₀).n γ) (QPRLT1.maskL e r.1) 0 L (ω s) (ω t) ≤ 1 / 80 * |t - s| := by
  intro ω
  by_cases hard : ((d : ℕ) : ℤ) ∈ r.1.2.1
  swap
  · have hy : QPRLT1.maskL e r.1 ((d : ℕ) : ℤ) = false := by simp [QPRLT1.maskL, hard, hdQ]
    rw [still _ _ _ _ _ (QUPreLine.line_pivot e z d hd) hy (QUPreLine.onlyField_pivot e z d hd)]
    positivity
  obtain ⟨hτ, hε, he1, ha, hb⟩ := QAPrefixBound.ready hγ
  let p := (F₀).P γ
  let nm := (F₀).n γ
  let ee := nm.ε ^ nm.κpre
  have hl : 0 < nm.τ0 * ee := mul_pos hτ (Real.rpow_pos_of_pos hε _)
  have h := QUJetPref.hyp_ofBox F₀ γ e r.1 hz d hd hdQ hard (C := 1) (C₁ := 24)
    QUJetCalc.witness_abs_le QUJetCalc.witness_abs_deriv_le hτ hε he1
  have hP := QUJetPref.prefixBase_eq (QUJetPref.setup p nm 0) (QUJetPref.setup_ratio _ _ _ hτ) (PX.SB.K p)
  have hBP : |p.γ| * (3 * (1 + 24) / ee) * AFCountInduct.prefixBase (QUJetPref.setup p nm 0) (PX.SB.K p) ≤ 1 :=
    by rw [hP]; exact ha
  have hm := estimate p nm (QPRLT1.maskL e r.1) 0 L ω h hl hBP s t
  rw [hP] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [inv_mul_le_iff₀ hl]
  exact hb.trans_eq (by rw [div_eq_mul_inv, one_div])

theorem radial (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (d : Fin L)
    (hd : (QPRLT1.labL r.1.2.2.1 : Config L) d ≠ QPRLT1.labL r.1.2.2.2 d)
    {x : QPT1Price.coords e → ℝ} (hx : x ∈ QCDom.DStar F₀ p₀ γ L e n r) (u : ℝ) :
    let c := QUT1Zero.kOf e d (QARadial.changed_pivot hr hd).1
    let y := dil {c} u x
    bill ((F₀).P γ) ((F₀).n γ) (QPRLT1.maskL e r.1) 0 L (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) ≤
      1 / 80 * |y c - x c| := by
  intro c y
  have hq := QUPreAe.pivot_resBox (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) hd
  have hz := QPDRA.Dr_sub F₀ p₀ γ L e r.1 hx.1.1
  have hy : Function.update x c (y c) = y := by
    funext j
    by_cases h : j = c
    · subst j; simp
    · simp [y, dil, h]
  have h := line (r := r) hγ d (QARadial.changed_pivot hr hd).1 hq x hz (x c) (y c)
  dsimp only at h
  rw [show QUT1Zero.kOf e d (QARadial.changed_pivot hr hd).1 = c from rfl, Function.update_eq_self, hy] at h
  exact h

end QASourceAtoms
