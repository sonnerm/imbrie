import imbrie.QAExteriorRun
import imbrie.QAExteriorCols
import imbrie.QASelectedCost

/-! # No residual atom charge at the selected core -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "Y₀" => QAMultiCore.middle r τ
local notation "w₀" => QPRLT1.labL (Prod.snd (Prod.snd (Prod.snd (Prod.fst r))))

local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)

variable {x y : QPT1Price.coords e → ℝ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

theorem exterior (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ)
    (ho : ∀ c, c ∉ QARadial.columns e B₀ → x c = y c) :
    Exterior T₀ (I1OpStep.tB τ) k := by
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr
  have aux : ∀ I : PP.Iv, 0 ≤ I.hi → Far (I1OpStep.tB τ) k I →
      QLRun.LocEq (clip L I) ((T₀).rA (k+1)).Y ((T₀).rB (k+1)).Y := by
    intro I hi hf
    have ha := off_far h (register hγ hr) hi hf ho
    have hw : QAExterior.Window Crec P γ L e n r (exteriorRec (k+1) I) :=
      ⟨hγ,hr,h.lt,hi⟩
    change QLRun.LocEq _ (QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x)
      (fun _ _ => false) x (k+1)).Y
      (QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e y) (fun _ _ => false) y (k+1)).Y
    rw [QUO2aRun.runR_own, QUO2aRun.runR_own]
    exact QAExterior.interval hw (hl x hx) (hl y hy) ha
  constructor
  · rintro ⟨z,hz⟩
    have hh := (Finset.mem_filter.mp hz).2
    let u := (I1OpStep.tB τ).lo - 500000 * (QPConstEx.aT (k+1) : ℤ)
    have hu : 0 ≤ u := by dsimp [u]; omega
    refine QPLR.locEq_mono (aux ⟨0,u,hu⟩ hu (Or.inl le_rfl)) ?_
    intro w hw
    exact mem_clip.mpr ⟨Int.natCast_nonneg _,le_of_lt (Finset.mem_filter.mp hw).2⟩
  · rintro ⟨z,hz⟩
    have hh := (Finset.mem_filter.mp hz).2
    let u := (I1OpStep.tB τ).hi + 500000 * (QPConstEx.aT (k+1) : ℤ)
    have hu : u ≤ (L : ℤ) := by dsimp [u]; omega
    refine QPLR.locEq_mono (aux ⟨u,L,hu⟩ (Int.natCast_nonneg _) (Or.inr le_rfl)) ?_
    intro w hw
    exact mem_clip.mpr ⟨le_of_lt (Finset.mem_filter.mp hw).2,by change (w.val : ℤ) ≤ L; omega⟩

theorem clean_start (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ)
    (ho : ∀ c, c ∉ QARadial.columns e B₀ → x c = y c) :
    ∃ D, At T₀ (k+1) (stable T₀ (k+1) J₀ w₀ Y₀) D 0 :=
  start_protected hs hγ hr hx hy h (exterior hs hγ hr hx hy h ho)

end QAProtected
