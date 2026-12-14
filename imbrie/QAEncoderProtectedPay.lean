import imbrie.QAEncoderProtectedTested
import imbrie.QAEncoderProtectedShape
import imbrie.QAEncoderProtectedCharge
import imbrie.QAEncoderProtectedZone
import imbrie.QALocalK
import imbrie.QAEncoderProtectedSwing
import imbrie.QAPairGeoFee

/-! # The tested guard bound dominates the physical rotation loss -/


set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX.RS

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}

local notation "V₀" => Local.windows Crec P L e

local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)

variable {A u : ℕ → ℝ} {S : Finset (QPT1Price.coords e)} {v : ℝ}
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀
local notation "Λ₀" => QAGauge.rateLedger TG A u ε₀ φ₀

local notation "ZA" => QUNv.TwoRun.zA TG j
local notation "ZB" => QUNv.TwoRun.zB TG j
local notation "gA" => QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W TG)) ZA (QUNv.TwoRun.reg TG j) (QUNv.TwoRun.bs TG j) (QUNv.TwoRun.tA TG j)
local notation "gB" => QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W' TG)) ZB (QUNv.TwoRun.reg TG j) (QUNv.TwoRun.bs TG j) (QUNv.TwoRun.tB TG j)
variable {D : Finset (Fin L)} {m : ℕ} {w : ℝ} {s : Fin L} {M M' : MBL.Op L}

theorem pay_contact (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    (hA : ∀ i ≤ j, 1 ≤ A (i+1)) (ha : Monotone A)
    (hu : ∀ i ≤ j, 93 ≤ u (i+1)) (hu' : Antitone u) (hup : u (j+1) ≤ 158)
    {E : I1RLDefs.LocIso (QUNear.UL L) ((TG).zA j) ((TG).zB j)}
    (hm : QAGauge.Monitor (V₀ j) (A (j+1)) ε₀ (u (j+1)) S φ₀ d₀ ((Λ₀).z j) E)
    (h : Shape D M s m) (hg : QPConstEx.aT (j+1) ≤ m) (hD : D ⊆ Z₀ (j+1))
    (hM : ‖M‖ ≤ |w| * (QPConstEx.PT ε₀).Γ ^ m) (ν : I1OpStep.TIx L ((TG).bs j))
    (hν : (clip L (I1VCompose.tS ν) ∩ D).Nonempty) :
    512 * (m:ℝ) * (2 * ‖M‖ * ‖((TG).tB j ν.1).val - ((TG).tA j ν.1).val‖) ≤
      QAGauge.pay (QAGauge.Triangle.toll j * A (j+1)) ε₀ (u (j+1)) S φ₀ d₀ w m s := by
  have hh := hν.mono (Finset.inter_subset_inter (Finset.Subset.refl _) hD)
  have ht := zone_test hγ hr hj ν hh
  have hc := zone_guard hr hj hh
  have hw : (I1VCompose.tS ν).len ≤ 216 * QPConstEx.aT (j+1) := by
    exact_mod_cast guard_width (register hγ hr) ν
  have hsz : (clip L (I1VCompose.tS ν)).card ≤ 216 * m :=
    (QULk.card_clip_le _).trans (hw.trans (Nat.mul_le_mul_left _ hg))
  have hz := Local.region (y := y) hs hγ hr hx
  have hk : (clip L (I1OpStep.tB ν)).card ≤ 216 * m + 1 :=
    (Finset.card_le_card (clip_mono ((hz.guard j hj).BS _ (List.get_mem _ ν.1)))).trans
      (Nat.le_succ_of_le hsz)
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  have hu0 : 0 ≤ u (j+1) := le_trans (by norm_num) (hu j le_rfl)
  have hW : 0 ≤ A (j+1) := zero_le_one.trans (hA j le_rfl)
  have hb := Local.kb_bound (A := A) (u := u) (S := S) (φ := φ₀) hs hγ hr hx hy hj ν hc hA ha hu hu' hm
  have hf := tested_floor hγ hr hx ht
  have ht' := tested_bound (y := y) hs hγ hr hx ν ht
  exact guard_paid (j := j) (K := clip L (I1OpStep.tB ν)) (D := clip L (I1VCompose.tS ν))
    (s := s) (S := S) (φ := φ₀) (dv := d₀) (w := w) (u := u (j+1)) hε (he.le.trans (QPConstEx.εb_le_δT _)) (he.le.trans (QPConstEx.εb_le_ePre _))
    hg hk hW hf (fun _ => abs_nonneg _) (fun c _ => guard_slope hu0 hup h.size
      h.interval h.anchor hν hsz (QULk.clip_interval _) c.1.1) hb ht' (norm_nonneg _)
    (norm_nonneg _) hM

theorem pay_rot (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    (hA : ∀ i ≤ j, 1 ≤ A (i+1)) (ha : Monotone A)
    (hu : ∀ i ≤ j, 93 ≤ u (i+1)) (hu' : Antitone u) (hup : u (j+1) ≤ 158)
    {E : I1RLDefs.LocIso (QUNear.UL L) ((TG).zA j) ((TG).zB j)}
    (hm : QAGauge.Monitor (V₀ j) (A (j+1)) ε₀ (u (j+1)) S φ₀ d₀ ((Λ₀).z j) E)
    (h : Shape D M s m) (hg : QPConstEx.aT (j+1) ≤ m) (hD : D ⊆ Z₀ (j+1))
    (hM : ‖M‖ ≤ |w| * (QPConstEx.PT ε₀).Γ ^ m) :
    swung (gA).Tall (gB).Tall M M' ≤ ‖M' - M‖ +
      QAGauge.pay (QAGauge.Triangle.toll j * A (j+1)) ε₀ (u (j+1)) S φ₀ d₀ w m s := by
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  have hi := QRRA.own_sep_loc F₀ p₀ γ L e r x hl hj
  have hz := Local.region (y := y) hs hγ hr hx
  have hw := zone_watch hs hγ hr hx hy hj
  have hc (ν : I1OpStep.TIx L ((TG).bs j)) : (I1OpStep.sPart L ((TG).reg j)).cell
      (I1OpStep.sCell ((TG).reg j) ((TG).bs j) ν) = clip L (I1VCompose.tS ν) :=
    hz.cell j hj ν
  refine swing_paid (P := (TG).W.P) (P' := (TG).W'.P) (Z := ZA) (Z' := ZB)
    (M := M) (M' := M') (n := m) (δ := QAGauge.pay (QAGauge.Triangle.toll j * A (j+1)) ε₀ (u (j+1)) S φ₀ d₀ w m s)
    ((TG).reg j) ((TG).bs j) ((TG).tA j) ((TG).tB j) h.supp
    (fun ν => by rw [hc ν]; exact hw.rotA ν) (fun ν => by rw [hc ν]; exact hw.rotB ν)
    (fun {ν ν'} => hi.cell_inj ν ν') h.size ((QPConstEx.aT_pos _).trans_le hg) ?_ ?_
  · have hε := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).1
    have hW : 0 ≤ A (j+1) := zero_le_one.trans (hA j le_rfl)
    exact Finset.sum_nonneg fun c _ => mul_nonneg
      (QPS2.env_nonneg (by unfold QAGauge.Triangle.toll; positivity) hε.le _ _ _ _) (abs_nonneg _)
  intro ν ht
  rw [hc ν] at ht
  exact pay_contact hs hγ hr hx hy hj hA ha hu hu' hup hm h hg hD hM ν
    (Finset.not_disjoint_iff_nonempty_inter.mp ht)

end Prices
end QAProtected
