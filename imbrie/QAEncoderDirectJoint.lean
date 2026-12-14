import imbrie.QAEncoderDirectRead
import imbrie.QAEncoderDirectWindow
import imbrie.QAEncoderDirectPrice
import imbrie.QAEncoderDirectTiny
import imbrie.QAAlignedAudit
import imbrie.QAGaugeAlignedLow
import imbrie.QAGaugeAlignedTail
import imbrie.QAGaugeAlignedClock
import imbrie.QAGaugeAlignedVisible
import imbrie.QAWideNumbers

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel
namespace QAAligned

variable {P : DisorderLaw} {γ : ℝ}
local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => QXFinal3.F3g C₀ P q₀
local notation "T₀" => QXFinal3.T3g C₀ P q₀
local notation "ε₀" => QPConstEx.epsOf γ
local notation "φ₀" => (fun L e => QFEgNeed.phiDist (L := L)
  (fun k : QPT2Cat.crd (QPT2Cat.QuC e) => Prod.fst (Subtype.val k)) 100000)


def PassRows (cut : QPBXTCStop.CutFam F₀ γ) : Prop :=
  QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
    let ρ := QPFRow.rowII T₀ F₀ γ L e c r
    let D := QAGauge.BoxSafe.dom T₀ F₀ γ L e c
    ∀ (b : QPT2Cat.crd (QPT2Cat.QuC e) → Option (Fin c.rows.length)) x y,
      QPFRowRad.JointP D b x y →
      let t := pair ρ x y
      let dv := fun k => |x k - y k|
      (∃ E, QAProtected.Prices.Prior t (inner L e) (4 / ε₀) ε₀ (QPDR.piv b) (φ₀ L e) dv 0 E) ∧
        QAProtected.Prices.PassLoop t (inner L e) (QAGauge.postBox L e) ρ.clock (4 / ε₀) ε₀
          (QPDR.piv b) (φ₀ L e) dv

theorem direct_joint (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS C₀ P q₀ (T₀).fp γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) (hp : PassRows cut) :
    QAGauge.Box.Kept F₀ γ cut
      (QAGauge.BoxSafe.Plain T₀ F₀ γ (QAWide.geo F₀ γ QRCI.iTop) (QUFin.Csg C₀ hγ) 2) := by
  intro L ω j i t hf u hu hn keep hlt Pl hP v o ho ρ b lead x y hxy
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  let C := QUFin.Csg C₀ hγ
  let r := c.rows.get v
  have hr := List.get_mem c.rows v
  have hd : QPFRowRad.JointP (QAGauge.Box.dom T₀ F₀ γ L e c) b x y := ⟨hxy.1.1,hxy.2.1.1,hxy.2.2⟩
  have he := small_of_inRange hγ
  have H := all_setup hγ cut hs hl L ω j i t hf u hu hn keep hlt r hr x hxy.1 y hxy.2.1
  obtain ⟨h0,hstep⟩ := hp L ω j i t hf u hu hn keep hlt r hr b x y hxy
  have hw := Setup.window (S := QPDR.piv b)
    (site := fun k : QPT2Cat.crd (QPT2Cat.QuC e) => k.1.1) H he (W := 4 / ε₀) he.four h0 hstep
  obtain ⟨hcore,hscp,htail⟩ := tail_info hγ cut hs hl QRCI.iTop C 2 L ω j i t hf u hu hn keep hlt
    Pl hP v o ho x hd.1 y hd.2.1
  obtain ⟨hcon,hsec,hvis,hterm⟩ :=
    audit hγ cut hs hl L ω j i t hf u hu hn keep hlt r hr x hd.1 y hd.2.1 o hscp htail
  have hrel := (kept_rel hγ cut hs L ω j i t hf u hu hn keep hlt r hr x hd.1 y hd.2.1).2
  have hstart := low_input hP rfl ho hcore hd
  let Ld := QAExact.ledger P γ
  have hLd : QAGauge.Ranges Ld C 2 ε₀ := QAGauge.ledger_ranges P hγ
  have hbox : 2 ≤ C.Cbox := le_rfl
  have hW : (0:ℝ) ≤ 4 / ε₀ := div_nonneg (by norm_num) he.pos.le
  have hW2 : 4 / ε₀ ≤ ε₀ ^ (-(2:ℝ)) := (QAWide.rate_funds P hγ).1
  have hM : 2 + 2 ≤ 150 - Ld.r / 512 * (↑(101024 : ℕ) : ℝ) / 2 := by
    norm_num
    linarith only [hLd.rate]
  have ht := clock_input hγ cut hs hl QRCI.iTop C hbox 2 Ld hLd L ω j i t hf u hu hn keep hlt
    Pl hP v o ho (4 / ε₀) 150 100000 hW (by norm_num)
      ⟨2,101024,by norm_num,hW2,by norm_num,by norm_num,hM⟩ x y hd
  have hpos := visible_cost hγ cut hs hl QRCI.iTop C hbox 2 L ω j i t hf u hu hn keep hlt
    Pl hP v o ho (4 / ε₀) 150 100000 (Ld.r / 512) 101024 hW
      (div_nonneg hLd.pos.le (by norm_num)) (by linarith only [hM]) (by norm_num) (by norm_num) x y hd
  have hG (pl : Config L) : ∀ a ∉ QAGauge.insideS0 L c r, ρ.u pl a = ρ.u' pl a := by
    intro a ha
    by_contra h
    exact ha (changes (L := L) (h := r) (K := fun _ => Finset.univ) T₀ F₀ γ e
      (Finset.subset_univ _) c pl a h).1
  rw [show (QPFRow.val ρ y - lead y) - (QPFRow.val ρ x - lead x) =
    QPFRow.val ρ y - QPFRow.val ρ x - (lead y - lead x) by ring]
  refine (direct_read (ρ := ρ) (x := x) (y := y) (e := e) (l := lead y - lead x)
    (ok H.rx H.ry) H.steps hw hcon hsec (hG _) (hvis _) hstart hterm ht hpos hrel).trans ?_
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (direct_price hLd he hW2 (Pl.kind v k)) (abs_nonneg _)

end QAAligned
