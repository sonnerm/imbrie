import imbrie.QAAlignedEach
import imbrie.QAAlignedStart
import imbrie.QAEncoderDirectTiny
import imbrie.QAEncoderDirectWindow

/-! # Two simultaneous comparison estimates throughout the aligned trajectory -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem end_pass {t : QUNv.TwoRun L} {e : CD.Key} {N : ℕ} {ε : ℝ}
    {S : Finset (QPT2Cat.crd (QPT2Cat.QuC e))}
    {d : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (ha : Begun t e ε S (QAPair.dist 100000) d)
    (hb : Each t e N ε S d)
    (hc : QAProtected.Prices.CommitLoop t (inner L e) (QAGauge.postBox L e) N (4/ε) ε S
      (QAPair.dist 100000) d) :
    (∃ E, QAProtected.Prices.Prior t (inner L e) (4/ε) ε S (QAPair.dist 100000) d 0 E) ∧
      QAProtected.Prices.PassLoop t (inner L e) (QAGauge.postBox L e) N (4/ε) ε S
        (QAPair.dist 100000) d :=
  ⟨ha, QAProtected.Prices.pass_past ha hc hb⟩

theorem pass_all (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) (hsmall : QAShell.UniformSmall P) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.BoxSafe.dom T₀ F₀ γ L e c

      ∀ (b : QPT2Cat.crd (QPT2Cat.QuC e) → Option (Fin c.rows.length)) x y,
        QPFRowRad.JointP D b x y →
        let t := pair ρ x y
        let d := fun k => |x k-y k|
        (∃ E, QAProtected.Prices.Prior t (inner L e) (4/ε₀) ε₀ (QPDR.piv b)
          (QAPair.dist 100000) d 0 E) ∧
        QAProtected.Prices.PassLoop t (inner L e) (QAGauge.postBox L e) ρ.clock (4/ε₀) ε₀
          (QPDR.piv b) (QAPair.dist 100000) d := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D b x y hxy
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u

  have hd : QPFRowRad.JointP (QAGauge.Box.dom T₀ F₀ γ L e c) b x y := ⟨hxy.1.1,hxy.2.1.1,hxy.2.2⟩
  have hD : QPFRowRad.JointP (QPGateL.domRGap T₀ F₀ γ L e c) b x y := ⟨hd.1.1,hd.2.1.1,hd.2.2⟩
  have h0 := prior (T := T₀) (e := e) (L := L) (c := c) (b := b) (x := x) (y := y) hγ hD r
  have h1 := each hγ cut hs hl hsmall L ω j i t hcap u hu hne keep hlt r hr b x y hd
  have H := all_setup hγ cut hs hl L ω j i t hcap u hu hne keep hlt r hr x hxy.1 y hxy.2.1
  have he := small_of_inRange hγ
  have hcl := H.commit_loop (S := QPDR.piv b)
    (site := fun k : QPT2Cat.crd (QPT2Cat.QuC e) => k.1.1) (W := 4 / ε₀) he he.four
  exact end_pass h0 h1 hcl

end QAAligned
