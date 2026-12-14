import imbrie.QAAlignedOne
import imbrie.QAAlignedHistory
import imbrie.QAAlignedPrepare
import imbrie.QAAlignedRadii
import imbrie.QAAlignedReady
import imbrie.QAEncoderSamples
import imbrie.QAPairGeoStart

/-! # All earlier passes supply the size history for the next pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

def Each (t : QUNv.TwoRun L) (e : CD.Key) (N : ℕ) (ε : ℝ)
    (S : Finset (QPT2Cat.crd (QPT2Cat.QuC e))) (d : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) : Prop :=
  ∀ k < N, QAProtected.Prices.Past t (QAGauge.postBox L e) (4/ε) ε S (QAPair.dist 100000) d k → ∀ E,
    QAProtected.Prices.Prior t (inner L e) (4/ε) ε S (QAPair.dist 100000) d k E →
    ∃ E', QAProtected.Prices.Passed t (QAGauge.postBox L e) (4/ε) ε S (QAPair.dist 100000) d k E'

theorem each (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) (hsmall : QAShell.UniformSmall P) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.Box.dom T₀ F₀ γ L e c

      ∀ (b : QPT2Cat.crd (QPT2Cat.QuC e) → Option (Fin c.rows.length)) x y, QPFRowRad.JointP D b x y →
        Each (pair ρ x y) e ρ.clock ε₀ (QPDR.piv b) (fun z => |x z-y z|) := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D b x y hxy k hk hPast E hPre
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  have hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock := fun z =>
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) r z ρ.clock
      (Nat.le_succ_of_le (hlt r hr).le)

  let T := pair ρ x y
  have hok := QAAligned.ok (hR x) (hR y)
  have hx := hxy.1
  have hy := hxy.2.1
  have hr' := gate_read hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy k hk
  obtain ⟨ha,hb⟩ := both_access hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy k hk
  obtain ⟨hd,hs₁,hs₂⟩ := ready hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy k hk
  have hg := (pin_gates hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy k hk).2
  have hF := (floors (T := T₀) (L := L) (e := e) (c := c) (x := x) (y := y) hγ hx.1 hy.1 r k).1
  have hP := prepare (e := e) (c := c) (L := L) (k := k) hγ r x y hok hk hr' hd (ha.zone _) (hb.zone _) hF
  have hclk : (T.rA k).Y.st.k = k+1 :=
    (QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ x) (R := T.R) (cn := T.cn)
      (ω := ρ.emb x) (o := 0) (ρ.F.D ρ.L) (hR x).valid (hR x).start (hR x).hs (hR x).hA ρ.clock
      (hR x).hfd (hR x).hck k hk.le).k
  have hist := history hγ cut hl L ω j i t hcap u hu hne keep hlt r hr x hx y
  have hw := width_row (L := L) (e := e) (c := c) (C := 100000) hγ le_rfl r x hx.1 y hy.1
    (QPDR.piv b) (QAPair.joint_off hxy) (hR x) k hk hr' hPre.reg E (QAGauge.postBox L e k)
  have hsp := QAShell.spatial_II (L := L) (x := x) (y := y) (Q := QPT2Cat.QuC e) (hsmall hγ).1 hx.2 hy.2 (QPDR.piv b)
  exact one_pass (t := T) (e := e) (k := k) (S := QPDR.piv b) hγ hsmall hok hk rfl hr' hclk ha hP hd hs₁ hs₂ hg
    (initial_part ρ x y) hist (fun _ => abs_nonneg _) hsp hw hPast hPre

end QAAligned
