import imbrie.QAEncoderProtectedShift
import imbrie.QAPairGeoInv
import imbrie.QAPairRadial
import imbrie.QAGaugeWindowRates

/-! # The physical prefix in the paired provider at the distance profile -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ}
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)

variable {A u : ℕ → ℝ} {S : Finset (QPT1Price.coords e)} {v : ℝ}
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

theorem prefix_widen {W ε t : ℝ} {F : QPRun.RuleFam} {σ : QRS4C.Sec} {w : QPT1Price.RowKey}
    {φ : QPT1Price.coords e → Fin L → ℝ} (hε : 0 < ε) (he : ε ≤ 1) (hW : 2 ≤ W) (ht : t ≤ 159)
    (h : QFEtStart.PrefTwo F γ L e w 2 ε 159 S φ σ x y) :
    QAPair.ForMask F γ L e (QPRLT1.maskL e w) W ε t S φ σ x y := by
  obtain ⟨a,o,p,na,no,np,da,do₁,dp,ea,eo,ep,sa,so,sp⟩ := h
  have hm := QFEcR5.env_rate_mono (by norm_num) hW hε he ht
  exact ⟨a,o,p,na,no,np,da,do₁,dp,fun c hc i => (ea c hc i).trans (hm _ _ _ _),
    fun c hc i => (eo c hc i).trans (hm _ _ _ _),
    fun c hc i => (ep c hc i).trans (hm _ _ _ _),sa,so,sp⟩

def initial (F : QPRun.RuleFam) (p : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : QPRLK.RowKey'') (x y : QPT1Price.coords e → ℝ) :
    let T := shifted F p γ L e n r x y
    I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y :=
  QFEtStart.startIso F.bp (F.P γ) (F.n γ) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x) (QPRLT1.ofBox e y)
    (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) 0 L (F.plus L)

theorem start_from_mask {F : QPRun.RuleFam} {p : I1FRun.Params} {V : Finset (Fin L)}
    {ε : ℝ} {σ : QRS4C.Sec}
    (hε : 0 < ε) (h1 : ε ≤ 1) (hA : 2 ≤ A 0) (hu : 0 ≤ u 0)
    (hu' : u 0 ≤ 159) (hfee : 1 ≤ A 0 * ε ^ (u 0 / 1000000)) (hoff : ∀ c, c ∉ S → x c = y c)
    (hp : QFEtStart.PrefTwo F γ L e r.1 2 ε 159 S φ₀ σ x y) :
    let T := shifted F p γ L e n r x y
    QAGauge.Monitor V (A 0) ε (u 0) S φ₀ d₀ ((QAGauge.rateLedger T A u ε φ₀).a 0)
      (initial F p γ L e n r x y) := by
  have h := QAPair.start_mask (F := F) (γ := γ) (L := L) (e := e) (μ := QPRLT1.maskL e r.1)
    (x := x) (y := y) (S := S) (C := 1000000) (us := u 0) (zero_le_two.trans hA)
    hε h1 hu (by norm_num) hfee hoff (prefix_widen (F := F) (γ := γ) (w := r.1) hε h1 hA hu' hp)
    (fun _ _ => 0)
  exact QAGauge.Monitor.of_inv (K := V) (dv := d₀) (fun _ => abs_nonneg _) h

omit [QRPC.Adm Crec] in
theorem start (hγ : (F₀).InRange γ) (hx : x ∈ D₀) (hc : QAPair.Together S)
    (hv : 0 < v) (hy : ImbrieModel.SLPolar.dil S v x ∈ D₀) (hA : 2 ≤ A 0) (hu : 0 ≤ u 0)
    (hu' : u 0 ≤ 159) (hfee : 1 ≤ A 0 * ε₀ ^ (u 0 / 1000000)) :
    let y := ImbrieModel.SLPolar.dil S v x
    let T := shifted F₀ p₀ γ L e n r x y
    QAGauge.Monitor (Z₀ 0) (A 0) ε₀ (u 0) S φ₀ (fun c => |x c - y c|) ((QAGauge.rateLedger T A u ε₀ φ₀).a 0)
      (initial F₀ p₀ γ L e n r x y) := by
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  have h1 : ε₀ ≤ 1 := (he.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  have hp := QAPair.pref_radial (L := L) (S := S) (x := x) (e := e) (r := r.1) (φ := φ₀) hγ hc
    (QPRLK.Dr''_sub F₀ p₀ γ L e n r hx.1) hv (QPRLK.Dr''_sub F₀ p₀ γ L e n r hy.1)
    (fun c _ => QAPair.dist_le (C := 1000000) (by norm_num) c)
  exact start_from_mask (F := F₀) (γ := γ) (p := p₀) (L := L) (e := e) (n := n) (r := r)
    (V := Z₀ 0) (x := x) (y := ImbrieModel.SLPolar.dil S v x) (S := S) hε h1 hA hu hu' hfee
    (fun c hn => by simp [ImbrieModel.SLPolar.dil,hn]) hp

end Prices
end QAProtected
