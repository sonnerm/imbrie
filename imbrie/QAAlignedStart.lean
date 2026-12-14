import imbrie.QAEncoderProtectedInitialize
import imbrie.QAEncoderDirect
import imbrie.QADualStart
import imbrie.QAGaugeWeightScope
import imbrie.QAPairGeoStart
import imbrie.QAPairInterval

/-! # Simultaneous initialization at the canonical initial correspondence -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {L : ℕ} {e : CD.Key} {ε C : ℝ}
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

def Begin {κ : Type} (T : QUNv.TwoRun L) (e : CD.Key) (ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∃ E : I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y,
    QAGauge.Budget.Running T 0 (inner L e 0) ε S φ dv (QAGauge.Budget.low ε) 150 E ∧
    QAGauge.Budget.Running T 0 (inner L e 0) ε S φ dv (QAGauge.Budget.high ε) 157 E

theorem begin_pair {F : QPRun.RuleFam} {T : QPT2Cat.T2Par} {c : QPT2Cat.T2Class}
    {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ} {S : Finset (QPT2Cat.crd (QPT2Cat.QuC e))}
    (r : QPT2Cat.KRow)
    (hp : ∀ tb, QFEcFrz.Inv (QAGauge.Budget.low ε 0) ε 150 S (QAPair.dist C) (fun k => |x k-y k|) (QAPair.source ε) tb
      (QFEtStart.startIso F.bp (F.P γ) (F.n γ) (QPT2Cat.maskFn (QPT2Cat.Qu e) c)
        (QPT2Cat.ofSample (QPT2Cat.QuC e) x) (QPT2Cat.ofSample (QPT2Cat.QuC e) y)
        (QPT2Cat.ofSample (QPT2Cat.QuC e) x) (QPT2Cat.ofSample (QPT2Cat.QuC e) y)
        0 L (F.plus L)))
    (hq : ∀ tb, QFEcFrz.Inv (QAGauge.Budget.high ε 0) ε 157 S (QAPair.dist C) (fun k => |x k-y k|) (QAPair.source ε) tb
      (QFEtStart.startIso F.bp (F.P γ) (F.n γ) (QPT2Cat.maskFn (QPT2Cat.Qu e) c)
        (QPT2Cat.ofSample (QPT2Cat.QuC e) x) (QPT2Cat.ofSample (QPT2Cat.QuC e) y)
        (QPT2Cat.ofSample (QPT2Cat.QuC e) x) (QPT2Cat.ofSample (QPT2Cat.QuC e) y)
        0 L (F.plus L))) :
    Begin (pair (QPFRow.rowII T F γ L e c r) x y)
      e ε S (QAPair.dist C) (fun k => |x k-y k|) := by
  have hd (k : QPT2Cat.crd (QPT2Cat.QuC e)) := abs_nonneg (x k - y k)
  refine ⟨QFEtStart.startIso F.bp (F.P γ) (F.n γ) (QPT2Cat.maskFn (QPT2Cat.Qu e) c)
      (QPT2Cat.ofSample (QPT2Cat.QuC e) x) (QPT2Cat.ofSample (QPT2Cat.QuC e) y)
      (QPT2Cat.ofSample (QPT2Cat.QuC e) x) (QPT2Cat.ofSample (QPT2Cat.QuC e) y)
      0 L (F.plus L), ?_, ?_⟩
  · exact QAGauge.Monitor.of_inv hd (hp _)
  · exact QAGauge.Monitor.of_inv hd (hq _)

theorem start_pair (hγ : (F₀).InRange γ)
    {T : QPT2Cat.T2Par} {c : QPT2Cat.T2Class} {ι : Type} {b : QPT2Cat.crd (QPT2Cat.QuC e) → Option ι}
    {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ} (h : QPFRowRad.JointP (QPGateL.domRGap T F₀ γ L e c) b x y)
    (hC : 100000 ≤ C) (r : QPT2Cat.KRow) :
    Begin (pair (QPFRow.rowII T F₀ γ L e c r) x y)
      e ε₀ (QPDR.piv b) (QAPair.dist C) (fun k => |x k-y k|) := by
  have ht : ((F₀).n γ).τ0 ≤ 1 := QPConstEx.τT_le_one P.densityBound
  have hx := QAPair.geo_mask ht (QPGateL.domRGap_sub T F₀ γ L e c h.1)
  have hy := QAPair.geo_mask ht (QPGateL.domRGap_sub T F₀ γ L e c h.2.1)
  have he := QPConstEx.epsOf_pos hγ.1
  have hu := (QXFinal.eps_X hγ).2
  have hL : 2/ε₀ ≤ QAGauge.Budget.low ε₀ 0 := by
    unfold QAGauge.Budget.low QAGauge.Triangle.funds; rw [pow_zero]; exact le_of_eq (by ring)
  have hH : 2/ε₀ ≤ QAGauge.Budget.high ε₀ 0 := (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4)
    he.le).trans (QADual.reserve_ge (by positivity) he hu 0)
  have hl := QADual.start_money he hu hC (by norm_num : (150:ℝ) ≤ 159) hL
  have hh := QADual.start_money he hu hC (by norm_num : (157:ℝ) ≤ 159) hH
  have h1 : 1 ≤ C := by linarith
  exact begin_pair (F := F₀) (T := T) (γ := γ) (c := c) (C := C) (S := QPDR.piv b)
    (x := x) (y := y) (e := e) r
    (QAPair.interval hγ L (QAPair.is_interval e) hx hy hl.1 (by norm_num : (0:ℝ) ≤ 150)
      (by norm_num) h1 hl.2 (QAPair.joint_off h))
    (QAPair.interval hγ L (QAPair.is_interval e) hx hy hh.1 (by norm_num : (0:ℝ) ≤ 157)
      (by norm_num) h1 hh.2 (QAPair.joint_off h))

theorem Begin.prior {κ : Type} {t : QUNv.TwoRun L} {A : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    (h : Begin t e ε A φ dv) (hm : QAGauge.Major (inner L e 0) t.Y0 t.W.P.Γ) :
    ∃ E, QAProtected.Prices.Prior t (inner L e) (4/ε) ε A φ dv 0 E := by
  obtain ⟨E,hl,hh⟩ := h
  exact QAProtected.Prices.start_dual (T := t) (K := inner L e) (W := 4/ε) (ε := ε) (S := A) (φ := φ) (dv := dv)
    E hm hl hh

def Begun {κ : Type} (t : QUNv.TwoRun L) (b : CD.Key) (ε : ℝ) (A : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∃ E, QAProtected.Prices.Prior t (inner L b) (4/ε) ε A φ dv 0 E

theorem Begin.at_row {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {A : Finset ρ.κ}
    {φ : ρ.κ → Fin ρ.L → ℝ} {dv : ρ.κ → ℝ}
    (h : Begin (pair ρ x y) e ε A φ dv)
    (hm : QAGauge.Major (inner ρ.L e 0) (QPFRow.start ρ x) (ρ.F.P ρ.γ).Γ) :
    Begun (pair ρ x y) e ε A φ dv := h.prior hm

theorem major_start (hγ : (F₀).InRange γ) {T : QPT2Cat.T2Par} {c : QPT2Cat.T2Class}
    {x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ} (h : x ∈ QPGateL.domRGap T F₀ γ L e c) (r : QPT2Cat.KRow) :
    QAGauge.Major (inner L e 0) (QPFRow.start (QPFRow.rowII T F₀ γ L e c r) x) ((F₀).P γ).Γ := by
  have ht : ((F₀).n γ).τ0 ≤ 1 := QPConstEx.τT_le_one P.densityBound
  have hx := QAPair.geo_mask ht (QPGateL.domRGap_sub T F₀ γ L e c h)
  exact QAGauge.geo_major_start (ω := QPT2Cat.ofSample (QPT2Cat.QuC e) x) (μ := QPT2Cat.maskFn (QPT2Cat.Qu e) c) hγ
    (fun i hi => (hx i hi).1) (inner L e 0)

theorem prior (hγ : (F₀).InRange γ)
    {T : QPT2Cat.T2Par} {c : QPT2Cat.T2Class} {ι : Type} {b : QPT2Cat.crd (QPT2Cat.QuC e) → Option ι}
    {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ} (h : QPFRowRad.JointP (QPGateL.domRGap T F₀ γ L e c) b x y)
    (r : QPT2Cat.KRow) :
    Begun (L := L) (pair (QPFRow.rowII T F₀ γ L e c r) x y) e ε₀ (QPDR.piv b) (QAPair.dist 100000)
      (fun k => |x k-y k|) := by
  have hb := start_pair (x := x) (y := y) (b := b) (e := e) (c := c) (T := T) (C := 100000) hγ h le_rfl r
  exact Begin.at_row (ρ := QPFRow.rowII T F₀ γ L e c r) (x := x) (y := y) hb
    (major_start (L := L) (e := e) (c := c) (T := T) (x := x) hγ h.1 r)

end QAAligned
