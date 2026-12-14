import imbrie.QACoreM4
import imbrie.QFEtCol

/-!
# Type I core scaling from equality on a local set of reads

Use the Type II scaling theorem with the history and mask of the Type I
row. Both disorders in the comparison pass the birth gap tests. The only
remaining comparison is locality of one birth matrix at these disorders.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS ImbrieModel.SLPolar QACoreM4

namespace QALocalBirth

/-- The class run reads only the mask and the history. -/
def cls (r : QPT1Price.RowKey) : QPT2Cat.T2Class := ⟨r.2.1, QPRLT1.decH r.1, [], []⟩

def recOf (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) : FH.BirthRec := ⟨k, q.1, q.2.1, q.2.2⟩

variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key}
  {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}

theorem gapQ {x : QPT1Price.coords e → ℝ} (hx : x ∈ QCDom.DStar F T.fp γ L e n r) :
    QFGeoFrz.GapQ T F γ L e (cls r.1) (QPRLT1.ofBox e x) := by
  intro j q hq hbox
  apply QUDRBirth.gapOK_of_Dr (r := r.1) (k := j) hx.1.1 hq
  rw [QUDRBirth.zL_k]
  exact hbox

/-- The two dilations agree on all fields read by the birth locality theorem. -/
theorem agree {b : FH.BirthRec} (hb : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QPT1Def.resBox e)
    (x : QPT1Price.coords e → ℝ) (u : ℝ) :
    QRM11L.AgreeRd F γ L b
      (QPRLT1.ofBox e (dil (QARadial.columns e (I1WRun.boxS F.bp (F.P γ) 0 L (b.k+1) b.S)) u x))
      (QRM11L.smulD u (QPRLT1.ofBox e x)) := by
  let Q := I1WRun.boxS F.bp (F.P γ) 0 L (b.k+1) b.S
  refine ⟨fun z hz => ?_, fun hz => ?_⟩
  · have h : z ∈ CD.box e := QPRLT1.resBox_subset_box e (hb hz)
    have hin : ∀ a, QFEtCol.mk e h a ∈ QARadial.columns e Q :=
      fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hz⟩
    have H := QFEtCol.ofBox_dil_site e (QARadial.columns e Q) u x h
    rw [ite_eq_left (hin 0), ite_eq_left (hin 1), ite_eq_left (hin 2)] at H
    exact H
  · have h0 : (0 : ℤ) ∈ Q.sites := hz
    have hm : (-1 : ℤ) ∈ CD.box e := by
      have h := hb hz
      simp only [QPT1Def.resBox, CD.box, Finset.mem_Icc] at h ⊢
      omega
    have hh : (-1 : ℤ) ∈ Finset.Icc (Q.lo-1) Q.hi := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp h0
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hin : QFEtCol.mk e hm 2 ∈ QARadial.columns e Q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hh⟩⟩
    have H := (QFEtCol.ofBox_dil_site e (QARadial.columns e Q) u x hm).2.2
    rw [ite_eq_left hin] at H
    exact H

/-- The actual signed gap at a configuration of the disorder. -/
def gap (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (r : QPRLK.RowKey'')
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) (ω : Disorder) : ℝ :=
  let A := QRM11L.KBd T F γ L e (cls r.1) (recOf k (QFEtM4.qOf r τ)) ω
  let B := clip L (QFEtM4.qOf r τ).2.1
  let S := clip L (QFEtM4.qOf r τ).2.2
  I1WRun.lam A B S (QFEtM4.ycOf r τ) (QFEtM4.zaOf r τ) -
    I1WRun.lam A B S (QFEtM4.ycOf r τ) (QFEtM4.zbOf r τ)

theorem lead_eq (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (r : QPRLK.RowKey'')
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) (x : QPT1Price.coords e → ℝ) :
    lead F T.fp γ e r τ x = gap T F γ e r τ (QPRLT1.ofBox e x) := by
  unfold lead
  rw [QUCore.lamD_own]
  rfl

theorem gap_scale (h : QRM11L.KBHomU T F γ) (e : CD.Key) (r : QPRLK.RowKey'')
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) (ω : Disorder) {u : ℝ} (hu : 0 < u) :
    gap T F γ e r τ (QRM11L.smulD u ω) = u * gap T F γ e r τ ω := by
  unfold gap
  dsimp only
  rw [h _ _ _ _ _ u hu, QRM11W.lam_smul _ _ _ _ hu, QRM11W.lam_smul _ _ _ _ hu, mul_sub]

def Compare (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : QPT1Price.RowKey)
    (b : FH.BirthRec) (ω ω' : Disorder) : Prop :=
  QPGLoc.BirthLoc (QPT1Def.WT F T.fp γ ω).P (QPT1Def.WT F T.fp γ ω').P
    (QRM11L.zD T F γ L e (cls r) ω b.k) (QRM11L.zD T F γ L e (cls r) ω' b.k) b.C b.B

theorem gap_eq_of_compare (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) {ω ω' : Disorder}
    (h : Compare T F γ L e r.1 (recOf k (QFEtM4.qOf r τ)) ω ω') :
    gap T F γ e r τ ω' = gap T F γ e r τ ω := by
  obtain ⟨_, el, hv, ha, hb⟩ := h
  have he : QRM11L.KBd T F γ L e (cls r.1) (recOf k (QFEtM4.qOf r τ)) ω' =
      QRM11L.KBd T F γ L e (cls r.1) (recOf k (QFEtM4.qOf r τ)) ω :=
    QPGLoc.birthOp_eq (P := (QPT1Def.WT F T.fp γ ω).P) (P' := (QPT1Def.WT F T.fp γ ω').P) el hv
      (QPGLoc.b_eq_of (P := (QPT1Def.WT F T.fp γ ω).P) (P' := (QPT1Def.WT F T.fp γ ω').P) rfl el.k_eq) ha hb
  unfold gap
  rw [he]

section Family
variable {Crec : QRPC.ConstRec} {P : DisorderLaw}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

/-- The remaining comparison needs only a pair consisting of a partial
dilation in the row domain and the global dilation of its starting point. -/
theorem onRays_of_local
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    (htest : ∀ x ∈ QCDom.DStar F₀ p₀ γ L e n r,
      QUGCbStmt.Tested F₀ γ L e r.1 x k (QFEtM4.qOf r τ))
    (hloc :
      let S := QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2)
      let b := recOf k (QFEtM4.qOf r τ)
      ∀ x ∈ QCDom.DStar F₀ p₀ γ L e n r, ∀ u : ℝ, 0 < u →
        dil S u x ∈ QCDom.DStar F₀ p₀ γ L e n r →
        let ω := QPRLT1.ofBox e (dil S u x)
        let ω' := QRM11L.smulD u (QPRLT1.ofBox e x)
        QRM11L.AgreeRd F₀ γ L b ω ω' →
        QFGeoFrz.GapQ T₀ F₀ γ L e (cls r.1) ω →
        QFGeoFrz.GapQ T₀ F₀ γ L e (cls r.1) ω' →
        Compare T₀ F₀ γ L e r.1 b ω ω') :
    QARay.OnRays (QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2))
      (QCDom.DStar F₀ p₀ γ L e n r) (lead F₀ p₀ γ e r τ) := by
  intro x hx u hu hy
  have ht := htest x hx
  have hb : QUBxRowsRef.bbox F₀ γ L k (QFEtM4.qOf r τ).2.2 ⊆ QPT1Def.resBox e := ht.2.2
  have he := hloc x hx u hu hy (agree (b := recOf k (QFEtM4.qOf r τ)) hb x u)
    (gapQ (T := T₀) hy) (QFGeoConsLink.gapQScl_F3g P QUConst.qStar γ _ _ _ _ u hu (gapQ (T := T₀) hx))
  have hK := QRM11L.kbHomU_of_runScl (QRGLScl.runScl_F3g' (Crec := Crec) P QUConst.qStar γ)
  exact (lead_eq T₀ F₀ γ e r τ _).trans ((gap_eq_of_compare τ he).symm.trans
    ((gap_scale hK e r τ _ hu).trans (congrArg (u * ·) (lead_eq T₀ F₀ γ e r τ x).symm)))

end Family

end QALocalBirth
