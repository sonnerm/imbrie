import imbrie.QAGaugeWindowMajor
import imbrie.QAGaugeWindowLowFee
import imbrie.QAGaugeWindowReady
import imbrie.QAGaugeWindowCancel
import imbrie.QAGaugeWindowTight
import imbrie.QAGaugeWindowComm

/-! # Crowded correction bounds for the two monitored runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX

namespace QAGauge

variable {L N j : ℕ} {T : QUNv.TwoRun L} {K V : Finset (Fin L)} {κ : Type}
  {W ε r : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
variable {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y} {tb : κ → (T.rA j).Y.st.aIdx → ℝ}

def lowPrice (T : QUNv.TwoRun L) (j : ℕ) (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    (W ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (tb : κ → (T.rA j).Y.st.aIdx → ℝ) (i : (T.rA j).Y.st.ord.idx) :=
  let g := (T.rA j).Y.st.ord.entry i
  lowFee T.W.P.χ (Weak.win T.W.P (T.rA j).Y.st i) (Weak.win T.W'.P (T.rB j).Y.st (QUNear.eoU e i))
    (|g.weight| * T.W.P.Γ ^ g.grade) (pay W ε r S φ dv g.weight g.grade g.anchor)
    (refNorm (T.rA j).Y i) (refPrice (T.rA j).Y i W ε r S φ dv tb) (tilt (localRef (T.rB j).Y (QUNear.eoU e i)))

theorem PairReady.crowded (h : PairReady T j K V) (hv : V ⊆ K)
    (ok : T.OK N) (hj : j < N) (hP : T.W.P.Valid)
    (hM : Major K (T.rA j).Y T.W.P.Γ) (hA : Monitor K W ε r S φ dv tb e)
    (i : QULocNF.SelN T.W.P (T.rA j).Y.st) (hi : ¬ QUNv.lF T.W.P (T.rA j).Y i.1) (hsub : residSet T.W.P (T.rA j).Y i ⊆ V)
    (hc : Weak.Crowded T.W.P (T.rA j).Y.st i.1) :
    let g := (T.rA j).Y.st.ord.entry i.1
    ‖correction T.W'.P (T.rB j) T.par' (QUNear.eoU e i.1) - correction T.W.P (T.rA j) T.par i.1‖ ≤
      lowPrice T j e W ε r S φ dv tb i.1 ∧
    ‖correction T.W.P (T.rA j) T.par i.1‖ ≤ |correctionFee T.W.P g.grade * g.weight| *
      T.W.P.Γ ^ g.grade := by
  intro g
  have hbase := (resid_base_sub T.W.P (T.rA j).Y i).trans hsub
  have ho := (ord_resid_sub T.W.P (T.rA j).Y i).trans (hsub.trans hv)
  have hd := h.diag i.1 hbase
  have ha := h.left.read i.1 hbase
  have he := ref_herm h.left.herm i.1
  refine ⟨?_,ha.correction_size _ hi hc h.left.disj (h.left.win _ hbase).ne' he hd hP
    (h.grade _) h.low (hM.ord _ ho)⟩
  let C := QUNv.TwoRun.ctx ok j hj e
  have hiB : ¬ QUNv.lF T.W'.P (T.rB j).Y (QUNear.eoU e i.1) := mt (QUNv.lng_eoU C i.1 i.2).mp hi
  have hcB : Weak.Crowded T.W'.P (T.rB j).Y.st (QUNear.eoU e i.1) :=
    (I1RPShell.crowded_iff C.e C.hm ⟨i.1,Finset.subset_univ _⟩).mpr hc
  have hbaseB : (T.rB j).Y.st.part.phys (Weak.base (T.rB j).Y.st (QUNear.eoU e i.1)) ⊆ V := by
    have heq : (T.rB j).Y.st.part.phys (Weak.base (T.rB j).Y.st (QUNear.eoU e i.1)) =
        (T.rA j).Y.st.part.phys (Weak.base (T.rA j).Y.st i.1) := QUNv.base_eoU C i.1
    rw [heq]
    exact hbase
  have hb := h.right.read _ hbaseB
  rw [ha.correction_eq _ hi hc h.left.disj,hb.correction_eq _ hiB hcB h.right.disj,h.same]
  exact lowFee_motion _ (h.left.win _ hbase) (h.right.win _ hbaseB) he (ref_herm h.right.herm _) hd
    (hM.ord _ ho) (hA.ord _ ho) (ref_le _ _)
    (Observe.layer C hA.toObserve (h.left.contact _ ((layer_sub _ _).trans hbase)))

end QAGauge
