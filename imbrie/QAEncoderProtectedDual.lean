import imbrie.QAEncoderProtectedCommit
import imbrie.QADual
import imbrie.QAGaugeWindowMajorStep

/-! # Carrying two rates on a shared correspondence -/


set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAProtected
namespace Prices

variable {L N j : ℕ} {T : QUNv.TwoRun L} {K V : ℕ → Finset (Fin L)} {ε W : ℝ}
  {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

def LowAfter (W : ℝ) (j : ℕ) := QAGauge.Triangle.funds W j + 3 * QAGauge.Triangle.toll j * W
def HighAfter (W ε : ℝ) (j : ℕ) := QADual.reserve W ε (j+1) / 2

structure Prior (T : QUNv.TwoRun L) (K : ℕ → Finset (Fin L)) (W ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (j : ℕ) (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) : Prop where
  reg : (T.rB j).F = (T.rA j).F
  major : QAGauge.Major (K j) (T.rA j).Y T.W.P.Γ
  low : QAGauge.Monitor (K j) (QAGauge.Triangle.funds W j) ε 150 S φ dv
    ((QAGauge.rateLedger T (QAGauge.Triangle.funds W) (fun _ : ℕ => (150 : ℝ)) ε φ).a j) e
  high : QAGauge.Monitor (K j) (QADual.reserve W ε j) ε 157 S φ dv
    ((QAGauge.rateLedger T (QADual.reserve W ε) (fun _ : ℕ => (157 : ℝ)) ε φ).a j) e

structure Passed (T : QUNv.TwoRun L) (V : ℕ → Finset (Fin L)) (W ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (j : ℕ) (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)) : Prop where
  major : QAGauge.Major (V j) (T.zA j) T.W.P.Γ
  low : QAGauge.Monitor (V j) (LowAfter W j) ε 150 S φ dv
    ((QAGauge.rateLedger T (QAGauge.Triangle.funds W) (fun _ : ℕ => (150 : ℝ)) ε φ).z j) E
  high : QAGauge.Monitor (V j) (HighAfter W ε j) ε 157 S φ dv
    ((QAGauge.rateLedger T (QADual.reserve W ε) (fun _ : ℕ => (157 : ℝ)) ε φ).z j) E

theorem Prior.regs {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y} (h : Prior T K W ε S φ dv j e) :
    QUP3.regAt T.W' (T.bs j) (T.rB j) = T.reg j := by
  unfold QUP3.regAt
  have hk : (T.rB j).Y.st.k = (T.rA j).Y.st.k := e.k_eq
  rw [T.hpar,hk,h.reg]

theorem Passed.advance (ok : T.OK N) (hj : j < N)
    {E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)}
    (h : Passed T V W ε S φ dv j E)
    (hr : QUP3.regAt T.W' (T.bs j) (T.rB j) = T.reg j)
    (g : StrongInputs T j (K (j+1)) (V j))
    (hl : AfterCommit T j ok hj (K (j+1)) (QAGauge.Triangle.funds W) (fun _ : ℕ => (150 : ℝ)) ε S φ dv E)
    (hh : AfterCommit T j ok hj (K (j+1)) (QADual.reserve W ε) (fun _ : ℕ => (157 : ℝ)) ε S φ dv E) :
    ∃ e, Prior T K W ε S φ dv (j+1) e := by
  have hm : QAGauge.Major (K (j+1)) (T.rA (j+1)).Y T.W.P.Γ :=
    h.major.step (P := T.W.P) g.sub g.p2 g.bb (T.reg j) (T.bs j) (T.tA j) (T.cnj j)
  have key : ∀ R : PP.Reg, R = T.reg j →
      ∃ e : I1RLDefs.LocIso (QUNear.UL L) (T.rA (j+1)).Y
          (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) R (T.bs j) (T.tB j)) (T.cnj j)),
        QAGauge.Monitor (K (j+1)) (QAGauge.Triangle.funds W (j+1)) ε 150 S φ dv
          ((QAGauge.rateLedger T (QAGauge.Triangle.funds W) (fun _ : ℕ => (150 : ℝ)) ε φ).a (j+1)) e ∧
        QAGauge.Monitor (K (j+1)) (QADual.reserve W ε (j+1)) ε 157 S φ dv
          ((QAGauge.rateLedger T (QADual.reserve W ε) (fun _ : ℕ => (157 : ℝ)) ε φ).a (j+1)) e := by
    rintro _ rfl
    exact ⟨committed T j ok hj E,hl,hh⟩
  obtain ⟨e,he,he'⟩ := key _ hr
  exact ⟨e,hr,hm,he,he'⟩

def PassLoop (T : QUNv.TwoRun L) (K V : ℕ → Finset (Fin L)) (N : ℕ) (W ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∀ j < N, ∀ e, Prior T K W ε S φ dv j e → ∃ E, Passed T V W ε S φ dv j E

def CommitLoop (T : QUNv.TwoRun L) (K V : ℕ → Finset (Fin L)) (N : ℕ) (W ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∀ j < N, QUP3.regAt T.W' (T.bs j) (T.rB j) = T.reg j →
      ∀ E, Passed T V W ε S φ dv j E → ∃ e, Prior T K W ε S φ dv (j+1) e

theorem dual_loop (h0 : ∃ e, Prior T K W ε S φ dv 0 e)
    (hp : PassLoop T K V N W ε S φ dv) (hc : CommitLoop T K V N W ε S φ dv) (hj : j < N) :
    (∃ e, Prior T K W ε S φ dv j e) ∧ ∃ E, Passed T V W ε S φ dv j E := by
  have hrun : ∀ i ≤ N, ∃ e, Prior T K W ε S φ dv i e := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro h
      obtain ⟨e,he⟩ := ih (Nat.le_of_succ_le h)
      obtain ⟨E,hE⟩ := hp i h e he
      exact hc i h he.regs E hE
  obtain ⟨e,he⟩ := hrun j hj.le
  exact ⟨⟨e,he⟩,hp j hj e he⟩

theorem window_low {Y Z : PX.PW.GState L} {U V : Finset (Fin L)}
    {site : κ → ℤ} {tb : κ → Y.st.aIdx → ℝ} {e : I1RLDefs.LocIso (QUNear.UL L) Y Z}
    (hw : W ≤ ε ^ ((93:ℝ)-150)) (hv : V ⊆ U) (hd : ∀ c z, lengthAt (site c) z ≤ φ c z)
    (h : QAGauge.Monitor U W ε 150 S φ dv tb e) : WindowEstimate V ε S site dv Y Z :=
  ⟨W,150,φ,tb,by norm_num,hw,hd,e,⟨fun i hi => h.atom i (hi.trans hv),
    fun q hq => h.pend q (hq.trans hv)⟩,fun i hi => h.ord i (hi.trans hv)⟩

theorem compare_dual {site : κ → ℤ}
    (hW : 0 ≤ W) (hw : W ≤ ε ^ ((93:ℝ)-150))
    (hd : ∀ c z, lengthAt (site c) z ≤ φ c z) (hv : ∀ j < N, V j ⊆ K j)
    (h0 : ∃ e, Prior T K W ε S φ dv 0 e)
    (hp : PassLoop T K V N W ε S φ dv) (hc : CommitLoop T K V N W ε S φ dv) :
    Comparison T V N ε S site dv := by
  intro j hj
  obtain ⟨⟨_,h⟩,_,h'⟩ := dual_loop h0 hp hc hj
  have hl : LowAfter W j ≤ QAGauge.Triangle.funds W (j+1) := by
    have hn := (div_nonneg hW (by norm_num : (0:ℝ) ≤ 2)).trans (QAGauge.Triangle.fund_bounds hW (j+1)).1
    exact (le_add_of_nonneg_right (mul_nonneg (QADual.toll_bounds j).1 hn)).trans
      (QADual.low_room hW j)
  exact ⟨window_low ((QAGauge.Triangle.fund_bounds hW j).2.trans hw) (hv j hj) hd h.low,
    window_low (hl.trans ((QAGauge.Triangle.fund_bounds hW (j+1)).2.trans hw)) (Finset.Subset.refl _) hd h'.low⟩

end Prices
end QAProtected
