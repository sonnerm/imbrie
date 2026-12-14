import imbrie.QAGaugeWeightHistory
import imbrie.QAGaugeWeightDiscount
import imbrie.QAGaugeWeightMotion
import imbrie.QAGaugeWeightWindow
import imbrie.QAGaugeWindowAnchor

/-! # Inputs shared by the short-residual estimates in Type I and Type II -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator NNReal
open PX

namespace QAGauge.Budget

variable {L N j : ℕ} {T : QUNv.TwoRun L} {B A V : ℕ → Finset (Fin L)} {κ : Type}
  {ρ : ℝ≥0} {ε : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

def high (ε : ℝ) := QADual.reserve (4/ε) ε
def low (ε : ℝ) := Triangle.funds (4/ε)
def anchorW (ε : ℝ) (j n : ℕ) := high ε j * ε ^ (-(n:ℝ)/5)

structure Scope (T : QUNv.TwoRun L) (N j : ℕ) (B A V : ℕ → Finset (Fin L)) (ρ : ℝ≥0)
    (ε : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  history : History T N B A V ε
  tick : j < N
  family : T.W.P = {QPConstEx.PT ε with rq := T.W.P.rq}
  tiny : QAShell.Tiny ε
  pre : ε ≤ QPConstEx.ePre ρ
  small : ε ≤ QPConstEx.δT
  raw : 8 * (32*QPConstExCI.DsT)^2 * ε ≤ 1
  extra : Constants ε
  hd : ∀ c, 0 ≤ dv c
  spatial : Spatial ε S φ dv
  mild : Mild φ
  reach : ∀ u ∈ V j, ∀ z : Fin L, Triangle.within u z (833 * QPConstEx.aT (j+1)) → z ∈ B j
  diam : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) (T.rA j).Y
  roster : GF.Roster T.W.P (T.rA j).Y
  book : I1RPShell.Book (T.rA j).Y
  grade : ∀ i, QPConstEx.aT (j+1) ≤ ((T.rA j).Y.st.ord.entry i).grade
  upper : ∀ i : QULocNF.SelN T.W.P (T.rA j).Y.st, ((T.rA j).Y.st.ord.entry i.1).grade ≤ 2 * QPConstEx.aT (j+1)
  previous : EarlierMajor T V j
  major : Major (B j) (T.rA j).Y T.W.P.Γ

def Anchored (T : QUNv.TwoRun L) (ok : T.OK N) (j : ℕ) (hj : j < N)
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) (V : Finset (Fin L))
    (ε : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∀ i : QULocNF.SelN T.W.P (T.rA j).Y.st, ¬ QUNv.lF T.W.P (T.rA j).Y i.1 →
    residSet T.W.P (T.rA j).Y i ⊆ V → ¬ Weak.Crowded T.W.P (T.rA j).Y.st i.1 →
    let g := (T.rA j).Y.st.ord.entry i.1
    AnchorMotion (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) i.1 ε
      (pay (anchorW ε j g.grade) ε 157 S φ dv g.weight g.grade g.anchor)

def Running (T : QUNv.TwoRun L) (j : ℕ) (K : Finset (Fin L)) (ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (A : ℕ → ℝ) (u : ℝ)
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) : Prop :=
  Monitor K (A j) ε u S φ dv ((rateLedger T A (fun _ => u) ε φ).a j) e

variable (h : Scope T N j B A V ρ ε S φ dv)

include h

theorem Scope.high_one : 1 ≤ high ε j := by
  have he := h.tiny.pos
  have h1 : 1 ≤ 4/ε := (le_div_iff₀ he).2 (by linarith only [h.tiny.one])
  exact h1.trans (QADual.reserve_ge (by positivity) he h.tiny.one j)

theorem Scope.gamma : T.W.P.Γ = ε ^ (161:ℝ) := by
  have hg : T.W.P.B = 162 := congrArg Params.B h.family
  have he : T.W.P.ε = ε := congrArg Params.ε h.family
  unfold Params.Γ
  rw [hg,he]
  norm_num

theorem Scope.gains : 0 ≤ T.W.P.Γ ∧ T.W.P.Γ ≤ ε := by
  have he := h.tiny.pos
  rw [h.gamma]
  exact ⟨by positivity,by simpa only [Real.rpow_one] using h.tiny.power (by norm_num : (1:ℝ) ≤ 161)⟩

theorem Scope.interior : V j ⊆ B j :=
  fun z hz => h.reach z hz z ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

variable {i : (T.rA j).Y.st.ord.idx}
theorem Scope.clock : j ≤ ((T.rA j).Y.st.ord.entry i).grade ∧ 40 ≤ ((T.rA j).Y.st.ord.entry i).grade :=
  ⟨(Nat.le_succ _).trans ((QPConstEx.aT_strictMono.id_le _).trans (h.grade i)),
    (QPConstEx.aT_ge j).trans (h.grade i)⟩

theorem Scope.layer (hw : Local (T.rA j).Y i (B j) ((T.rA j).Y.st.ord.entry i).grade) :
    Layer T j ((T.rA j).Y.st.ord.entry i).grade (window (T.rA j).Y i) ε :=
  h.history.layer h.tick (window_ne _ _) hw.sub (h.grade _) ((hw.card).trans (by omega))

theorem Scope.ref_norm (hw : Local (T.rA j).Y i (B j) ((T.rA j).Y.st.ord.entry i).grade) :
    0 ≤ refNorm (T.rA j).Y i ∧ refNorm (T.rA j).Y i ≤ 1000000 * (1 + (((T.rA j).Y.st.ord.entry i).grade:ℝ))^2 := by
  obtain ⟨he,hg⟩ := h.gains
  have hc := (h.layer hw).card
  have hm := h.history.mass h.tick (window_ne _ _) hw.sub (h.grade _) hc he hg h.major h.previous
    (touching (T.rA j).Y i) (fun a ha => (window_touch _ _ _ ha).2)
  have hj : (j:ℝ) ≤ ((T.rA j).Y.st.ord.entry i).grade := by exact_mod_cast (h.clock (i := i)).1
  have hs : ((window (T.rA j).Y i).card:ℝ) ≤ 3456 * ((T.rA j).Y.st.ord.entry i).grade := by exact_mod_cast hc
  refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,hm.trans ?_⟩
  let g : ℝ := ((T.rA j).Y.st.ord.entry i).grade
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  refine (mul_le_mul (by linarith only [hj] : 5*(j:ℝ)+4 ≤ 5*(1+g)) hs
    (Nat.cast_nonneg _) (by linarith only [hg0])).trans ?_
  calc 5 * (1 + g) * (3456 * g)
      = (1 + g) * (17280 * g) := by ring
    _ ≤ (1 + g) * (1000000 * (1 + g)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hg0]) (by linarith only [hg0])
    _ = 1000000 * (1 + g) ^ 2 := by ring

end QAGauge.Budget
