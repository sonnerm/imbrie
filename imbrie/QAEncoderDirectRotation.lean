import imbrie.QAEncoderDirectStock
import imbrie.QAEncoderDirectOK
import imbrie.QALocalKCore

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel

namespace QAAligned

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {j : ℕ}
local notation "T" => pair ρ x y

variable {e : CD.Key} {P : DisorderLaw} {ε : ℝ}

variable {A u : ℕ → ℝ} {S : Finset ρ.κ} {φ : ρ.κ → Fin ρ.L → ℝ}
local notation "d1" => (fun c : ρ.κ => |x c - y c|)
local notation "U" => QAGauge.postBox ρ.L e j
local notation "V" => QAGauge.afterZone ρ.L e j

theorem Setup.born (h : Setup ρ e P ε x y)
    (he : 0 < ε) (hle : ε ≤ 1) (hsm : 8 * (32*QPConstExCI.DsT)^2 * ε ≤ 1)
    (hj : j < ρ.clock) (τ : I1OpStep.TIx ρ.L ((T).bs j)) (hc : PX.RS.clip ρ.L (I1VCompose.tS τ) ⊆ V)
    {E : I1RLDefs.LocIso (QUNear.UL ρ.L) ((T).zA j) ((T).zB j)}
    (hA : ∀ m ≤ j, 1 ≤ A (m+1)) (ha : Monotone A)
    (hu : ∀ m ≤ j, 93 ≤ u (m+1)) (hu' : Antitone u)
    (hm : QAGauge.Monitor U (A (j+1)) ε (u (j+1)) S φ d1 ((QAGauge.rateLedger T A u ε φ).z j) E) :
    QAGauge.Triangle.birthDelta T j (((T).bs j).get τ.1) ≤
      QAGauge.Triangle.flat (A (j+1)) ε (u (j+1)) S φ d1 (QPConstEx.aT (j+1)) (PX.RS.clip ρ.L (I1VCompose.tS τ)) := by
  have hn := τ.2.mono (PX.RS.clip_mono ((h.rx.hck j hj).BS _ (List.get_mem _ τ.1)))
  have hw := (QULk.card_clip_le (L := ρ.L) (I1VCompose.tS τ)).trans
    (h.bound j hj _ (List.get_mem _ τ.1))
  have hs := h.guard_stock he hle hsm hj hc hn hw hA ha hu hu' φ
  have ht := (h.asg j hj).asg _ (List.get_mem _ τ.1) τ.2 hc
  refine (QAProtected.Local.posted (A := A) (r := u) hm (ok h.rx h.ry) hj
    (finiteA (y := y) h.rx j)
    (QFEgEnd.asgSep_of_birthSep (QRRA.own_sep_loc_gen ρ x h.lx hj)) τ ht
    (hc.trans (QAGauge.after_post e j))).trans ?_
  exact (hs.entry (dv := d1) (S := S) (m := j) (Nat.lt_succ_self j) (fun _ => abs_nonneg _) τ
    (h.table hj τ).subset).2

theorem Setup.turn (h : Setup ρ e P ε x y) (hj : j < ρ.clock)
    (τ : I1OpStep.TIx ρ.L ((T).bs j)) (ht : ρ.tst (j,((T).bs j).get τ.1)) :
    let b := ((T).bs j).get τ.1
    ‖((T).tB j τ.1).val - ((T).tA j τ.1).val‖ ≤
      4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside (PX.RS.clip ρ.L (I1OpStep.tB τ)))) *
        QAGauge.Triangle.birthDelta T j b / QPFRowGen.gLG ρ x (j,b) := by
  intro b
  have hD : QPGauge.Canon (ρ.F.D ρ.L) := by rw [h.diag]; exact QPDFull.Dfull_canon _
  have hr : (T).tB j τ.1 = QUO2b.rotAc (PX.RS.clip ρ.L b.2.1) (QPFRowGen.refG ρ x (j,b)) (QPFRowGen.KgTG ρ x y (j,b)) :=
    QPFRowGen.piR_routeARTG ρ x y (b := (j,b)) ht
  rw [hr]
  exact QPFRowGen.endpoint_testedG ρ two_pos hD (h.gap (j,b) ht)
    (h.ctx (j,b) (QRM12Z.mem_ixG_of ρ hj τ ht)) (QPS3.herm_start ρ x) _
    (QPFRowGen.kgTG_herm ρ x (QPS3.herm_start ρ y) (j,b))

end QAAligned
