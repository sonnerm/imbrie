import imbrie.QAEncoderDirectStep
import imbrie.QAEncoderProtectedCommit
import imbrie.QAGaugePinchRun

/-! # The contact cost under independent rotations -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix PX.RS
namespace QAAligned

variable {L : ℕ} {κ : Type}


structure Controls (T : QUNv.TwoRun L) (N : ℕ) (B : QAGauge.Track.Chosen T) (a : QAGauge.Track (T.rA 0).Y) : Prop where
  initial : ∀ i, (T.Y0.st.atom i).IsPos →
    T.Y0.st.part.phys (T.Y0.st.atom i).book ⊆ I1RLDefs.kindSupp (T.Y0.st.atom i).kind
  picked : a.NonPos
  threshold : ∀ j < N, 0 < T.W.P.a (T.rA j).Y.st.k
  floor : ∀ j < N, QUGCeJ4.PosLt (T.rA j).Y (T.W.P.a (T.rA j).Y.st.k)
  fits : ∀ j < N, QAGauge.Track.Fits (QAGauge.Track.mid T B a j) (QAGauge.Track.stepA T j) (B j)

structure Sectors (T : QUNv.TwoRun L) (N : ℕ) (B : QAGauge.Track.Chosen T)
    (G : Finset (Fin L)) (V : ℕ → Finset (Fin L)) : Prop where
  left : ∀ j < N, QAGauge.Track.Narrow T.W.P (T.zA j) (T.bs j) (V j)
  right : ∀ j < N, QAGauge.Track.Narrow T.W'.P (T.zB j) (T.bs j) (V j)
  chosen : ∀ j < N, ∀ τ, B j τ → clip L (I1OpStep.tB τ) ⊆ G ∧ clip L (I1VCompose.tS τ) ⊆ V j


def Steps (T : QUNv.TwoRun L) (N : ℕ) (K U : ℕ → Finset (Fin L)) : Prop :=
  ∀ j < N, QUP3.regAt T.W' (T.bs j) (T.rB j) = T.reg j → QAProtected.Prices.StrongInputs T j (K (j+1)) (U j)

section Run
variable {T : QUNv.TwoRun L} {N : ℕ} {B : QAGauge.Track.Chosen T} {a : QAGauge.Track (T.rA 0).Y}
  {W ε us : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {Λ : QFEcFrz.TLedg T κ}

variable {G : Finset (Fin L)} {V : ℕ → Finset (Fin L)}


variable {K U : ℕ → Finset (Fin L)}

theorem waiting_shift {j : ℕ} (ok : T.OK N) (hc : QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) (hx : Sectors T N B G V)
    (hu : ∀ j, V j ⊆ U j)
    (h : QAGauge.WindowOutput T N K U W ε us S φ dv Λ) (hj : j < N) (τ : I1OpStep.TIx L (T.bs j))
    (hb : B j τ) :
    ‖QUP4Step.pendSum (QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tB j)) τ -
      QUP4Step.pendSum (QAGauge.Track.stepA T j) τ‖ ≤
      ∑ q ∈ QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) τ, QAGauge.Track.waiting (T.zA j) W ε us S φ dv q := by
  obtain ⟨E,he⟩ := h.post j hj
  refine (QUNear.pendSum_sub_le T.hm E (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j)
    (T.tA j) (T.tB j) τ _ (QFEcFrz.cover_stockC _ _ _ _ _ hc τ)).trans ?_
  refine Finset.sum_le_sum fun q hq => ?_
  have hq' : (QAGauge.Track.stepA T j).asgQ q = some τ := by
    unfold QFEcFrz.stockC at hq
    split at hq
    next h' => exact (Set.Finite.mem_toFinset h').1 hq
    next => exact False.elim (Finset.notMem_empty _ hq)
  have hs := (hx.chosen j hj τ hb).2
  have ha := (hx.left j hj).asg.asg _ (List.get_mem _ _) τ.2 hs
  exact he.pend ⟨q,Finset.subset_univ _,ok.nePA j hj q⟩
    ((ha.pend q (QAGauge.assigned_Q hq')).1.trans (hs.trans (hu j)))

theorem contact_on (ok : T.OK N) (hc : Controls T N B a) (hp : Steps T N K U)
    (hx : Sectors T N B G V)
    (hu : ∀ j, V j ⊆ U j) (hku : ∀ j, U j ⊆ K j) (hn : ∀ j, K (j+1) ⊆ U j)
    (h : QAGauge.WindowOutput T N K U W ε us S φ dv Λ) {A : ℝ}
    (hA : ∀ E : I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y, a.total E ≤ A) :
    ∃ e : I1RLDefs.LocIso (QUNear.UL L) (T.rA N).Y (T.rB N).Y,
      QAGauge.MotionOn (K N) W ε us S φ dv e ∧
      QAGauge.Track.PartialCost G (QAGauge.Track.pre T B a N) e (A + ∑ j ∈ Finset.range N, QAGauge.Track.contactCost T B G W ε us S φ dv j) := by
  have hrun : ∀ j ≤ N, ∃ e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y,
      QAGauge.MotionOn (K j) W ε us S φ dv e ∧ (T.rB j).F = (T.rA j).F ∧
      QAGauge.Track.PartialCost G (QAGauge.Track.pre T B a j) e (A + ∑ m ∈ Finset.range j, QAGauge.Track.contactCost T B G W ε us S φ dv m) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨e,he⟩ := h.start
      rw [Finset.range_zero,Finset.sum_empty,add_zero]
      exact ⟨e,fun i hi => he.motion hi (hc.initial i hi),rfl,QAGauge.Track.PartialCost.initial (hA e)⟩
    | succ j ih =>
      intro hjN
      have hj : j < N := Nat.lt_of_succ_le hjN
      obtain ⟨e,he,hF,hs⟩ := ih hj.le
      have hk : (T.rB j).Y.st.k = (T.rA j).Y.st.k := e.k_eq
      have hR : I1OpStep.cc (I1OpStep.commitBs (cfg T.W'.par (T.rB j).Y.st.k) (T.rB j).F (T.bs j)) = T.reg j := by
        rw [T.hpar,hk,hF]
      have sg := hp j hj hR
      obtain ⟨E,hE⟩ := h.post j hj
      let C := QUNv.TwoRun.ctx ok j hj e
      let z := QAGauge.stitch (T.W.P.a (T.rA j).Y.st.k) (QUNv.passIsoN C (T.πA j) (T.πB j)) E
      have hpass : QAGauge.MotionOn (U j) W ε us S φ dv z :=
        QAGauge.MotionOn.pass C (T.πA j) (T.πB j) (hc.floor j hj) he hE (hku j)
      have hz : QAGauge.Track.PartialCost G (QAGauge.Track.mid T B a j) z
          (A + ∑ m ∈ Finset.range j, QAGauge.Track.contactCost T B G W ε us S φ dv m) :=
        QAGauge.Track.PartialCost.pass C (T.πA j) (T.πB j) E (QAGauge.Track.pre_nonPos hc.picked B j) (hc.threshold j hj) hs
      have hm : (QAGauge.Track.mid T B a j).NonPos :=
        QAGauge.Track.pass_nonPos _ (QAGauge.Track.pre_nonPos hc.picked B j) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
      rw [Finset.sum_range_succ,← add_assoc]
      have key : ∀ (RB : PP.Reg) (t : Fin (T.bs j).length → unitaryGroup (Config L) ℂ),
          RB = T.reg j → t = T.tB j →
          ∃ e' : I1RLDefs.LocIso (QUNear.UL L) (T.rA (j+1)).Y
            (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) RB (T.bs j) t) (T.cnj j)),
            QAGauge.MotionOn (K (j+1)) W ε us S φ dv e' ∧
            (QAGauge.Track.PartialCost G (QAGauge.Track.pre T B a (j+1)) e'
              (A + (∑ m ∈ Finset.range j, QAGauge.Track.contactCost T B G W ε us S φ dv m) + QAGauge.Track.contactCost T B G W ε us S φ dv j)) := by
        rintro _ _ rfl rfl
        refine ⟨_,QAGauge.MotionOn.step T.hm z (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j)
          (T.tB j) (T.cnj j) hpass (hn j),?_⟩
        let η := fun i => if I1RLDefs.aSupp (T.zA j) i ⊆ U j then QAGauge.Track.incoming (T.zA j) W ε us S φ dv i
          else ‖((T.zB j).st.atom (QUNear.eaU z i)).op - ((T.zA j).st.atom i).op‖
        have hη : ∀ i, ((T.zA j).st.atom i).IsPos →
            ‖((T.zB j).st.atom (QUNear.eaU z i)).op - ((T.zA j).st.atom i).op‖ ≤ η i := by
          intro i hi
          unfold η
          split
          next hs => exact hpass i hi hs
          next => exact le_rfl
        refine (partial_step z (T.reg j) (T.bs j) (T.tA j) (T.tB j) T.hm (ok.nePA j hj) (ok.nePB j hj)
          (T.cnj j) (QAGauge.Track.mid T B a j) (B j) (hx.left j hj) (hx.right j hj) sg.zeroMode sg.ca sg.cb
          (hx.chosen j hj) hm (hc.fits j hj) η hη hz).mono ?_
        refine add_le_add le_rfl (Finset.sum_le_sum fun τ _ => ?_)
        by_cases hb : B j τ
        · rw [ite_eq_left hb,ite_eq_left hb]
          refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (waiting_shift ok sg.finite hx hu h hj τ hb)
          have hs := (hx.chosen j hj τ hb).2
          have ha := (hx.left j hj).asg.asg _ (List.get_mem _ _) τ.2 hs
          have hi' := (QAGauge.assignedTo_iff _ _ _).1 hi
          have hiu := (ha.atom i (QAGauge.assigned_A hi')).trans (hs.trans (hu j))
          simp only [QAGauge.Track.contact,η,ite_eq_left hiu]
          exact le_rfl
        · rw [ite_eq_right hb,ite_eq_right hb]
      obtain ⟨e',he',hs'⟩ := key _ _ hR rfl
      exact ⟨e',he',hR,hs'⟩
  obtain ⟨e,he,_,hs⟩ := hrun N le_rfl
  exact ⟨e,he,hs⟩

end Run
end QAAligned
