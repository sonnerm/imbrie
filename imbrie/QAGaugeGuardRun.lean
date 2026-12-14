import imbrie.QAGaugeGuardFits
import imbrie.QAGaugeCover
import imbrie.QAGaugeTrackRun

/-! # Transport of the marked shifts on a class pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {F R : PP.Reg} {G V : Finset (Fin L)} {o : QPBXTCCertP.OwnW} {j : ℕ}
  {P : Params} {bs : List QUO2aRun.Trip} {a : Track Z} {H : FH.Hist} {n : ℕ}
  {t : Fin bs.length → unitaryGroup (Config L) ℂ}

def Scope (H : FH.Hist) (n : ℕ) : QPBXTCCertP.OwnW → Prop
  | .core b => b ∈ H ∧ b.k < n
  | .free s => ∀ b ∈ H, b.k < n → ¬ QPBXTCCert.InQ b s

theorem Scope.after (h : Scope H n o) : ¬ Before o n := by
  rintro ⟨b,rfl,hb⟩
  exact h.2.not_ge hb

theorem Scope.crossing (h : Scope H n o) (j L : ℕ) : Crossing L o j (I1OpRun.birthsAt H j) := by
  rintro ⟨b,rfl,hb⟩ hj hn
  have he : j = b.k := by
    have hm : ¬ j+1 ≤ b.k := fun h => hj ⟨b,rfl,h⟩
    omega
  subst j
  obtain ⟨i,hi⟩ := List.mem_iff_get.1 (QRLE.mem_birthsAt_self (b := b) (H := H) h.1)
  refine ⟨⟨i,by rw [hi]; exact hn⟩,?_⟩
  change clip L (I1OpRun.birthsAt H b.k |>.get i).2.1 = _
  rw [hi]
  rfl

theorem Scope.clear (h : Scope H n o) (hj : j < n) (L : ℕ) : FreeClear L o (I1OpRun.birthsAt H j) := by
  rintro τ s hs rfl
  obtain ⟨b,hb,he⟩ := List.mem_map.1 (List.get_mem (I1OpRun.birthsAt H j) τ.1)
  obtain ⟨hm,hk⟩ := List.mem_filter.1 hb
  have hk' : b.k = j := of_decide_eq_true hk
  have hq : I1OpStep.tB τ = b.B := congrArg (fun q : QUO2aRun.Trip => q.2.1) he.symm
  rw [hq] at hs
  exact h b hm (hk'.symm ▸ hj) (mem_clip.1 hs)

def Covers (G : Finset (Fin L)) (bs : List QUO2aRun.Trip) :=
  ∀ τ : I1OpStep.TIx L bs, ¬ Disjoint (clip L (I1VCompose.tS τ)) G → clip L (I1OpStep.tB τ) ⊆ G

theorem covers_S0 {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} (hj : j < h.t) :
    Covers (insideS0 L c h) (I1OpRun.birthsAt c.hist j) := by
  intro τ
  obtain ⟨b,hb,he⟩ := List.mem_map.1 (List.get_mem (I1OpRun.birthsAt c.hist j) τ.1)
  obtain ⟨hm,hk⟩ := List.mem_filter.1 hb
  have hk' : b.k = j := of_decide_eq_true hk
  have hq : I1OpStep.tB τ = b.B := congrArg (fun q : QUO2aRun.Trip => q.2.1) he.symm
  have hg : I1VCompose.tS τ = b.S := congrArg (fun q : QUO2aRun.Trip => q.2.2) he.symm
  rw [hq,hg]
  exact core_insideS0 hm (hk'.symm ▸ hj)

theorem PlanInv.visible (h : PlanInv G V o j a F) (ha : QULh.AsgMR P Z bs V) (hc : Covers G bs)
    {u v : Config L} (hu : ∀ i, u i ≠ v i → i ∈ G ∧ i ∈ QUSv.zoneStep V bs) {τ : I1OpStep.TIx L bs}
    (hn : ¬ chooseAt G V o j τ) {i : Z.st.aIdx} (hi : i ∈ assignedTo (QUO2aRun.stepDataT P Z R bs t) τ) :
    a.piece i u = a.piece i v := by
  cases o with
  | core b =>
    apply (h.reads i).2
    intro s hs
    rcases Finset.mem_union.1 hs with hs|hs
    · exact Classical.byContradiction (fun hh => Finset.mem_compl.1 hs (hu s hh).1)
    · cases (Finset.mem_filter.1 hs).2
  | free s =>
    apply (h.reads i).1
    intro z hz
    by_contra he
    obtain ⟨hg,hstep⟩ := hu z he
    have hmem := (ha.out _ (List.get_mem _ _) τ.2).atom i (assigned_A ((assignedTo_iff _ _ _).1 hi))
      (Finset.mem_union_left _ hz)
    have hs : z ∈ clip L (I1VCompose.tS τ) := (Finset.mem_union.1 hmem).resolve_right
      (fun h => Finset.mem_compl.1 h (QUSv.mem_zoneStep.1 hstep).1)
    refine hn ⟨(QUSv.mem_zoneStep.1 hstep).2 τ hs,
      hc τ (Finset.not_disjoint_iff.2 ⟨z,hs,hg⟩),disjoint_bot_right,fun _ => disjoint_bot_right⟩

abbrev roster (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) (V : ℕ → Finset (Fin ρ.L))
    (G : Finset (Fin ρ.L)) (o : QPBXTCCertP.OwnW) : Chosen (pair ρ x y) := fun j => chooseAt G (V j) o j

end QAGauge.Track
