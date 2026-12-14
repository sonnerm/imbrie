import imbrie.QPGhEEv
import imbrie.QPT2CatDef
import imbrie.QUDelRun

/-! # The gap domain restricted to the full sample box

At a clipped key the sample can include the exterior bond at −1.
Every actual capped shell is in the full unit box, so this restriction
retains the cover and bounds the norm of this extra bare term. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat QPGhE

namespace QAGauge.Box

def dom (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    Set (crd (QuC e) → ℝ) :=
  QPGateL.domRGap T F γ L e c ∩ {x | AJGood.UnitBox (ofSample (QuC e) x)}

def sem (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) : ClsSem :=
  { semG T F γ with dom := dom T F γ }

variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

theorem cover {X : QPT2Code.ActualBX F γ} (h : CoverOblS (semG T F γ) X) :
    CoverOblS (sem T F γ) X := by
  intro L ω j i t hf p hp
  obtain ⟨hd, hr⟩ := h L ω j i t hf p hp
  exact ⟨⟨hd,QUDelRun.unitBox_ext _ hf.1⟩,hr⟩

theorem meas (h : QPGateL.MeasGap T F γ L e c) : MeasurableSet (dom T F γ L e c) := by
  refine MeasurableSet.inter h ?_
  have hm : {x : crd (QuC e) → ℝ | AJGood.UnitBox (ofSample (QuC e) x)} =
      ⋂ z ∈ QuC e, ({x | |(ofSample (QuC e) x).1 z| ≤ 1} ∩ {x | |(ofSample (QuC e) x).2.1 z| ≤ 1} ∩
          {x | |(ofSample (QuC e) x).2.2 z| ≤ 1}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, and_assoc]
    exact ⟨fun hx z _ => QPCyl.unitBox_blockUnit hx z,QUDelRun.unitBox_ofSample _ x⟩
  rw [hm]
  exact MeasurableSet.biInter (Set.to_countable _) fun z _ =>
    ((measurableSet_le (QPMR2.measurable_ofSample_1 _ z).abs measurable_const).inter
      (measurableSet_le (QPMR2.measurable_ofSample_2 _ z).abs measurable_const)).inter
      (measurableSet_le (QPMR2.measurable_ofSample_3 _ z).abs measurable_const)

end QAGauge.Box
