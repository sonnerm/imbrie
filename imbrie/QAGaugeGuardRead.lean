import imbrie.QAGaugeGuardPlan
import imbrie.QAGaugeZoneTab
import imbrie.QAGaugeCover
import imbrie.QAGaugeTrackRead

/-! # The residual identity for all unchosen nonpositive atoms

At the terminal clock only the distinguished core can contribute
outside the selected set. This is proved for any final correspondence.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS
namespace QAGauge.Track

variable {L : ℕ} {F : PP.Reg} {G V : Finset (Fin L)} {o : QPBXTCCertP.OwnW} {j : ℕ}
  {ρ : QPFRow.FormalRow} {w w' : I1WRun.WSt ρ.L}

def ClosedReg (G : Finset (Fin L)) (F : PP.Reg) : Prop :=
  ∀ p ∈ F.cores, ¬ Disjoint (clip L p.guard) G → clip L p.iv ⊆ G

theorem closedReg_S0 {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} {p : PP.RegParams}
    (hF : F = I1Geom.fReg p c.hist h.t) : ClosedReg (insideS0 L c h) F := by
  intro P hP
  rw [hF] at hP
  obtain ⟨b,hb,hk,rfl⟩ := I1Geom.mem_fReg_cores hP
  exact core_insideS0 hb hk

theorem table_apart {X : State L} {i j : X.aIdx} {K K' : Finset (Fin L)} {r r' : ℝ}
    (hT : I1TCover.TabCoh X F) (hd : I1TCover.RegDisj F)
    (hi : (X.atom i).kind = .table K r) (hj : (X.atom j).kind = .table K' r') (hne : i ≠ j) :
    Disjoint K K' := by
  obtain ⟨_,p,hp,h1⟩ := hT.reg _ _ _ hi
  obtain ⟨_,q,hq,h2⟩ := hT.reg _ _ _ hj
  have hpq : p ≠ q := by
    intro he
    subst q
    have hK := h1.symm.trans h2
    rw [← hK] at hj
    exact hne (hT.uniq i j K ⟨_,hi⟩ ⟨_,hj⟩)
  rw [← h1,← h2]
  by_contra h
  exact I1HistLoc.pairwise_two (R := fun p q : PP.Core => ¬ p.iv.Meets q.iv)
    (fun h h' => h (PP.A2.meets_symm h')) hd hp hq hpq (I1UBirth.meets_of_clip h)

section Read
variable {G V : Finset (Fin ρ.L)} {a : Track w.Y}

theorem PlanInv.rest_zero (h : PlanInv G V o j a F) (hj : ¬ Before o j)
    (hx : TabZone V w.Y.st F) (hy : TabZone V w'.Y.st F) (hc : ClosedReg G F)
    (hu : ∀ i, ρ.u w.Y.st.plus i ≠ ρ.u' w.Y.st.plus i → i ∈ G ∧ i ∈ V)
    (E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y) {i : w.Y.st.aIdx} (hi : i ∈ a.rest)
    (hd : ∀ K r, (w.Y.st.atom i).kind = .table K r → Disjoint K (ownCore ρ.L o)) :
    QFEgNeed.dRow (ρ := ρ) w w' E i = 0 := by
  obtain ⟨_,hn,hp⟩ := Finset.mem_filter.1 hi
  have hb : ¬ (w.Y.st.atom i).IsBare := by
    rintro ⟨src,hk⟩
    exact hn ((h.bare i src hk).2.2 hj)
  have ht : (w.Y.st.atom i).IsTable :=
    Classical.byContradiction fun hnt => hp (QFEgLd.isPos_of_not hb hnt)
  obtain ⟨K,r,hk⟩ := ht
  obtain ⟨_,_,Pc,hPc,he,hpick⟩ := h.table i K r hk
  obtain ⟨r',hk'⟩ := QFEgLd.kind_eaU_table E hk
  have ha : ∀ z ∈ clip ρ.L Pc.guard ∪ Vᶜ, ρ.u w.Y.st.plus z = ρ.u' w.Y.st.plus z := by
    intro z hz
    by_contra hne
    obtain ⟨hG,hV⟩ := hu z hne
    have hs := (Finset.mem_union.1 hz).resolve_right (fun h => Finset.mem_compl.1 h hV)
    refine hn (hpick ⟨Finset.not_disjoint_iff.2 ⟨z,hs,hV⟩,?_,hd K r hk,fun h => (hj h).elim⟩)
    rw [← he]
    exact hc Pc hPc (Finset.not_disjoint_iff.2 ⟨z,hs,hG⟩)
  have h1 := CrowdedRun.diagonal_reads (hx.guard i K r hk Pc hPc he).1 _ _ ha
  have h2 := CrowdedRun.diagonal_reads (hy.guard _ K r' hk' Pc hPc he).1 _ _ ha
  exact sub_eq_zero.2 ((sub_eq_zero.2 (congrArg Complex.re h2)).trans
    (sub_eq_zero.2 (congrArg Complex.re h1)).symm)

theorem PlanInv.rest_free {s : ℤ} (h : PlanInv G V (.free s) j a F)
    (hx : TabZone V w.Y.st F) (hy : TabZone V w'.Y.st F) (hc : ClosedReg G F)
    (hu : ∀ i, ρ.u w.Y.st.plus i ≠ ρ.u' w.Y.st.plus i → i ∈ G ∧ i ∈ V)
    (E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y) :
    ∑ i ∈ a.rest, QFEgNeed.dRow (ρ := ρ) w w' E i = 0 := by
  have hn : ¬ Before (.free s) j := by rintro ⟨_,h,_⟩; cases h
  exact Finset.sum_eq_zero fun _ hi => h.rest_zero hn hx hy hc hu E hi (fun _ _ _ => disjoint_bot_right)

theorem PlanInv.rest_core {b : FH.BirthRec} (h : PlanInv G V (.core b) j a F) (hj : ¬ Before (.core b) j)
    (hx : TabZone V w.Y.st F) (hy : TabZone V w'.Y.st F) (hc : ClosedReg G F)
    (hu : ∀ i, ρ.u w.Y.st.plus i ≠ ρ.u' w.Y.st.plus i → i ∈ G ∧ i ∈ V)
    (hT : I1TCover.TabCoh w.Y.st F) (hd : I1TCover.RegDisj F)
    {i : w.Y.st.aIdx} {r : ℝ} (hi : (w.Y.st.atom i).kind = .table (clip ρ.L b.B) r)
    (E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y) :
    ∑ z ∈ a.rest, QFEgNeed.dRow (ρ := ρ) w w' E z =
      ∑ z ∈ ({i} : Finset w.Y.st.aIdx), QFEgNeed.dRow (ρ := ρ) w w' E z := by
  symm
  apply Finset.sum_subset
  · refine Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,?_,
      QFEgLd.not_isPos_of_table ⟨_,_,hi⟩⟩)
    intro hp
    obtain ⟨hne,hdis,_⟩ := h.table _ _ _ hi
    obtain ⟨z,hz⟩ := hne
    exact Finset.disjoint_left.1 (hdis hp) hz hz
  · intro z hz hn
    exact h.rest_zero hj hx hy hc hu E hz fun _ _ hk =>
      table_apart hT hd hk hi (fun he => hn (Finset.mem_singleton.2 he))

end Read
end QAGauge.Track
