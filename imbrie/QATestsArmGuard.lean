import imbrie.QATestsCellMargin
import imbrie.QATestsArmAdvance

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}


theorem guard_cell_closed (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (u : QPT1Price.coords e → ℝ) (ht : t ≤ j)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t)) :
    let X := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    let S := clip L (I1VCompose.tS τ)
    X.phys (X.meeting S) ⊆ S := by
  intro X S x hx
  obtain ⟨-,y,hy⟩ := Finset.mem_filter.mp (X.mem_phys.mp hx)
  obtain ⟨hxy,hys⟩ := Finset.mem_inter.mp hy
  have hA := QUGSep.admG_wit hw
  obtain ⟨β,hβ,hk,he⟩ := GF.rec_of_tix (H := QPRLT1.decH r.1) τ
  have hS : I1VCompose.tS τ = β.S := by unfold I1VCompose.tS; rw [he]
  have hβH : β ∈ H := ((QUGSep.mem_loc hw).1 hβ).1
  have hR := hA.2.2 β hβH
  unfold S at hys ⊢
  rw [hS] at hys ⊢
  have hpc := QUGCdReg2.pcoh_runLD hw D u t (by omega)
  have hxx : x ∈ X.cell (X.cellOf x) := X.mem_cellOf x
  cases hb : (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.isPart (X.cellOf x) with
  | false =>
    obtain ⟨z,hz,-⟩ := hpc.free _ hb
    have he : X.cell (X.cellOf x) = {z} := hz
    rw [he,Finset.mem_singleton] at hxx hxy
    exact (hxy.trans hxx.symm) ▸ hys
  | true =>
    obtain ⟨d,hd,hc⟩ := hpc.stored _ hb
    have he : X.cell (X.cellOf x) = clip L d := hc
    rw [he] at hxx hxy
    have hF : (QUGCbStmt.runLD F par' γ L e r D u t).F = I1Geom.fReg F.par (QPRLT1.decH r.1) t :=
      QUGCdPair.runLD_F D u t
    rw [hF, QUGCdReg.fReg_decH hw (by omega), (I1HistLoc.fReg_restrict hA (QPT1Price.Qiv e) t).2] at hd
    have hdH := (List.mem_filter.mp hd).1
    have hm : d.Meets β.S := I1UBirth.meets_of_clip (Finset.not_disjoint_iff.mpr ⟨y,hxy,hys⟩)
    rw [← hk] at hdH
    exact clip_mono (hR.guard d hdH hm) hxx

theorem guard_marks (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (u : QPT1Price.coords e → ℝ) (ht : t ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω))
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t)) {I : Finset (Fin L)}
    (hi : I.Nonempty) (hic : I ⊆ clip L (I1OpStep.tC τ)) :
    let X := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    MarginsValid (X.meeting I) (X.meeting (clip L (I1OpStep.tB τ))) (X.meeting (clip L (I1VCompose.tS τ)))
      ((F.P γ).a (t+1)) ((F.P γ).a (t+2)) := by
  intro X
  have hm := guard_cell_margin hL hw D u hpar ht τ hic
  have hbs : clip L (I1OpStep.tB τ) ⊆ clip L (I1VCompose.tS τ) :=
    (QRCSD.clip_sub_wSites _ _ _).trans (QRCLS.wSites_sub_tS hw τ)
  have hh (J : PP.Iv) : PKOutputs.IsInterval (clip L J) := by
    intro x y z hx hy hxz hzy
    rw [mem_clip] at hx hy ⊢
    omega
  obtain ⟨x,hx⟩ := hi
  have h1 : (F.P γ).a = QPConstEx.aT := hA.2.2.1
  have h40 := QPConstEx.aT_ge t
  rw [h1]
  refine ⟨⟨X.cellOf x,X.mem_phys.mp (X.subset_phys_meeting _ hx)⟩,?_,
    (X.meeting_isBooking τ.2 (hh _)).2,?_,
    (X.meeting_isBooking (τ.2.mono hbs) (hh _)).2,hm,by omega,?_,?_
    ⟩
  · intro c hc
    by_contra hn
    rcases hm c hn with h | h <;> have := h c hc <;> omega
  · intro c hc
    obtain ⟨-,y,hy⟩ := Finset.mem_filter.mp hc
    obtain ⟨hyc,hyb⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,Finset.mem_inter.mpr ⟨hyc,hbs hyb⟩⟩
  · rw [QPConstEx.aT_succ_succ]; omega
  exact QPConstEx.aT_strictMono.monotone (Nat.le_succ _)

end QATests
