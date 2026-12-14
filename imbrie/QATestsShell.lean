import imbrie.QRCLSPersist

/-! # Connector membership and witness shell acceptance

Basic connector membership from a shared physical site and the length-screen
acceptance witness for admissible shells of selected principals.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX
variable {L : ℕ}

/-- A positive atom meeting a physical site of the principal is a connector. -/
theorem conn_of_meet {X : State L} {i : X.ord.idx} {a : X.aIdx} {c : Fin L}
    (hc : c ∈ X.part.phys (X.ord.entry i).book) (hpos : (X.atom a).IsPos)
    (hca : c ∈ X.part.phys (X.atom a).book) : a ∈ Weak.conn X i := by
  have hm := X.part.mem_phys.mp hc
  have hn : (X.ord.entry i).book.Nonempty := ⟨_, hm⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, _, X.part.mem_phys.mp hca, ?_⟩
  rw [PV.Frame.mem_P]
  change PX.lo (X.ord.entry i).book ≤ _ ∧ _ ≤ PX.hi (X.ord.entry i).book
  rw [PX.lo, PX.hi, dite_eq_left hn, dite_eq_left hn]
  exact ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩

variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- In a row witness every admissible shell of a selected principal
passes the length screen, independently of whether the row is canonical. -/
theorem acc_witness (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    {i : (QPT1Def.runT F par' γ L ω μ H t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ ω) (QPT1Def.runT F par' γ L ω μ H t).Y.st)
    {u : ShellIx (QPT1Def.runT F par' γ L ω μ H t).Y.st.aIdx}
    (hu : u ∈ Weak.shells (QPT1Def.runT F par' γ L ω μ H t).Y.st i) :
    u ∈ Weak.acc (F.Pr γ ω) (QPT1Def.runT F par' γ L ω μ H t).Y.st i := by
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) ω 0 hL.valid
  have hH := (GF.adm_of_admC hw.2.1).1
  have hM := GF.runM_wRunC (par := par') (W := QPT1Def.WT F par' γ ω) (D := F.D L) (ω := ω) (o := 0)
    hP hH (QUSur.startM_free hL ω μ ω 0 (F.plus L)) t
  have hWF : PP.WFReg F.par t (QPT1Def.runT F par' γ L ω μ H t).F := by
    rw [(QRCLS.runT_kF hw _).2]
    exact I1Geom.wfReg hH _
  obtain ⟨hb, hc⟩ := QUSw.tbook_R hM.roster.st hu
  refine Finset.mem_filter.mpr ⟨hu, ?_⟩
  let X := (QPT1Def.runT F par' γ L ω μ H t).Y.st
  let P := F.Pr γ ω
  have hs : P.s = PP.sCells := hL.sched.s
  have hβ : β' * F.par.a (t + 1) ≤ (P.ashell X.k : ℝ) := by
    have hk : X.k = t + 1 := (QRCLS.runT_kF hw t).1
    rw [hk]
    exact hL.beta t
  refine RP.booking_length_beta hWF hM.pcoh β' P.Cph hL.β'_pos hL.β'_le hL.cph _ hb
    (Weak.tGrade P X i u) ?_ (by rw [← hs]; exact hc)
  refine hβ.trans ?_
  exact_mod_cast (Weak.ashell_le_reset' P X hP (QUSw.grade_of_sel hi)).trans (Weak.reset_le_tGrade P X i u)

end QATests
