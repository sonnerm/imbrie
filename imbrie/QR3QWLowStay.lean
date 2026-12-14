import imbrie.QCIso
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncFRun
import imbrie.QPRaise

/-! A low, nonzero pending record which stays at this pass misses the new
birth cells of that pass. This does not locate opaque descendant footprints. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPBXEncF
open QPBXEncFChk QPRaise
namespace QR3P.LowStay

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder} {L : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

omit [QRPC.Adm Crec] in
theorem base_disjoint_newCells (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hω : AJGood.UnitBox ω) (s : ℕ)
    (a : (passZ (QXFinal3.F3g Crec P q) γ ω L s).st.pend.idx)
    (ha : QCInv.LowStay ((F).Pr γ ω) (passZ F γ ω L s) (births ((F).logAt γ ω L (s + 1))) a)
    (hne : ((passZ F γ ω L s).st.pend.entry a).op ≠ 0) :
    Disjoint ((passZ F γ ω L s).st.part.phys ((passZ F γ ω L s).st.pend.entry a).base)
      (newCells F γ ω L s) := by
  let Y := ((F).runAt γ ω L s).1
  let R := ((F).runAt γ ω L s).2
  let Pr := (F).Pr γ ω
  let gate := (F).gate γ ω L
  have h := QXFinal.legal_X P.densityBound hγ
  have hS : Sched Pr (F).par := PX.SJ.withRq_sched (F).bp ((F).P γ) ω 0 h.sched
  have hI : InterWF Pr ω 0 (gpassZ Pr Y).inter := QPCI.passZ_interWF h hω L s
  have hp : PendInter Pr (gpassZ Pr Y) := QPCI.passZ_pendInter h hω L s
  have hR : RInv (F).par Y R := (QPFacts.run_inv h hω L s).2.1
  have hiso := QCIso.isoAt_FX P.densityBound hγ hω L s
  have hoff := QCIso.off_of_iso hiso a ha hne
  rw [Finset.disjoint_left]
  intro x hx hnew
  simp only [newCells, Finset.mem_biUnion, Finset.mem_univ, true_and] at hnew
  obtain ⟨τ, hτ⟩ := hnew
  have hcell : (partG Pr (F).par gate (gpassZ Pr) Y R).cell
      (tCellG Pr (F).par gate (gpassZ Pr) Y R τ) =
        clip L (((bsG Pr (F).par gate (gpassZ Pr) Y R).get τ.1).2.2) :=
    RS.tCell_cell (rpstGate Pr gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR τ
  rw [hcell] at hτ
  exact Finset.disjoint_left.mp (hoff τ) hτ hx

omit [QRPC.Adm Crec] in
theorem runsMeet_eq_empty (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hω : AJGood.UnitBox ω) (s : ℕ)
    (a : (passZ (QXFinal3.F3g Crec P q) γ ω L s).st.pend.idx)
    (ha : QCInv.LowStay ((F).Pr γ ω) (passZ F γ ω L s) (births ((F).logAt γ ω L (s + 1))) a)
    (hne : ((passZ F γ ω L s).st.pend.entry a).op ≠ 0)
    (B : Finset (Fin L))
    (hB : B ⊆ (passZ F γ ω L s).st.part.phys ((passZ F γ ω L s).st.pend.entry a).base) :
    runsMeet (newCells F γ ω L s) B = ∅ := by
  have hd := base_disjoint_newCells hγ hω s a ha hne
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, y, hy, _⟩ := Finset.mem_filter.mp hx
  have hby := (Finset.mem_inter.mp hy).1
  have hny := (Finset.mem_inter.mp hy).2
  exact Finset.disjoint_left.mp hd (hB hby) hny

end QR3P.LowStay
