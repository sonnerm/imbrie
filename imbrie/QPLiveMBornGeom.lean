import imbrie.QPCIScene
import imbrie.I1MRule
import imbrie.I1ActNorm
import imbrie.QXFinal3
import imbrie.QPConstExGeom
import imbrie.QPRun
import imbrie.QPBXEncFRun

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Finset MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXEncF

namespace QPLiveMBornGeom

variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- The newborn sites are exactly the union of the clipped guards in this family. -/
theorem birth_family_exact (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (hω : AJGood.UnitBox ω) (L s : ℕ) :
    ∃ S : Finset PP.Core,
      newCells F γ ω L s = S.biUnion (fun p => clip L p.guard) ∧
      (∀ p ∈ S, p.tag = F.par.a (s+1) ∧ p.iv.Sub p.guard ∧
        (p.guard.len : ℝ) ≤ F.par.G * F.par.a (s+1)) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        F.par.A * ((F.par.a (s+1) : ℕ) : ℝ) ^ F.par.p < (p.iv.gap q.iv : ℝ)) := by
  let Y := (F.runAt γ ω L s).1
  let R := (F.runAt γ ω L s).2
  let gate := F.gate γ ω L
  let Pr := F.Pr γ ω
  let o := oracleG Pr gate (gpassZ Pr) Y R
  let R' := (PP.strongRegLog (cfg F.par Y.st.k) o R).1
  have hk : Y.st.k = s + 1 := QPKeys.clock F γ ω L s
  have hS : Sched Pr F.par := PX.SJ.withRq_sched F.bp (F.P γ) ω 0 h.sched
  have hI : InterWF Pr ω 0 (gpassZ Pr Y).inter := QPCI.passZ_interWF h hω L s
  have hp : PendInter Pr (gpassZ Pr Y) := QPCI.passZ_pendInter h hω L s
  have hR : RInv F.par Y R := (QPFacts.run_inv h hω L s).2.1
  have hf := I1MRule.facts Pr F.par gate Y R hS hI hp hR
  have hw : PP.WFReg F.par Y.st.k R' := hf.wf
  let S := R'.cores.toFinset.filter (fun p => p.tag = F.par.a (s+1) ∧ clip L p.guard ⊆ newCells F γ ω L s)
  refine ⟨S, ?_, ?_, ?_⟩
  · apply Finset.Subset.antisymm
    · intro x hx
      simp only [newCells, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨τ, hx⟩ := hx
      let e := (bsG Pr F.par gate (gpassZ Pr) Y R).get τ.1
      have he : e ∈ births (PP.strongRegLog (cfg F.par Y.st.k) o R).2 :=
        rsG_birth (rpstGate Pr gate Y) τ
      let p : PP.Core := ⟨e.2.1, F.par.a (s+1), e.2.2⟩
      have hm : p ∈ R'.cores := by
        have := hf.cores e he
        simpa [p, R', cfg, hk] using this
      have hcell : (partG Pr F.par gate (gpassZ Pr) Y R).cell
          (tCellG Pr F.par gate (gpassZ Pr) Y R τ) = clip L e.2.2 :=
        RS.tCell_cell (rpstGate Pr gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR τ
      refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨List.mem_toFinset.mpr hm, rfl, ?_⟩
        change clip L e.2.2 ⊆ newCells F γ ω L s
        rw [← hcell]
        intro z hz
        unfold newCells
        exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, hz⟩
      · change x ∈ clip L e.2.2
        rw [← hcell]
        exact hx
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hp).2.2 hxp
  · intro p hpS
    have hm := (Finset.mem_filter.mp hpS)
    have hp' := hw.k3 p (List.mem_toFinset.mp hm.1)
    exact ⟨hm.2.1, hp'.1, by simpa [hm.2.1] using hp'.2⟩
  · intro p hpS q hqS hne
    have hp' := Finset.mem_filter.mp hpS
    have hq' := Finset.mem_filter.mp hqS
    obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_toFinset.mp hp'.1)
    obtain ⟨j, hj⟩ := List.get_of_mem (List.mem_toFinset.mp hq'.1)
    have hij : i ≠ j := by intro hh; apply hne; rw [← hi, ← hj, hh]
    rcases lt_or_gt_of_ne hij with hij | hij
    · have hh := hw.k1.rel_get_of_lt hij
      rw [hi, hj, hp'.2.1, hq'.2.1, min_self] at hh
      exact hh
    · have hh := hw.k1.rel_get_of_lt hij
      rw [hj, hi, hq'.2.1, hp'.2.1, min_self, PP.A4a.gap_comm] at hh
      exact hh

theorem birth_family_F3_exact {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L s : ℕ) :
    ∃ S : Finset PP.Core,
      newCells (QXFinal3.F3 P q) γ ω L s = S.biUnion (fun p => clip L p.guard) ∧
      (∀ p ∈ S, p.iv.Sub p.guard ∧
        (p.guard.len : ℝ) ≤ 216 * ((QXFinal3.F3 P q).par.a (s+1) : ℝ)) ∧
      (∀ p ∈ S, ∀ q' ∈ S, p ≠ q' →
        10^16 * (((QXFinal3.F3 P q).par.a (s+1) : ℕ) : ℝ) ^ (13/10 : ℝ) <
          (p.iv.gap q'.iv : ℝ)) := by
  obtain ⟨S, hsub, hsize, hgap⟩ := birth_family_exact (QXFinal.legal_X P.densityBound hγ) hω L s
  refine ⟨S, hsub, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, h1, h2⟩ := hsize p hp
    have hG : (QXFinal3.F3 P q).par.G = 216 := QPConstEx.parT_G
    exact ⟨h1, by simpa [hG] using h2⟩
  · intro p hp q' hq hne
    have hA : (QXFinal3.F3 P q).par.A = 10^16 := QPConstEx.parT_A
    have hp' : (QXFinal3.F3 P q).par.p = 13/10 := QPConstEx.parT_p
    simpa [hA, hp'] using hgap p hp q' hq hne

theorem birth_family_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L s : ℕ) :
    ∃ S : Finset PP.Core,
      newCells (QXFinal3.F3 P q) γ ω L s ⊆ S.biUnion (fun p => clip L p.guard) ∧
      (∀ p ∈ S, p.iv.Sub p.guard ∧
        (p.guard.len : ℝ) ≤ 216 * ((QXFinal3.F3 P q).par.a (s+1) : ℝ)) ∧
      (∀ p ∈ S, ∀ q' ∈ S, p ≠ q' →
        10^16 * (((QXFinal3.F3 P q).par.a (s+1) : ℕ) : ℝ) ^ (13/10 : ℝ) <
          (p.iv.gap q'.iv : ℝ)) := by
  obtain ⟨S, hN, hs, hsep⟩ := birth_family_F3_exact hγ hω L s
  exact ⟨S, hN.subset, hs, hsep⟩

end QPLiveMBornGeom

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPLiveMBornGeom
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

theorem birth_family_F3_exactg {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L s : ℕ) :
    ∃ S : Finset PP.Core,
      newCells (QXFinal3.F3g Crec P q) γ ω L s = S.biUnion (fun p => clip L p.guard) ∧
      (∀ p ∈ S, p.iv.Sub p.guard ∧
        (p.guard.len : ℝ) ≤ 216 * ((QXFinal3.F3g Crec P q).par.a (s+1) : ℝ)) ∧
      (∀ p ∈ S, ∀ q' ∈ S, p ≠ q' →
        10^16 * (((QXFinal3.F3g Crec P q).par.a (s+1) : ℕ) : ℝ) ^ (13/10 : ℝ) <
          (p.iv.gap q'.iv : ℝ)) := by
  obtain ⟨S, hsub, hsize, hgap⟩ := birth_family_exact (QXFinal.legal_X P.densityBound hγ) hω L s
  refine ⟨S, hsub, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, h1, h2⟩ := hsize p hp
    have hG : (QXFinal3.F3g Crec P q).par.G = 216 := QPConstEx.parT_G
    exact ⟨h1, by simpa [hG] using h2⟩
  · intro p hp q' hq hne
    have hA : (QXFinal3.F3g Crec P q).par.A = 10^16 := QPConstEx.parT_A
    have hp' : (QXFinal3.F3g Crec P q).par.p = 13/10 := QPConstEx.parT_p
    simpa [hA, hp'] using hgap p hp q' hq hne

theorem birth_family_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L s : ℕ) :
    ∃ S : Finset PP.Core,
      newCells (QXFinal3.F3g Crec P q) γ ω L s ⊆ S.biUnion (fun p => clip L p.guard) ∧
      (∀ p ∈ S, p.iv.Sub p.guard ∧
        (p.guard.len : ℝ) ≤ 216 * ((QXFinal3.F3g Crec P q).par.a (s+1) : ℝ)) ∧
      (∀ p ∈ S, ∀ q' ∈ S, p ≠ q' →
        10^16 * (((QXFinal3.F3g Crec P q).par.a (s+1) : ℕ) : ℝ) ^ (13/10 : ℝ) <
          (p.iv.gap q'.iv : ℝ)) := by
  obtain ⟨S, hN, hs, hsep⟩ := birth_family_F3_exactg hγ hω L s
  exact ⟨S, hN.subset, hs, hsep⟩

end QPLiveMBornGeom
