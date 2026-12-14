import imbrie.QR3QWPassPrice

/-! A below-floor pending record, if carried, is fixed as an operator. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.PW PX.RP

namespace QAEncoder.Dormant

private theorem gates_in (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L t : ℕ) :
    let g := safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
      (F.runAt γ ω L t).2
    ∀ c, g.T c ≠ 1 → g.part.cell c ⊆ QPBXEncF.newCells F γ ω L t := by
  dsimp only
  rcases em (IsGated (F.Pr γ ω) (ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L t).1 (F.runAt γ ω L t).2)) with h | h
  · rw [safeDataZ_eq (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) _ _ h]
    intro c' hT
    rcases em (∃ τ : TIdxG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
        (F.runAt γ ω L t).1 (F.runAt γ ω L t).2,
        tCellG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω)) (F.runAt γ ω L t).1
          (F.runAt γ ω L t).2 τ = c') with ⟨τ, rfl⟩ | hex
    · intro x hx
      rw [QPBXEncF.newCells, Finset.mem_biUnion]
      exact ⟨τ, Finset.mem_univ τ, hx⟩
    · dsimp only [ruleDataG, ruleStrongG] at hT
      simp only [hex, ↓reduceDIte] at hT
      exact (hT rfl).elim
  · have hs : safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
        (F.runAt γ ω L t).2 = PX.RS.fallback (F.Pr γ ω) (gpassZ (F.Pr γ ω) (F.runAt γ ω L t).1) := by
      unfold safeDataZ
      simp only [h, ↓reduceIte]
    rw [hs]
    exact fun _ hT => (hT rfl).elim

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {L : ℕ}
local notation "F" => QXFinal3.F3g Crec P q
local notation "Z" => QPRaise.passZ F γ ω L
local notation "G" => QR3P.PassPrice.stepAt (Crec := Crec) (P := P) (q := q)
  (γ := γ) (ω := ω) (L := L)

theorem fixed (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (s : ℕ)
    (a : (Z s).st.pend.idx) (ha : (G s).asgQ a = none)
    (hg : ((Z s).st.pend.entry a).grade < ((F).Pr γ ω).b (Z s).st.k) :
    ((G s).Tall : Op L) * ((Z s).st.pend.entry a).op * star ((G s).Tall : Op L) =
      ((Z s).st.pend.entry a).op := by
  by_cases he : ((Z s).st.pend.entry a).op = 0
  · rw [he, mul_zero, zero_mul]
  have h := QXFinal.legal_X P.densityBound hγ
  have hl := QR3P.PassPrice.lowStay_of_actual_unassigned hγ hω s a ha hg
  have hd := QR3P.LowStay.base_disjoint_newCells hγ hω s a hl he
  have hs := ((QPCI.passZ_interWF h hω L s).j2.pend a).1
  have hgate := safeZ_isGated (L := L) ((F).Pr γ ω) (F).par ((F).D L) ((F).gate γ ω L)
    (PX.SH.withRq_valid (F).bp h.valid).a_mono ((F).runAt γ ω L s).1 ((F).runAt γ ω L s).2
  apply QCIso.conj_fix
  refine QCIso.commute_Tall_of_factors (G s).toStrongData fun c => ?_
  by_cases hc : (G s).T c = 1
  · rw [hc]
    exact Commute.one_left _
  exact BoundedMBL.commute_supported_disjoint (hgate.strong.T_supp c) hs
    (Disjoint.mono_left (gates_in F γ ω L s c hc) hd.symm)

end QAEncoder.Dormant
