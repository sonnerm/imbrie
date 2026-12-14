import imbrie.I1TAdm

/-!
# I1TAdmRun: start hypothesis and initial invariant for `𝔚` (worker T5, A-2, part 3)

Sources: `I1TAdm` (register clauses from `I1Geom.Adm`), T4's `wRun_F`. Log: `imbrie/I1T_log.md` §6.

* `StartH`: the start of `𝔚` (PX clock `1`; formal register without core and stored cell; gates on their
  cells; a diagonal Hermitian reference; singleton cells; no table) — the shape of `I1OpStart.fstart`.
* `Inv`, `inv_zero`, `F_eq`: the invariant at clock `0` and the formal register equality along `𝔚`.
-/

set_option autoImplicit false

noncomputable section

namespace I1TAdmRun

open ImbrieModel PX.PW PX.RS I1TAdm

variable {L : ℕ}

/-- **The start of `𝔚`.** -/
structure StartH (Y0 : GState L) (F0 : PP.Reg) : Prop where
  k : Y0.st.k = 1
  reg : I1OpStep.cc F0 = I1Geom.reg0
  FA : I1VFrame.FA Y0.st
  FC : I1VFrame.FC Y0.st
  herm : I1WHerm.HermSt Y0.st
  single : ∀ c, ∃ i, Y0.st.part.cell c = {i}
  notab : ∀ j, ¬ (Y0.st.atom j).IsTable

section Run
variable (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- The invariant carried along `𝔚`. -/
structure Inv (j : ℕ) : Prop where
  FA : I1VFrame.FA (I1WRun.wRun W D ω o Y0 F0 H j).Y.st
  FC : I1VFrame.FC (I1WRun.wRun W D ω o Y0 F0 H j).Y.st
  tab : I1TCover.TabCoh (I1WRun.wRun W D ω o Y0 F0 H j).Y.st (I1WRun.wRun W D ω o Y0 F0 H j).F
  part : PartOK (I1WRun.wRun W D ω o Y0 F0 H j).Y.st (I1WRun.wRun W D ω o Y0 F0 H j).F
  stored : StoredOK (I1WRun.wRun W D ω o Y0 F0 H j).Y.st (I1WRun.wRun W D ω o Y0 F0 H j).F

variable {W D ω o Y0 F0 H}

theorem inv_zero (hs : StartH Y0 F0) : Inv W D ω o Y0 F0 H 0 := by
  have hc : (I1WRun.wRun W D ω o Y0 F0 H 0).F.cores = [] := by
    show (I1OpStep.cc F0).cores = []
    rw [hs.reg]
    rfl
  have hce : (I1WRun.wRun W D ω o Y0 F0 H 0).F.cells = [] := by
    show (I1OpStep.cc F0).cells = []
    rw [hs.reg]
    rfl
  refine ⟨hs.FA, hs.FC, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j K ρ hK
    exact absurd ⟨K, ρ, hK⟩ (hs.notab j)
  · intro Pc hPc
    rw [hc] at hPc
    exact absurd hPc List.not_mem_nil
  · intro j _ K hj
    exact absurd (I1TCover.isTable_of_isTabOf hj) (hs.notab j)
  · intro c
    exact Or.inr (hs.single c)
  · intro d hd
    rw [hce] at hd
    exact absurd hd List.not_mem_nil

/-- The formal register of `𝔚` (T4's `wRun_F`). -/
theorem F_eq (hH : I1Geom.Adm W.par H) (hs : StartH Y0 F0) (j : ℕ) :
    (I1WRun.wRun W D ω o Y0 F0 H j).F = I1Geom.fReg W.par H j :=
  I1UBirth.wRun_F W D ω o Y0 F0 hs.k hs.reg hH.1 j

end Run

end I1TAdmRun
